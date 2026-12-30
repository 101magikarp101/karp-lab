import Pack
namespace Pack

def follows (r : Rules) (p m : Nat) : Bool := before p m && compatible r p m

/-- Masks are listed from largest to smallest, breaking ties by value.
Repeated masks are allowed. The last two fixed-column constraints are
necessary even when all constraints on triples of new columns are dropped. -/
def Packing (r : Rules) (xs : List Nat) : Prop :=
  (∀ m ∈ xs, m < 262144 ∧ valid r m = true) ∧
  xs.Pairwise (fun p m => follows r p m = true)

private theorem maxSum (x : Nat) (xs : List Nat)
    (h : ∀ y ∈ xs, size y ≤ size x) : (xs.map size).sum ≤ size x * xs.length := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    simp only [List.forall_mem_cons] at h
    have := ih h.2
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add, Nat.mul_one]
    omega

private theorem sound (r : Rules) (all : List Nat)
    (ha : ∀ m, m < 262144 → valid r m = true → 10 ≤ size m → m ∈ all)
    (xs : List Nat) (pack : Packing r xs) (need : Nat)
    (high prior : List Nat)
    (avail : ∀ m ∈ xs, 10 < size m → m ∈ high)
    (fits : ∀ m ∈ xs, ∀ p ∈ prior, follows r p m = true)
    (pass : reject r all xs.length need high prior = true) :
    (xs.map size).sum < need := by
  induction xs generalizing need high prior with
  | nil => simpa [reject] using pass
  | cons x xs ih =>
    obtain ⟨ok, rel⟩ := pack
    obtain ⟨first, rest⟩ := List.pairwise_cons.mp rel
    have le := maxSum x xs (by
      intro y hy
      have t := first y hy
      simp [follows, before] at t
      omega)
    simp only [List.length_cons, reject] at pass
    simp only [List.map_cons, List.sum_cons]
    by_cases small : size x * (xs.length + 1) < need
    · rw [Nat.mul_add, Nat.mul_one] at small; omega
    have recpass : reject r all xs.length (need - size x)
        (high.filter fun t => before x t && compatible r x t) (x::prior) = true := by
      split at pass
      · rename_i low
        obtain ⟨lt, v⟩ := ok x (by simp)
        have mx : x ∈ (if 9*(xs.length+1) < need then all else
            (List.range 262144).filter fun m => size m * (xs.length+1) ≥ need && valid r m) := by
          split
          · apply ha x lt v
            have : 9 < size x := by
              apply Nat.lt_of_mul_lt_mul_right (a := xs.length + 1)
              omega
            omega
          · exact List.mem_filter.mpr ⟨List.mem_range.mpr lt,
              (Bool.and_eq_true _ _).mpr ⟨decide_eq_true (Nat.le_of_not_lt small), v⟩⟩
        have no := List.all_eq_true.mp pass x mx
        have yes : prior.all (fun p => follows r p x) = true :=
          List.all_eq_true.mpr (fits x (by simp))
        unfold follows at yes
        simpa only [yes, Bool.not_true, Bool.false_or] using no
      · rename_i large
        have big : 10 < size x := by
          apply Nat.lt_of_mul_lt_mul_right (a := xs.length + 1)
          omega
        have step := List.all_eq_true.mp pass x (avail x (by simp) big)
        simp only [Bool.or_eq_true, decide_eq_true_eq] at step
        exact step.resolve_left small
    have t := ih ⟨fun m hm => ok m (by simp [hm]), rest⟩ _ _ _
      (fun m hm gt => List.mem_filter.mpr ⟨avail m (by simp [hm]) gt, first m hm⟩)
      (by
        intro m hm p hp
        rcases List.mem_cons.mp hp with e | h
        · subst p; exact first m hm
        · exact fits m (by simp [hm]) p h) recpass
    omega

theorem check_sound {r : Rules} {n need : Nat} (pass : check r n need = true)
    {xs : List Nat} (len : xs.length = n) (pack : Packing r xs) :
    (xs.map size).sum < need := by
  subst n
  have ha : ∀ m, m < 262144 → valid r m = true → 10 ≤ size m → m ∈ pool r := by
    intro m hm v big
    simp [pool, largeMasks, hm, v, big]
  apply sound r _ ha xs pack need _ [] _ _ pass
  · intro m hm big
    obtain ⟨lt, v⟩ := pack.1 m hm
    exact List.mem_filter.mpr ⟨ha m lt v (by omega), by simp [big]⟩
  · simp

/-- Intersection conditions in terms of ordinary bit counts. -/
def Admissible (r : Rules) (xs : List Nat) : Prop :=
  (∀ m ∈ xs, m < 262144 ∧ ∀ t ∈ r.three, size (m &&& t) ≤ 3) ∧
  xs.Pairwise (fun m n => ∀ t ∈ r.two, size (m &&& n &&& t) ≤ 3)

private theorem thin_correct (x : Nat) (hx : x < 262144) (h : size x ≤ 3) :
    thin x = true := by
  have tab : (List.range 262144).all (fun i => thin i == decide (size i ≤ 3)) = true := by
    native_decide
  have t := List.all_eq_true.mp tab x (List.mem_range.mpr hx)
  simpa [h] using t

private theorem permWeight {xs ys : List Nat} (p : xs.Perm ys) :
    (xs.map size).sum = (ys.map size).sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.map_cons, List.sum_cons]; omega
  | trans _ _ h1 h2 => exact h1.trans h2

theorem unordered {r : Rules} {n need : Nat} (pass : check r n need = true)
    {xs : List Nat} (len : xs.length = n) (ok : Admissible r xs) :
    (xs.map size).sum < need := by
  let ys := xs.mergeSort before
  have p : ys.Perm xs := List.mergeSort_perm xs before
  have ord : ys.Pairwise (fun a b => before a b = true) :=
    List.sorted_mergeSort (by simp [before]; omega) (by simp [before]; omega) xs
  rw [← permWeight p]
  apply check_sound pass (p.length_eq.trans len)
  constructor
  · intro m hm
    obtain ⟨lt, v⟩ := ok.1 m (p.mem_iff.mp hm)
    exact ⟨lt, List.all_eq_true.mpr fun t ht =>
      thin_correct _ (Nat.lt_of_le_of_lt Nat.and_le_left lt) (v t ht)⟩
  · have rel : xs.Pairwise (fun a b => compatible r a b = true) := by
      have aux (l : List Nat) (h : Admissible r l) :
          l.Pairwise (fun a b => compatible r a b = true) := by
        induction l with
        | nil => simp
        | cons a l ih =>
          have sub := List.pairwise_cons.mp h.2
          have lt := (h.1 a (by simp)).1
          apply List.pairwise_cons.mpr
          refine ⟨?_, ih ⟨fun m hm => h.1 m (by simp [hm]), sub.2⟩⟩
          intro b hb
          exact List.all_eq_true.mpr fun t ht => thin_correct _
            (Nat.lt_of_le_of_lt (Nat.le_trans Nat.and_le_left Nat.and_le_left) lt)
            (sub.1 b hb t ht)
      exact aux xs ok
    have sym : ∀ {a b}, compatible r a b = true → compatible r b a = true := by
      intro a b
      unfold compatible
      rw [Nat.and_comm a b]
      exact id
    simpa only [follows, Bool.and_eq_true] using ord.and (p.symm.pairwise rel sym)
theorem parallelAll_eq (f : Core → Bool) (n : Nat) (rows : List Core) :
    parallelAll f n rows = rows.all f := by
  induction n generalizing rows with
  | zero => rfl
  | succ n ih =>
    let k := rows.length / 2
    change (parallelAll f n (rows.drop k) && parallelAll f n (rows.take k)) = _
    rw [ih, ih, Bool.and_comm, ← List.all_append, List.take_append_drop]

end Pack
