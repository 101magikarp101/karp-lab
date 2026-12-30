import Pack
namespace Pack

/-- Intersection conditions in terms of ordinary bit counts. -/
def Admissible (r : Rules) (xs : List Nat) : Prop :=
  (∀ m ∈ xs, m < 262144 ∧ ∀ t ∈ r.three, size (m &&& t) ≤ 3) ∧
  xs.Pairwise (fun m n => ∀ t ∈ r.two, size (m &&& n &&& t) ≤ 3)

theorem pop32_eq (x : Nat) (hx : x < 262144) :
    (pop32 x.toUInt32).toNat = size x := by
  have tab : (List.range 262144).all (fun i => (pop32 i.toUInt32).toNat == size i) = true := by
    native_decide
  exact beq_iff_eq.mp (List.all_eq_true.mp tab x (List.mem_range.mpr hx))

theorem thin32_correct (x : Nat) (hx : x < 262144) (h : size x ≤ 3) :
    thin32 x.toUInt32 = true := by
  have tab : (List.range 262144).all (fun i => thin32 i.toUInt32 == decide (size i ≤ 3)) = true := by
    native_decide
  have t := List.all_eq_true.mp tab x (List.mem_range.mpr hx)
  simpa [h] using t

theorem fastList_sub (xs : List Nat) (u : UInt32) (hu : u ∈ (fastList xs).toList) :
    ∃ t ∈ xs, t.toUInt32 = u := by
  unfold fastList at hu
  simp only [List.mem_append, List.mem_filter, List.mem_map] at hu
  rcases hu with (⟨⟨t, ht, rfl⟩, _⟩ | ⟨⟨t, ht, rfl⟩, _⟩) | ⟨⟨t, ht, rfl⟩, _⟩
  · exact ⟨t, ht, rfl⟩
  · exact ⟨t, ht, rfl⟩
  · exact ⟨t, ht, rfl⟩

private theorem toUInt32_and (a b : Nat) : (a &&& b).toUInt32 = a.toUInt32 &&& b.toUInt32 := by
  apply UInt32.eq_of_toBitVec_eq
  simp [Nat.toUInt32, UInt32.toBitVec_and]

private theorem before32_eq (a b : Nat) (ha : a < 262144) (hb : b < 262144) :
    before32 a.toUInt32 b.toUInt32 = before a b := by
  unfold before32 before
  have pa := pop32_eq a ha
  have pb := pop32_eq b hb
  have ea : a.toUInt32.toNat = a := Nat.mod_eq_of_lt (by omega)
  have eb : b.toUInt32.toNat = b := Nat.mod_eq_of_lt (by omega)
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    gt_iff_lt, ge_iff_le, UInt32.lt_iff_toNat_lt, UInt32.le_iff_toNat_le,
    ← UInt32.toNat_inj, pa, pb, ea, eb]

def follows32 (two : Array UInt32) (p m : UInt32) : Bool :=
  before32 p m && compatible32 two p m

def Packing32 (three two : Array UInt32) (xs : List UInt32) : Prop :=
  (∀ m ∈ xs, m.toNat < 262144 ∧ valid32 three m = true) ∧
  xs.Pairwise (fun p m => follows32 two p m = true)

private theorem maxSum32 (x : UInt32) (xs : List UInt32)
    (h : ∀ y ∈ xs, (pop32 y).toNat ≤ (pop32 x).toNat) :
    (xs.map fun m => (pop32 m).toNat).sum ≤ (pop32 x).toNat * xs.length := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    simp only [List.forall_mem_cons] at h
    have := ih h.2
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add, Nat.mul_one]
    omega

private theorem mem_allMasks32 (m : UInt32) (hm : m.toNat < 262144) : m ∈ allMasks32.toList := by
  unfold allMasks32
  simp only [List.mem_map, List.mem_range]
  exact ⟨m.toNat, hm, UInt32.ofNat_toNat⟩

private theorem array_all_iff {α : Type} (a : Array α) (p : α → Bool) :
    a.all p = true ↔ ∀ x ∈ a.toList, p x = true := by
  rw [← Array.all_toList, List.all_eq_true]

private theorem mem_array_filter {α : Type} (a : Array α) (p : α → Bool) (x : α) :
    x ∈ (a.filter p).toList ↔ x ∈ a.toList ∧ p x = true := by
  rw [Array.toList_filter, List.mem_filter]

private theorem sound32 (three two : Array UInt32)
    (xs : List UInt32) (pack : Packing32 three two xs) (need : Nat)
    (all high : Array UInt32) (prior : List UInt32)
    (ha : ∀ m ∈ xs, 10 ≤ (pop32 m).toNat → m ∈ all.toList)
    (avail : ∀ m ∈ xs, 10 < (pop32 m).toNat → m ∈ high.toList)
    (fits : ∀ m ∈ xs, ∀ p ∈ prior, follows32 two p m = true)
    (pass : reject32 three two all xs.length need high prior = true) :
    (xs.map fun m => (pop32 m).toNat).sum < need := by
  induction xs generalizing need all high prior with
  | nil => simpa [reject32] using pass
  | cons x xs ih =>
    obtain ⟨ok, rel⟩ := pack
    obtain ⟨first, rest⟩ := List.pairwise_cons.mp rel
    have le := maxSum32 x xs (by
      intro y hy
      have t := first y hy
      simp [follows32, before32, UInt32.lt_iff_toNat_lt, ← UInt32.toNat_inj] at t
      omega)
    simp only [List.length_cons, reject32] at pass
    simp only [List.map_cons, List.sum_cons]
    by_cases small : (pop32 x).toNat * (xs.length + 1) < need
    · rw [Nat.mul_add, Nat.mul_one] at small; omega
    split at pass
    · rename_i low
      obtain ⟨lt, v⟩ := ok x (by simp)
      have mx : x ∈ (if 9*(xs.length+1) < need then all else
          allMasks32.filter fun m => (pop32 m).toNat * (xs.length+1) ≥ need && valid32 three m).toList := by
        split
        · apply ha x (by simp)
          have : 9 < (pop32 x).toNat := by
            apply Nat.lt_of_mul_lt_mul_right (a := xs.length + 1)
            omega
          omega
        · exact (mem_array_filter _ _ _).mpr ⟨mem_allMasks32 x lt,
            (Bool.and_eq_true _ _).mpr ⟨decide_eq_true (Nat.le_of_not_lt small), v⟩⟩
      have no := (array_all_iff _ _).mp pass x mx
      have yes : prior.all (fun p => follows32 two p x) = true :=
        List.all_eq_true.mpr (fits x (by simp))
      unfold follows32 at yes
      have recpass : reject32 three two
          (all.filter fun t => before32 x t && compatible32 two x t) xs.length (need - (pop32 x).toNat)
          (high.filter fun t => before32 x t && compatible32 two x t) (x::prior) = true := by
        simpa only [yes, Bool.not_true, Bool.false_or] using no
      have t := ih ⟨fun m hm => ok m (by simp [hm]), rest⟩ _ _ _ _
        (fun m hm ge => (mem_array_filter _ _ _).mpr ⟨ha m (by simp [hm]) ge, first m hm⟩)
        (fun m hm gt => (mem_array_filter _ _ _).mpr ⟨avail m (by simp [hm]) gt, first m hm⟩)
        (by
          intro m hm p hp
          rcases List.mem_cons.mp hp with e | h
          · subst p; exact first m hm
          · exact fits m (by simp [hm]) p h) recpass
      omega
    · rename_i large
      have big : 10 < (pop32 x).toNat := by
        apply Nat.lt_of_mul_lt_mul_right (a := xs.length + 1)
        omega
      have step := (array_all_iff _ _).mp pass x (avail x (by simp) big)
      simp only [Bool.or_eq_true, decide_eq_true_eq] at step
      have recpass := step.resolve_left small
      have t := ih ⟨fun m hm => ok m (by simp [hm]), rest⟩ _ _ _ _
        (fun m hm ge => ha m (by simp [hm]) ge)
        (fun m hm gt => (mem_array_filter _ _ _).mpr ⟨avail m (by simp [hm]) gt, first m hm⟩)
        (by
          intro m hm p hp
          rcases List.mem_cons.mp hp with e | h
          · subst p; exact first m hm
          · exact fits m (by simp [hm]) p h) recpass
      omega

private theorem permWeight {xs ys : List Nat} (p : xs.Perm ys) :
    (xs.map size).sum = (ys.map size).sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.map_cons, List.sum_cons]; omega
  | trans _ _ h1 h2 => exact h1.trans h2

theorem unorderedWithPools {r : Rules} {n need : Nat} {all high : Array UInt32}
    (ha : ∀ m : Nat, m < 262144 → (∀ t ∈ r.three, size (m &&& t) ≤ 3) → 10 ≤ size m → m.toUInt32 ∈ all.toList)
    (hh : ∀ m : Nat, m < 262144 → (∀ t ∈ r.three, size (m &&& t) ≤ 3) → 10 < size m → m.toUInt32 ∈ high.toList)
    (pass : reject32 (fastList r.three) (fastList r.two) all n need high [] = true)
    {xs : List Nat} (len : xs.length = n) (ok : Admissible r xs) :
    (xs.map size).sum < need := by
  let ys := xs.mergeSort before
  have p : ys.Perm xs := List.mergeSort_perm xs before
  have ord : ys.Pairwise (fun a b => before a b = true) :=
    List.sorted_mergeSort (by simp [before]; omega) (by simp [before]; omega) xs
  rw [← permWeight p]
  let three := fastList r.three
  let two := fastList r.two
  let us := ys.map Nat.toUInt32
  have sumEq : (us.map fun m => (pop32 m).toNat).sum = (ys.map size).sum := by
    have aux (l : List Nat) (hl : ∀ m ∈ l, m < 262144) :
        ((l.map Nat.toUInt32).map fun m => (pop32 m).toNat).sum = (l.map size).sum := by
      induction l with
      | nil => simp
      | cons a as ih =>
        simp only [List.map_cons, List.sum_cons, pop32_eq a (hl a (by simp))]
        rw [ih (fun m hm => hl m (by simp [hm]))]
    exact aux ys (fun m hm => (ok.1 m (p.mem_iff.mp hm)).1)
  rw [← sumEq]
  have ulen : us.length = n := by simp [us, p.length_eq, len]
  subst n
  have pack : Packing32 three two us := by
    constructor
    · intro u hu
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hu
      obtain ⟨lt, vm⟩ := ok.1 m (p.mem_iff.mp hm)
      have mnat : m.toUInt32.toNat = m := Nat.mod_eq_of_lt (by omega)
      refine ⟨by omega, (array_all_iff _ _).mpr fun t ht => ?_⟩
      obtain ⟨t0, ht0, rfl⟩ := fastList_sub r.three t ht
      rw [← toUInt32_and]
      exact thin32_correct _ (Nat.lt_of_le_of_lt Nat.and_le_left lt) (vm t0 ht0)
    · have rel : xs.Pairwise (fun a b => compatible32 two a.toUInt32 b.toUInt32 = true) := by
        have aux (l : List Nat) (h : Admissible r l) :
            l.Pairwise (fun a b => compatible32 two a.toUInt32 b.toUInt32 = true) := by
          induction l with
          | nil => simp
          | cons a l ih =>
            have sub := List.pairwise_cons.mp h.2
            have lt := (h.1 a (by simp)).1
            apply List.pairwise_cons.mpr
            refine ⟨?_, ih ⟨fun m hm => h.1 m (by simp [hm]), sub.2⟩⟩
            intro b hb
            apply (array_all_iff _ _).mpr
            intro t ht
            obtain ⟨t0, ht0, rfl⟩ := fastList_sub r.two t ht
            rw [← toUInt32_and, ← toUInt32_and]
            exact thin32_correct _
              (Nat.lt_of_le_of_lt (Nat.le_trans Nat.and_le_left Nat.and_le_left) lt)
              (sub.1 b hb t0 ht0)
        exact aux xs ok
      have sym : ∀ {a b : Nat}, compatible32 two a.toUInt32 b.toUInt32 = true →
          compatible32 two b.toUInt32 a.toUInt32 = true := by
        intro a b
        unfold compatible32
        rw [← toUInt32_and, Nat.and_comm a b, toUInt32_and]
        exact id
      have pw : ys.Pairwise (fun a b => follows32 two a.toUInt32 b.toUInt32 = true) := by
        have yrel := p.symm.pairwise rel sym
        have hlt : ∀ m ∈ ys, m < 262144 := fun m hm => (ok.1 m (p.mem_iff.mp hm)).1
        have aux2 (l : List Nat) (ho : l.Pairwise (fun a b => before a b = true))
            (hr : l.Pairwise (fun a b => compatible32 two a.toUInt32 b.toUInt32 = true))
            (hl : ∀ m ∈ l, m < 262144) :
            l.Pairwise (fun a b => follows32 two a.toUInt32 b.toUInt32 = true) := by
          induction l with
          | nil => simp
          | cons a as ih =>
            have o1 := List.pairwise_cons.mp ho
            have r1 := List.pairwise_cons.mp hr
            apply List.pairwise_cons.mpr
            refine ⟨fun b hb => ?_, ih o1.2 r1.2 (fun m hm => hl m (by simp [hm]))⟩
            unfold follows32
            rw [before32_eq a b (hl a (by simp)) (hl b (by simp [hb]))]
            simp [o1.1 b hb, r1.1 b hb]
        exact aux2 ys ord yrel hlt
      exact List.pairwise_map.mpr pw
  rw [← ulen] at pass
  apply sound32 three two us pack need all high [] _ _ _ pass
  · intro u hu ge
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hu
    obtain ⟨lt, vm⟩ := ok.1 m (p.mem_iff.mp hm)
    rw [pop32_eq m lt] at ge
    exact ha m lt vm ge
  · intro u hu big
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hu
    obtain ⟨lt, vm⟩ := ok.1 m (p.mem_iff.mp hm)
    rw [pop32_eq m lt] at big
    exact hh m lt vm big
  · simp

theorem unordered {r : Rules} {n need : Nat} (pass : check r n need = true)
    {xs : List Nat} (len : xs.length = n) (ok : Admissible r xs) :
    (xs.map size).sum < need := by
  unfold check at pass
  refine unorderedWithPools ?_ ?_ pass len ok
  · intro m hm vm ge
    refine (mem_array_filter _ _ _).mpr ⟨?_, ?_⟩
    · unfold largeMasks32
      refine (mem_array_filter _ _ _).mpr ⟨mem_allMasks32 m.toUInt32 (by simp [Nat.toUInt32]; omega), ?_⟩
      simp only [ge_iff_le, decide_eq_true_eq, UInt32.le_iff_toNat_le, pop32_eq m hm]
      exact ge
    · apply (array_all_iff _ _).mpr
      intro t ht
      obtain ⟨t0, ht0, rfl⟩ := fastList_sub r.three t ht
      rw [← toUInt32_and]
      exact thin32_correct _ (Nat.lt_of_le_of_lt Nat.and_le_left hm) (vm t0 ht0)
  · intro m hm vm gt
    refine (mem_array_filter _ _ _).mpr ⟨?_, ?_⟩
    · refine (mem_array_filter _ _ _).mpr ⟨?_, ?_⟩
      · unfold largeMasks32
        refine (mem_array_filter _ _ _).mpr ⟨mem_allMasks32 m.toUInt32 (by simp [Nat.toUInt32]; omega), ?_⟩
        simp only [ge_iff_le, decide_eq_true_eq, UInt32.le_iff_toNat_le, pop32_eq m hm]
        change 10 ≤ size m; omega
      · apply (array_all_iff _ _).mpr
        intro t ht
        obtain ⟨t0, ht0, rfl⟩ := fastList_sub r.three t ht
        rw [← toUInt32_and]
        exact thin32_correct _ (Nat.lt_of_le_of_lt Nat.and_le_left hm) (vm t0 ht0)
    · simp only [gt_iff_lt, decide_eq_true_eq, UInt32.lt_iff_toNat_lt, pop32_eq m hm]
      exact gt

theorem parallelAll_eq (f : Core → Bool) (n : Nat) (rows : List Core) :
    parallelAll f n rows = rows.all f := by
  induction n generalizing rows with
  | zero => rfl
  | succ n ih =>
    let k := rows.length / 2
    change (parallelAll f n (rows.drop k) && parallelAll f n (rows.take k)) = _
    rw [ih, ih, Bool.and_comm, ← List.all_append, List.take_append_drop]

end Pack
