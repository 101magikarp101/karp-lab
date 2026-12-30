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
        obtain ⟨eq, none⟩ := Bool.and_eq_true _ _ |>.mp pass
        have en : need = 10 * (xs.length + 1) := by simpa using eq
        have big : 10 ≤ size x := by
          apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos xs.length)
          rw [← en]; exact Nat.le_of_not_lt small
        obtain ⟨lt, v⟩ := ok x (by simp)
        have no := List.all_eq_true.mp none x (ha x lt v big)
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
    simp [pool, hm, v, big]
  apply sound r _ ha xs pack need _ [] _ _ pass
  · intro m hm big
    obtain ⟨lt, v⟩ := pack.1 m hm
    exact List.mem_filter.mpr ⟨ha m lt v (by omega), by simp [big]⟩
  · simp
end Pack
