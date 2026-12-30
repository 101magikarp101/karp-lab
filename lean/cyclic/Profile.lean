import Cyclic

/-!
# The only possible class sizes at 207

A capacity of 13 marks in each of sixteen classes leaves exactly one
unused place. This argument also rules out empty or omitted classes.
-/

namespace Cyclic

private theorem capacity {sizes : List Nat} (small : ∀ x ∈ sizes, x ≤ 13) :
    sizes.sum ≤ 13 * sizes.length := by
  induction sizes with
  | nil => simp
  | cons x xs ih =>
    have head := small x (by simp)
    have tail := ih fun y hy => small y (by simp [hy])
    rw [List.sum_cons, List.length_cons]
    omega

private theorem all_full {sizes : List Nat} (small : ∀ x ∈ sizes, x ≤ 13)
    (exactSize : sizes.sum = 13 * sizes.length) :
    sizes = List.replicate sizes.length 13 := by
  induction sizes with
  | nil => rfl
  | cons x xs ih =>
    have head := small x (by simp)
    have rest : ∀ y ∈ xs, y ≤ 13 := fun y hy => small y (by simp [hy])
    have tail := capacity rest
    rw [List.sum_cons, List.length_cons] at exactSize
    have h := ih rest (by omega)
    rw [List.length_cons, List.replicate_succ]
    rw [show x = 13 by omega]
    exact congrArg (List.cons 13) h

private theorem one_short {sizes : List Nat} (small : ∀ x ∈ sizes, x ≤ 13)
    (one : sizes.sum + 1 = 13 * sizes.length) :
    sizes.Perm (12 :: List.replicate (sizes.length - 1) 13) := by
  induction sizes with
  | nil => simp at one
  | cons x xs ih =>
    have head := small x (by simp)
    have rest : ∀ y ∈ xs, y ≤ 13 := fun y hy => small y (by simp [hy])
    have tail := capacity rest
    rw [List.sum_cons, List.length_cons] at one
    rw [List.length_cons, Nat.add_sub_cancel]
    have options : x = 12 ∨ x = 13 := by omega
    rcases options with rfl | rfl
    · have h := all_full rest (by omega)
      exact List.Perm.cons _ (List.Perm.of_eq h)
    · have h := ih rest (by omega)
      have eq : List.replicate xs.length 13 = 13 :: List.replicate (xs.length - 1) 13 := by
        have pos : xs.length = xs.length - 1 + 1 := by omega
        exact (congrArg (fun k => List.replicate k 13) pos).trans List.replicate_succ
      rw [eq]
      exact (List.Perm.cons _ h).trans (List.Perm.swap _ _ _)

/-- The conclusion is invariant under relabelling the classes. -/
theorem profile_of_bound (upper : SizeBound 207 13) {rows : List (List Nat)}
    (valid : Valid 207 16 rows) :
    (rows.map List.length).Perm (12 :: List.replicate 15 13) := by
  obtain ⟨count, perm, good⟩ := valid
  have nd := perm.nodup_iff.mpr List.nodup_range
  have small : ∀ x ∈ rows.map List.length, x ≤ 13 := by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    have sub := List.sublist_flatten_of_mem hr
    exact upper r (nd.sublist sub)
      (fun _ ha => List.mem_range.mp (perm.mem_iff.mp (sub.subset ha))) (good r hr)
  have total := perm.length_eq
  rw [List.length_flatten, List.length_range] at total
  have cap := capacity small
  have len : (rows.map List.length).length = 16 := by
    rw [List.length_map] at cap ⊢
    omega
  have h := one_short small (by omega)
  rw [len] at h
  exact h

end Cyclic
