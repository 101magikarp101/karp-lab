import Width10
import Verified

namespace Z18Eq196
open Z18 RectSearch

/-- Full pure-Lean proof of `z(18, 18; 4, 4) = 196`.
Checked after all 40 width-10 and 256 width-11 shard evaluations. -/
theorem exact196 :
    (∃ M : Square, RectangleFree M ∧ weight M = 196) ∧
    (∀ M : Square, RectangleFree M → weight M ≤ 196) :=
  reduce width10Bound verified7 verified8

private theorem length_flatMap_eq_sum_map {α β : Type} (l : List α) (f : α → List β) :
    (l.flatMap f).length = (l.map fun a => (f a).length).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, List.length_append, ih]

/-- Upper bound statement directly matching `LeapsInBounds.Zarankiewicz.UpperBound 18 4 196`
(over `Fin 18 → Fin 18 → Bool` with no 4×4 all-true submatrix). -/
theorem upper_18_4_196 (M : Fin 18 → Fin 18 → Bool)
    (hfree : ¬ ∃ rows cols : List (Fin 18),
      rows.Nodup ∧ rows.length = 4 ∧ cols.Nodup ∧ cols.length = 4 ∧
      ∀ r ∈ rows, ∀ c ∈ cols, M r c = true) :
    ((List.finRange 18).flatMap fun r => (List.finRange 18).filter fun c => M r c).length ≤ 196 := by
  rw [length_flatMap_eq_sum_map]
  apply exact196.2 M
  intro a b c d hab hbc hcd
  apply Classical.byContradiction
  intro hgt
  have hge4 : 4 ≤ ((List.finRange 18).filter fun j => M a j && M b j && M c j && M d j).length := by omega
  let cs := ((List.finRange 18).filter fun j => M a j && M b j && M c j && M d j).take 4
  have hcsLen : cs.length = 4 := by
    simp only [cs, List.length_take]; omega
  have hcsNodup : cs.Nodup :=
    ((by decide : (List.finRange 18).Nodup).filter _).sublist (List.take_sublist 4 _)
  have hrowsNodup : ([a, b, c, d] : List (Fin 18)).Nodup := by
    have hlt_ne : ∀ x y : Fin 18, x < y → x ≠ y := fun x y h heq => by subst heq; exact Nat.lt_irrefl _ h
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
    exact ⟨⟨hlt_ne a b hab, hlt_ne a c (Nat.lt_trans hab hbc), hlt_ne a d (Nat.lt_trans (Nat.lt_trans hab hbc) hcd)⟩,
      ⟨hlt_ne b c hbc, hlt_ne b d (Nat.lt_trans hbc hcd)⟩, hlt_ne c d hcd, not_false⟩
  apply hfree
  refine ⟨[a, b, c, d], cs, hrowsNodup, rfl, hcsNodup, hcsLen, ?_⟩
  intro r hr j hj
  have hjFilt : j ∈ (List.finRange 18).filter fun j => M a j && M b j && M c j && M d j :=
    (List.take_sublist 4 _).mem hj
  have h4 := (List.mem_filter.mp hjFilt).2
  simp only [Bool.and_eq_true] at h4
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact h4.1.1.1
  · exact h4.1.1.2
  · exact h4.1.2
  · exact h4.2

#print axioms exact196
#print axioms upper_18_4_196
end Z18Eq196
