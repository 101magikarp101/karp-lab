import Nine
import Match196

namespace Karp196
open Z18 Z18Eq196 LeapsInBounds.Zarankiewicz

/-- Bound the load of any k selected neighbors, including the incident edges. -/
def LoadCap (k target : Nat) :=
  ∀ (M : Square), Free M → weight M = 197 →
  ∀ (a : I) (c : List I), c.Nodup → (∀ j ∈ c, M a j = true) →
    c.length = k → (c.map (deg (tr M))).sum ≤ target

theorem remaining (ten : LoadCap 10 112) (eleven : LoadCap 11 120) : Large := by
  intro M f w a c hc hit lo hi
  rcases (show c.length = 9 ∨ c.length = 10 ∨ c.length = 11 by omega) with h|h|h <;> rw [h]
  · exact Quad.width9 M f a c hc hit h
  · exact ten M f w a c hc hit h
  · exact eleven M f w a c hc hit h

theorem upper_of_loads (ten : LoadCap 10 112) (eleven : LoadCap 11 120) :
    UpperBound 18 4 196 := by
  apply match196.mp
  intro M hfree
  have len {α β : Type} (l : List α) (f : α → List β) :
      (l.flatMap f).length = (l.map fun a => (f a).length).sum := by
    induction l with
    | nil => rfl
    | cons a l ih => simp [List.flatMap_cons,ih]
  rw [len]
  apply bound (finiteFromLarge (remaining ten eleven)) M
  intro a b c d hab hbc hcd
  apply Classical.byContradiction
  intro hgt
  have hge4 : 4 ≤ ((List.finRange 18).filter fun j => M a j && M b j && M c j && M d j).length := by omega
  let cs := ((List.finRange 18).filter fun j => M a j && M b j && M c j && M d j).take 4
  have hcsLen : cs.length = 4 := by
    simp only [cs, List.length_take]; omega
  have hcsNodup : cs.Nodup :=
    ((List.nodup_finRange 18 : (List.finRange 18).Nodup).filter _).sublist (List.take_sublist 4 _)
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

theorem exact_of_loads (ten : LoadCap 10 112) (eleven : LoadCap 11 120) :
    LowerBound 18 4 196 ∧ UpperBound 18 4 196 :=
  ⟨lower196,upper_of_loads ten eleven⟩

#print axioms exact_of_loads
end Karp196
