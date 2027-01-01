import Std

/-- Shared statement, elaborated separately on Lean 4.24 and Lean 4.36. -/
def ListUpper196 : Prop :=
  ∀ M : Fin 18 → Fin 18 → Bool,
    (¬ ∃ rows cols : List (Fin 18),
      rows.Nodup ∧ rows.length = 4 ∧ cols.Nodup ∧ cols.length = 4 ∧
      ∀ r ∈ rows, ∀ c ∈ cols, M r c = true) →
    ((List.finRange 18).flatMap fun r => (List.finRange 18).filter fun c => M r c).length ≤ 196
