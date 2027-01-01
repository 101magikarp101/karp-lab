import Statement196
import LeapsInBounds.Statements.Zarankiewicz
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.List.Sublists
import Mathlib.Data.List.FinRange

namespace Karp196
open LeapsInBounds.Zarankiewicz

abbrev Matrix18 := Fin 18 → Fin 18 → Bool

theorem count_eq (M : Matrix18) :
    ones M = ((List.finRange 18).flatMap fun r =>
      (List.finRange 18).filter fun c => M r c).length := by
  let l := List.finRange 18
  have all : (l.product l).toFinset = Finset.univ := by
    ext ⟨i,j⟩
    simp [l, List.mem_finRange]
  have nd : (l.product l).Nodup := (List.nodup_finRange 18).product (List.nodup_finRange 18)
  unfold ones
  rw [← all, ← List.toFinset_filter (l.product l) (fun p => M p.1 p.2),
    List.toFinset_card_of_nodup (nd.filter _)]
  simp only [List.product, List.filter_flatMap, List.filter_map, List.length_flatMap,
    Function.comp_def, List.length_map, l]

theorem rectangle_iff (M : Matrix18) :
    HasAllOnes 4 M ↔ ∃ rows cols : List (Fin 18),
      rows.Nodup ∧ rows.length = 4 ∧ cols.Nodup ∧ cols.length = 4 ∧
      ∀ r ∈ rows, ∀ c ∈ cols, M r c = true := by
  constructor
  · rintro ⟨R,C,hR,hC,h⟩
    exact ⟨R.toList,C.toList,R.nodup_toList,by simpa using hR,
      C.nodup_toList,by simpa using hC,by simpa using h⟩
  · rintro ⟨R,C,nR,hR,nC,hC,h⟩
    exact ⟨R.toFinset,C.toFinset,(List.toFinset_card_of_nodup nR).trans hR,
      (List.toFinset_card_of_nodup nC).trans hC,by simpa using h⟩

theorem match196 : ListUpper196 ↔ UpperBound 18 4 196 := by
  simp only [ListUpper196, UpperBound, rectangle_iff, count_eq]

-- Muhammad Dawood's matrix, with the leftmost column in bit 17.
private def rows : List Nat := [
  0b110110011010101011,
  0b111001100101010111,
  0b101100010101111111,
  0b011100101010111111,
  0b010011111101011011,
  0b100011111110100111,
  0b101011000110111010,
  0b010111001001110110,
  0b011011100011101101,
  0b100111010011011101,
  0b011010011111110100,
  0b100101101111111000,
  0b011110110111001010,
  0b101101111011000110,
  0b011101011110010001,
  0b101110101101100001,
  0b111111110000110000,
  0b111111001100001100,
  ]
private def M : Matrix18 := fun i j => (rows.getD i.val 0).testBit (17-j.val)

private def common (R : List (Fin 18)) :=
  (List.finRange 18).filter fun c => R.all fun r => M r c

set_option maxHeartbeats 0 in
private theorem checked : ((List.finRange 18).sublistsLen 4).all
    (fun R => (common R).length ≤ 3) = true := by decide +kernel

theorem lower196 : LowerBound 18 4 196 := by
  refine ⟨M, ?_, by rw [count_eq]; decide +kernel⟩
  rintro ⟨R,C,hR,hC,h⟩
  let rs := (List.finRange 18).filter fun r => decide (r ∈ R)
  have eq : rs.toFinset = R := by ext i; simp [rs]
  have hl : rs.length = 4 := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange 18).filter _), eq, hR]
  have le : (common rs).length ≤ 3 := of_decide_eq_true
    (List.all_eq_true.mp checked rs (List.mem_sublistsLen.mpr ⟨List.filter_sublist, hl⟩))
  have sub : C ⊆ (common rs).toFinset := by
    intro c hc
    simp only [List.mem_toFinset, common, List.mem_filter, List.all_eq_true]
    exact ⟨List.mem_finRange _,fun r hr => h r (by rw [← eq]; simpa using hr) c hc⟩
  have := (Finset.card_le_card sub).trans (List.toFinset_card_le _)
  omega

theorem exact_of_list_upper (h : ListUpper196) :
    LowerBound 18 4 196 ∧ UpperBound 18 4 196 :=
  ⟨lower196, match196.mp h⟩

#print axioms match196
#print axioms lower196
#print axioms exact_of_list_upper
end Karp196
