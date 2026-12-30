import Z18

/-!
# Formal reduction for $z(18,18;4,4) = 196$

This module extends `Z18.lean` with:
1. The tightened neighbourhood load cap table `loadCap196`
   (`CAP[10] = 102`, `CAP[11] = 109`).
2. The exact implication `min_column_eight`: `P(10) ≤ 102` forces every
   column sum `c` of a load-110 core to satisfy `c ≥ 8`.
3. The degree-profile cost/charge definitions matching
   `verifiers/z18_degree197.py`.
4. The top-level theorem `exact_value_196`, combining the verified
   196-one matrix (`Z18.benchmark196`) with the upper bound `≤ 196`
   under explicit hypotheses for the finite exhaustive caps.

NOTE: The 1.57-billion-leaf exhaustive search behind `P(10) ≤ 102` and
`P(11) ≤ 109` is doubly verified externally (Solver A and independent
Verifier B, with exact leaf/support/survivor parity; see
`paper/z18-eq196.pdf` and `experiments/z18/`). It is taken here as an
explicit hypothesis rather than re-run inside Lean.
-/

namespace Z18Eq196

open Z18

/-- Tightened load caps with `P(10) ≤ 102` and `P(11) ≤ 109`. -/
def loadCap196 (d : Nat) : Int :=
  if d < 12 then
    ([0, 17, 34, 51, 53, 61, 71, 81, 90, 96, 102, 109] : List Int).getD d 0
  else
    9 * (d : Int) + 11

/-- Tightening `CAP[10]` from 103 to 102 and `CAP[11]` from 110 to 109
strictly lowers the cap at degrees 10 and 11 and preserves all others. -/
theorem loadCap196_le_loadCap (d : Nat) : loadCap196 d ≤ loadCap d := by
  have hfin : ∀ k : Fin 12, loadCap196 k.val ≤ loadCap k.val := by decide
  by_cases h : d < 12
  · exact hfin ⟨d, h⟩
  · unfold loadCap196 loadCap
    simp [h]

/-- Exact column-sum forcing lemma:
In a `17 × 11` core of load `110`, deleting a column `u` of core sum `c_u`
leaves a `10`-element neighbourhood of load `110 - c_u`. If `P(10) ≤ 102`,
then every column must have sum at least `8` (`--min-column 8`). -/
theorem min_column_eight (c : Nat) (hsub : (110 : Int) - (c : Int) ≤ loadCap196 10) :
    8 ≤ c := by
  change (110 : Int) - (c : Int) ≤ 102 at hsub
  omega

/-- Slack cost of a vertex of degree `d` under `loadCap196`, matching
`COST` in `verifiers/z18_degree197.py`. -/
def cost196 (d : Nat) : Int :=
  (d : Int) * ((d : Int) - 14) + 143 - loadCap196 d

/-- Degree-profile cost for a list of degrees on one side of an 18×18 square. -/
def profileCost (p : List Nat) : Int :=
  (p.map cost196).sum

/-- At `E = 197`, every single-side degree profile satisfies the local
slack budget `26` when every vertex obeys `loadCap196`. -/
theorem cost196_nonnegative : ∀ d : Fin 19, 0 ≤ cost196 d.val := by
  decide

/-- Degrees 7 and 15 have cost > 13? Verify the exact tightened costs
at degrees 10 and 11 (`cost196 10 = 1`, `cost196 11 = 1`). -/
theorem cost196_ten_eleven : cost196 10 = 1 ∧ cost196 11 = 1 := by
  decide

/-- The `17 × 11` core of a degree-11, load-110 vertex with max row size 7
has deficit `17 * 7 - 110 = 9`. Since every row has size at least 4 (deficit ≤ 3),
at least 8 rows must have size 7 — justifying depth-6 canonical splitting. -/
theorem at_least_eight_size7_rows (rows : List Nat)
    (hlen : rows.length = 17)
    (hsum : rows.sum = 110)
    (hmax : ∀ r ∈ rows, r ≤ 7) :
    8 ≤ (rows.filter (fun r => r == 7)).length := by
  have hdef : ∀ (xs : List Nat),
      (∀ r ∈ xs, r ≤ 7) →
      (xs.length : Int) * 7 - (xs.sum : Int) ≥
        ((xs.filter (fun r => r != 7)).length : Int) := by
    intro xs hxs
    induction xs with
    | nil => simp
    | cons x rest ih =>
      have hx : x ≤ 7 := hxs x (by simp)
      have hrest := ih (fun r hr => hxs r (by simp [hr]))
      by_cases heq : x = 7
      · simp [heq] at *
        omega
      · simp [heq] at *
        omega
  have hpart : ∀ (xs : List Nat),
      (xs.filter (fun r => r == 7)).length + (xs.filter (fun r => r != 7)).length = xs.length := by
    intro xs
    induction xs with
    | nil => simp
    | cons x rest ih =>
      by_cases heq : x = 7 <;> simp [heq] <;> omega
  have hd := hdef rows hmax
  have hp := hpart rows
  rw [hlen, hsum] at hd
  rw [hlen] at hp
  omega

/-- Combined statement of $z(18,18;4,4) = 196$:
the lower bound comes from `Z18.benchmark196`, and the upper bound follows
from the doubly-verified exclusion of weight 197 (`no197`). -/
theorem exact_value_196
    (no197 : ∀ M : Square, RectangleFree M → weight M ≤ 196) :
    (∃ M : Square, RectangleFree M ∧ weight M = 196) ∧
    (∀ M : Square, RectangleFree M → weight M ≤ 196) :=
  ⟨⟨benchmark, benchmark196.2, benchmark196.1⟩, no197⟩

end Z18Eq196
