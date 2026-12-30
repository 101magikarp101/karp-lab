import Std

/-!
# The 196-one certificate and the tight-vertex count at weight 197

The first theorem checks the stored matrix. The second works from the
neighbourhood load caps and the double-counting identities, which are
explicit hypotheses. It does not check the computations behind the caps.
-/

namespace Z18

def Square := Fin 18 → Fin 18 → Bool

def weight (M : Square) : Nat :=
  ((List.finRange 18).map fun r =>
    ((List.finRange 18).filter (M r)).length).sum

def RectangleFree (M : Square) : Prop :=
  ∀ a b c d : Fin 18, a < b → b < c → c < d →
    ((List.finRange 18).filter fun j => M a j && M b j && M c j && M d j).length ≤ 3

-- Muhammad Dawood’s construction, also in problems/benchmarks/z18_4_196.txt.
def benchmarkText : String := "110110011010101011
111001100101010111
101100010101111111
011100101010111111
010011111101011011
100011111110100111
101011000110111010
010111001001110110
011011100011101101
100111010011011101
011010011111110100
100101101111111000
011110110111001010
101101111011000110
011101011110010001
101110101101100001
111111110000110000
111111001100001100
"

def benchmark : Square := fun i j =>
  let row := (benchmarkText.splitOn "\n").getD i.val ""
  row.toList.getD j.val '0' == '1'

theorem benchmark196 : weight benchmark = 196 ∧ RectangleFree benchmark := by
  unfold RectangleFree
  native_decide

def loadCap (d : Nat) : Int :=
  if d < 12 then ([0, 17, 34, 51, 53, 61, 71, 81, 90, 96, 103, 110] : List Int).getD d 0
  else 9 * (d : Int) + 11

structure Vertex where
  degree : Nat
  load : Int

def degreePairs (v : Vertex) : Int :=
  (v.degree : Int) * ((v.degree : Int) - 1)

def slack (v : Vertex) : Int :=
  degreePairs v - v.load - 13 * (v.degree : Int) + 143

private theorem capSlack : ∀ d : Fin 19,
    0 ≤ (d.val : Int) * ((d.val : Int) - 1) - loadCap d.val - 13 * (d.val : Int) + 143 := by
  decide

private theorem capEquality : ∀ d : Fin 19,
    (d.val : Int) * ((d.val : Int) - 1) - loadCap d.val - 13 * (d.val : Int) + 143 = 0 →
    d.val = 10 ∨ d.val = 11 ∨ d.val = 12 := by
  decide

private theorem slack_nonnegative (v : Vertex) (degree : v.degree ≤ 18)
    (load : v.load ≤ loadCap v.degree) : 0 ≤ slack v := by
  have bound := capSlack ⟨v.degree, by omega⟩
  change 0 ≤ degreePairs v - loadCap v.degree - 13 * (v.degree : Int) + 143 at bound
  unfold slack
  omega

def Tight (v : Vertex) : Prop :=
  (v.degree = 10 ∧ v.load = 103) ∨
  (v.degree = 11 ∧ v.load = 110) ∨
  (v.degree = 12 ∧ v.load = 119)

instance (v : Vertex) : Decidable (Tight v) := by
  unfold Tight
  infer_instance

private theorem tight_of_zero (v : Vertex) (degree : v.degree ≤ 18)
    (load : v.load ≤ loadCap v.degree) (zero : slack v = 0) : Tight v := by
  let d : Fin 19 := ⟨v.degree, by omega⟩
  have lower := capSlack d
  change 0 ≤ degreePairs v - loadCap v.degree - 13 * (v.degree : Int) + 143 at lower
  unfold slack at zero
  have value : v.load = loadCap v.degree := by omega
  have equality : degreePairs v - loadCap v.degree - 13 * (v.degree : Int) + 143 = 0 := by
    omega
  have choices := capEquality d equality
  change v.degree = 10 ∨ v.degree = 11 ∨ v.degree = 12 at choices
  rcases choices with h | h | h <;> simp_all [Tight, loadCap]

private theorem sumSlack (vertices : List Vertex) :
    (vertices.map slack).sum =
      (vertices.map degreePairs).sum - (vertices.map Vertex.load).sum
      - 13 * (vertices.map fun v => (v.degree : Int)).sum + 143 * (vertices.length : Int) := by
  induction vertices with
  | nil => simp
  | cons v vs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [ih]
    unfold slack
    omega

private theorem count_nontight (vertices : List Vertex)
    (degree : ∀ v ∈ vertices, v.degree ≤ 18)
    (load : ∀ v ∈ vertices, v.load ≤ loadCap v.degree) :
    (vertices.length : Int) ≤
      ((vertices.filter fun v => decide (Tight v)).length : Int) + (vertices.map slack).sum := by
  induction vertices with
  | nil => simp
  | cons v vs ih =>
    have vDegree := degree v (by simp)
    have vLoad := load v (by simp)
    have tail := ih (fun w hw => degree w (by simp [hw])) (fun w hw => load w (by simp [hw]))
    have nonnegative := slack_nonnegative v vDegree vLoad
    by_cases tight : Tight v
    · simp [tight]
      omega
    · have positive : 0 < slack v := by
        apply Classical.byContradiction
        intro nonpositive
        exact tight (tight_of_zero v vDegree vLoad (by omega))
      simp [tight]
      omega

/-- A 197-one candidate satisfying the load caps has at least ten tight vertices. -/
theorem ten_tight_vertices (vertices : List Vertex)
    (count : vertices.length = 36)
    (degree : ∀ v ∈ vertices, v.degree ≤ 18)
    (weightSum : (vertices.map fun v => (v.degree : Int)).sum = 394)
    (pathCount : (vertices.map degreePairs).sum = (vertices.map Vertex.load).sum)
    (load : ∀ v ∈ vertices, v.load ≤ loadCap v.degree) :
    10 ≤ (vertices.filter fun v => decide (Tight v)).length := by
  have total := sumSlack vertices
  rw [pathCount, weightSum, count] at total
  have bound := count_nontight vertices degree load
  rw [count, total] at bound
  omega

end Z18
