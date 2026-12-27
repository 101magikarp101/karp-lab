import Triple209
import Cases

/-! The size bound for a Sidon set at order 209. -/

namespace Cyclic
open Search

set_option maxHeartbeats 50000000 in
theorem size209 : SizeBound 209 13 := by
  apply bound_of_runs (k := 14) (by decide) (by decide) (by decide) noTriple209
  all_goals native_decide

theorem firstFailure16_cases : FirstFailure 16 207 ∨ FirstFailure 16 209 :=
  sixteen size209

#print axioms firstFailure16_cases

end Cyclic
