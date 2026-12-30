import Triple181
import Cases

/-! The size bound at order 181 and the first failure for fifteen colours. -/

namespace Cyclic
open Search

set_option maxHeartbeats 50000000 in
theorem size181 : SizeBound 181 12 := by
  apply bound_of_runs (k := 13) (by decide) (by decide) (by decide) noTriple181
  all_goals native_decide

theorem firstFailure15 : FirstFailure 15 181 := fifteen size181

#print axioms firstFailure15

end Cyclic
