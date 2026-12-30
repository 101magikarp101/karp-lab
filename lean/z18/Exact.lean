import Width10
import Verified

namespace Z18Eq196
open Z18 RectSearch

/-- This file can only be checked after all 296 shard evaluations. -/
theorem exact196 :
    (∃ M : Square, RectangleFree M ∧ weight M = 196) ∧
    (∀ M : Square, RectangleFree M → weight M ≤ 196) :=
  reduce width10Bound verified7 verified8

#print axioms exact196
end Z18Eq196
