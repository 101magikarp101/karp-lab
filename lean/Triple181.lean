import Search

/-! Exhaust the case with a normalized triple of type 3 at order 181. -/

namespace Cyclic.Search

theorem noTriple181 : run 181 13 #[] [0, 1, 3] (List.range 181) = false := by
  native_decide

end Cyclic.Search
