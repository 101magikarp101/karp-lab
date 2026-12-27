import Search

/-! Exhaust the case with a normalized triple of type 3 at order 209. -/

namespace Cyclic.Search

theorem noTriple209 : run 209 14 #[] [0, 1, 3] (List.range 209) = false := by
  native_decide

end Cyclic.Search
