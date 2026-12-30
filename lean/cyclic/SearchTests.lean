import Cases
import Profile

/-! Small regression cases for the search and its proof dependencies. -/

open Cyclic.Search

#print axioms Safe.run_ok
#print axioms bound_of_runs
#print axioms Cyclic.profile_of_bound

example : run 7 3 #[] [0, 1, 3] (List.range 7) = true := by decide
example : run 7 4 #[] [] (List.range 7) = false := by decide
example : run 13 4 #[] [9, 0, 3, 1] (List.range 13) = true := by decide
example : run 15 5 #[] [0, 1] (List.range 15) = false := by decide

-- A triple of type 3 is excluded in either order of its first two marks.
example : run 7 3 (bans 7 false) [1, 0, 3] (List.range 7) = false := by native_decide

-- Scaling the ruler {0, 1, 3} modulo 7 by three puts it in the residual domain.
example : run 21 3 #[] [0] (residual 21) = true := by native_decide

-- Exercise the four-case proof on a small odd composite.
example : Cyclic.SizeBound 9 3 := by
  apply bound_of_runs (k := 4) (by decide) (by decide) (by decide)
  all_goals native_decide
