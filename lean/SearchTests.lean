import SearchSound

/-! Small regression cases for the search and its proof dependencies. -/

open Cyclic.Search

#print axioms Safe.run_ok

example : run 7 3 #[] [0, 1, 3] (List.range 7) = true := by decide
example : run 7 4 #[] [] (List.range 7) = false := by decide
example : run 13 4 #[] [9, 0, 3, 1] (List.range 13) = true := by decide
example : run 15 5 #[] [0, 1] (List.range 15) = false := by decide
