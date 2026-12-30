import PackSound

namespace Pack

def batch : List Core :=
  parse (include_str "../../experiments/z18/load110-d6-4222-core.txt") ++
  parse (include_str "../../experiments/z18/load110-m7p5-d6-survivors.txt")

theorem replay : batch.length = 57 ∧ batch.all run = true := by
  rw [← parallelAll_eq run 3]
  native_decide

/-- All 57 stored cores fail even the relaxed pairwise packing test.
Coverage of the search generating the batch is a separate obligation. -/
theorem noCompletion {rows : Core} (mem : rows ∈ batch)
    {xs : List Nat} (len : xs.length = 7) (pack : Admissible (rules rows 11) xs) :
    (xs.map size).sum < 76 := by
  have pass := List.all_eq_true.mp replay.2 rows mem
  exact unordered ((Bool.and_eq_true _ _).mp pass).2 len pack

end Pack
