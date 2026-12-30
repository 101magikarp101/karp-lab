import PackSound
namespace Pack

def ten := parse (include_str "../../experiments/z18/load103-lean.txt")

theorem tenReplay : ten.length = 2892 ∧ ten.all runTen = true := by
  rw [← parallelAll_eq runTen 6]
  native_decide

theorem noTenCompletion {rows : Core} (mem : rows ∈ ten)
    {xs : List Nat} (len : xs.length = 8) (pack : Admissible (rules rows 10) xs) :
    (xs.map size).sum < 84 := by
  have pass := List.all_eq_true.mp tenReplay.2 rows mem
  exact unordered ((Bool.and_eq_true _ _).mp pass).2 len pack

end Pack
