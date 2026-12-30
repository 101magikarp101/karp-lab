import Std

/-! Emit independent native evaluation modules and a checked aggregation.
All files are Lean. Changing even one shard index or omitting a branch
requires proving the corresponding goal in the driver. -/

def main (args : List String) : IO Unit := do
  let [dir, size] := args | throw (IO.userError "expected output directory and shard count")
  let n := size.toNat!
  if n == 0 || n > 1024 then throw (IO.userError "expected 1–1024 shards")
  let mut imports := "import Reduction\n"
  let mut body := "\nnamespace Z18Eq196.RectSearch\n"
  for d in [7,8] do
    body := body ++ s!"\ntheorem verified{d} : ∃ n, 0 < n ∧ ∀ s < n, shard {d} s n = true := by\n  refine ⟨{n}, by decide, ?_⟩\n  intro s h\n  match s with\n"
    for i in [:n] do
      let name := s!"Part{d}_{i}"
      let th := s!"checked{d}_{i}"
      let src := s!"import Pool\nnamespace Z18Eq196.RectSearch\ntheorem {th} : shard {d} {i} {n} = true := by native_decide\nend Z18Eq196.RectSearch\n"
      IO.FS.writeFile (dir ++ "/" ++ name ++ ".lean") src
      imports := imports ++ s!"import {name}\n"
      body := body ++ s!"  | {i} => exact {th}\n"
    body := body ++ s!"  | _ + {n} => omega\n"
  IO.FS.writeFile (dir ++ "/Verified.lean") (imports ++ "\nset_option maxRecDepth 16384\nset_option maxHeartbeats 20000000\n" ++ body ++ "\nend Z18Eq196.RectSearch\n")
