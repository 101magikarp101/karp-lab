import Std

/-! Emit independent native evaluation modules and checked aggregations
for both Width 10 (40 shards) and Width 11 (2*n shards).
All files are Lean. Changing even one shard index or omitting a branch
requires proving the corresponding goal in the driver. -/

def writeShard10 (dir : String) (load need hi lo e s n : Nat) : IO Unit := do
  let name := s!"W10_{load}_{s}"
  let th := s!"w10_{load}_{s}"
  let src := s!"import Certified10\nnamespace Z18Eq196.Fast10\ntheorem {th} : check10Shard {load} {hi} {lo} {need} {e} {s} {n} = true := by native_decide\nend Z18Eq196.Fast10\n"
  IO.FS.writeFile (dir ++ "/" ++ name ++ ".lean") src

def emitShards10 (dir : String) : IO Unit := do
  for s in [:10] do
    writeShard10 dir 105 5 10 9 197 s 10
    writeShard10 dir 104 4 10 8 197 s 10
  for s in [:20] do
    writeShard10 dir 103 3 10 7 197 s 20

def main (args : List String) : IO Unit := do
  match args with
  | ["shards10", dir] => emitShards10 dir
  | [dir, size] =>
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
  | _ => throw (IO.userError "usage: Generate.lean shards10 <dir> | Generate.lean <partsDir> <n>")
