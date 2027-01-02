import Lean
/-! Prints `module first last name` for declarations that the given theorems do not use, for `package.py`.
Usage: lean --run unused.lean MODULE ROOT... (with LEAN_PATH set) -/
open Lean
partial def close (env : Environment) (todo : List Name) (seen : NameSet) : NameSet :=
  match todo with
  | [] => seen
  | n :: todo => if seen.contains n then close env todo seen else
    let seen := seen.insert n
    match env.find? n with
    | none => close env todo seen
    | some c =>
      let more := c.type.getUsedConstants.toList ++ (match c.value? (allowOpaque := true) with | some v => v.getUsedConstants.toList | none => [])
      let more := more ++ match c with
        | .inductInfo i => i.ctors | .ctorInfo i => [i.induct] | .recInfo i => i.all | _ => []
      close env (more ++ todo) seen
unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let mod := args.head!.toName; let roots := args.tail!.map String.toName
  let env ← importModules #[{module := mod}] {} (loadExts := true)
  let used := close env roots {}
  let mine := env.header.moduleNames.zip env.header.moduleData |>.filter fun (m, _) => args.tail!.length > 0 && m.getRoot == m
  for (m, d) in mine do
    -- a source range is kept if anything declared in it is used
    let mut keep : Std.HashSet (Nat × Nat) := {}; let mut all : Array (Nat × Nat × Name) := #[]
    for n in d.constNames do
      let r? := declRangeExt.find? (level := .server) env n
      let some r := r? | continue
      let k := (r.range.pos.line, r.range.endPos.line)
      all := all.push (k.1, k.2, n)
      if used.contains n || used.toList.any (fun u => n.isPrefixOf u) then keep := keep.insert k
    for (a, b, n) in all do
      unless keep.contains (a, b) do IO.println s!"{m} {a} {b} {n}"
