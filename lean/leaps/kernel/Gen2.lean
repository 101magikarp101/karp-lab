import Gen
/-! Generators for the grouped search. Nothing here is trusted. -/
namespace Karp.Gen
open Lean Elab Command

/-- Tables for the grouped search: wide signatures, four-set numbers, and places in the pool of size 6. -/
elab "groupTables " k:num ns:ident : command => do
  let k := k.getNat; let ns := (← getCurrNamespace) ++ ns.getId
  let l4 := four k
  defList (ns ++ `NW) ((List.range k).map (avoidA 64 l4)); defNat (ns ++ `oW) (packA 64 (l4.map fun _ => 1))
  let (xp, xT) := lookT 9 ((Array.range l4.size).map fun t => (2^(64*t+64) - 1, t))
  defNat (ns ++ `xp) xp; defNat (ns ++ `xT) xT
  let ps := setsOf k 6
  let pl := (Array.range ps.size).foldl (fun a i => a.set! ps[i]! i) (Array.replicate (2^k) 0)
  defNat (ns ++ `sT) (packA 9 pl)
end Karp.Gen
