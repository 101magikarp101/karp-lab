import Pruned

/-! Each natural number is a set of candidate next rows. Its bit m
represents row m. Intersect with one table entry per old pair. -/
namespace Z18Eq196.RectSearch

def tab (p : Nat → Bool) : Nat :=
  (List.range 2048).foldr (fun m acc => if p m then acc ||| (1 <<< m) else acc) 0

def byWeight := ((List.range 12).map fun d =>
  tab fun m => (pop32 m.toUInt32).toNat == d).toArray

def byPair := ((List.range 2048).map fun t =>
  tab fun m => thin32 ((m &&& t).toUInt32)).toArray

def byTie := ((List.range 1024).map fun t =>
  tab fun m => aligned32 t.toUInt32 m.toUInt32).toArray

def atLeast := ((List.range 2048).map fun t =>
  tab fun m => decide (t ≤ m)).toArray

def shrink (m : Nat) (p : Nat) : List Nat → Nat
  | [] => p
  | x::xs =>
    let t := x &&& m
    let q := if thin32 t.toUInt32 then p else p &&& byPair.getD t 0
    shrink m q xs

@[specialize] def foreachMask (f : Nat → Bool) : Nat → Nat → Bool
  | 0,s => s == 0
  | fuel+1,s =>
    if s == 0 then true
    else
      let m := s.log2
      f m && foreachMask f fuel (s % (1 <<< m))

@[specialize] def parallelMasks (f : Nat → Bool) : Nat → Nat → Bool
  | 0,s => s == 0
  | fuel+1,s =>
    if s == 0 then true else
      let m := s.log2
      let task := Task.spawn fun _ => f m
      parallelMasks f fuel (s % (1 <<< m)) && task.get

@[inline] def schedule (rem : Nat) (f : Nat → Bool) (s : Nat) :=
  if rem == 12 || rem == 11 then parallelMasks f 2048 s else foreachMask f 2048 s

def bucket (n : Nat) (rs : List Nat) : Nat :=
  (rs.foldl (fun h m => (h * 16777619) ^^^ m.toUInt64) (2166136261 : UInt64)).toNat % n

def skip (s n rem : Nat) (prev : List Nat) :=
  rem == 11 && n > 1 && bucket n prev != s

def tree (start s n : Nat) : Nat → Nat → Nat → Nat → UInt32 → List Nat → Nat → Bool
  | 0, need, _, _, _, prev, _ =>
    decide (0 < need) || cut11 start (prev.map Nat.toUInt32) 0
  | r+1, need, hi, lo, ties, prev, pool =>
    let rem := r+1
    let stop := if rem > 13 && rem != 16 then false else pruned start (prev.map Nat.toUInt32) rem
    if skip s n rem prev || stop then true else
    let allowed := if ties == 0 then pool else pool &&& byTie.getD ties.toNat 0
    allDown hi fun d =>
      if d * rem < need then true else
      let avail := allowed &&& byWeight.getD d 0
      let usable := if d == hi && lo != 0 then avail &&& atLeast.getD lo 0 else avail
      schedule rem (fun m =>
        let next := shrink m pool prev
        tree start s n r (need-d) d m (nextTies ties m.toUInt32) (m::prev) next)
        usable

def shard (d s n : Nat) := tree d s n 17 110 11 0 (initTies 11) [] ((1 <<< 2048)-1)
def pooled (d : Nat) := shard d 0 1
end Z18Eq196.RectSearch
