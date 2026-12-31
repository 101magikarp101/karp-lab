import Pruned

/-! Each natural number is a set of candidate next rows. Its bit m
represents row m. Intersect with one table entry per old pair.
At rem ≤ 8 with no column ties and minRow ≥ 4, extract the ≤ 64 live
candidates into a single UInt64 bitmask for register-speed DFS. -/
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

def nib11 : Array UInt64 :=
  ((List.range 2048).map fun m =>
    (List.range 11).foldl (fun acc j =>
      if (m >>> j) &&& 1 == 1 then acc ||| ((1 : UInt64) <<< (4 * j).toUInt64) else acc) 0).toArray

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

/-! ### Small-pool UInt64 bitmask engine for rem ≤ 8 -/

@[specialize] def allBits64 (bits : UInt64) (f : Nat → Bool) : Bool :=
  if h : bits == 0 then true
  else
    let b := Fast10.ctz64 bits
    if !f b then false
    else allBits64 (bits &&& (bits - 1)) f
termination_by bits.toNat
decreasing_by
  have hne : bits ≠ 0 := by simpa using h
  have hpos : 0 < bits.toNat := by
    cases h0 : bits.toNat with
    | zero => exact False.elim (hne (UInt64.toNat_inj.mp h0))
    | succ _ => omega
  have hsub : (bits - 1).toNat = bits.toNat - 1 :=
    UInt64.toNat_sub_of_le bits 1 (by rw [UInt64.le_iff_toNat_le]; change 1 ≤ bits.toNat; omega)
  rw [UInt64.toNat_and, hsub]
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by omega)

/-- Extract bits of a 2048-bit Nat in ascending order into a List Nat. -/
def bitsAsc (fuel s : Nat) (acc : List Nat) : List Nat :=
  match fuel with
  | 0 => acc
  | f + 1 =>
    if s == 0 then acc
    else
      let m := s.log2
      bitsAsc f (s % (1 <<< m)) (m :: acc)

/-- Extract live candidates from `pool` for weights `hi` down to `minD` in strict canonical
`(weight desc, mask asc)` order. -/
def extractCandsList (pool minD hi lo : Nat) : Nat → List (UInt32 × UInt32)
  | 0 =>
    if 0 < minD then []
    else
      let avail := pool &&& byWeight.getD 0 0
      let usable := if 0 == hi && lo != 0 then avail &&& atLeast.getD lo 0 else avail
      (bitsAsc 2048 usable []).map fun m => (m.toUInt32, 0)
  | d + 1 =>
    if d + 1 < minD then []
    else
      let avail := pool &&& byWeight.getD (d + 1) 0
      let usable := if d + 1 == hi && lo != 0 then avail &&& atLeast.getD lo 0 else avail
      let cur := (bitsAsc 2048 usable []).map fun m => (m.toUInt32, (d + 1).toUInt32)
      cur ++ extractCandsList pool minD hi lo d

def buildCompatMask (cands : Array UInt32) (prev : List UInt32) (mi : UInt32) (i : Nat) : UInt64 :=
  let rec go (j : Nat) (mask : UInt64) : UInt64 :=
    if h : j < cands.size then
      let mij := mi &&& cands[j]
      let ok := thin32 mij || prev.all (fun x => thin32 (x &&& mij))
      let nmask := if ok then mask ||| ((1 : UInt64) <<< j.toUInt64) else mask
      go (j + 1) nmask
    else mask
  termination_by cands.size - j
  go i 0

def buildCompatOld (cands : Array UInt32) (prev : List UInt32) : Array UInt64 :=
  (List.range cands.size).toArray.map fun i => buildCompatMask cands prev (cands.getD i 0) i

def buildColMask (cands : Array UInt32) (j : Nat) : UInt64 :=
  let ju := j.toUInt32
  let rec go (i : Nat) (mask : UInt64) : UInt64 :=
    if h : i < cands.size then
      let nmask := if ((cands[i] >>> ju) &&& 1) != 0 then mask ||| ((1 : UInt64) <<< i.toUInt64) else mask
      go (i + 1) nmask
    else mask
  termination_by cands.size - i
  go 0 0

def buildColMasks (cands : Array UInt32) : Array UInt64 :=
  (List.range 11).toArray.map fun j => buildColMask cands j

def filterByPair (cands : Array UInt32) (t : UInt32) (bits acc : UInt64) : UInt64 :=
  if h : bits == 0 then acc
  else
    let j := Fast10.ctz64 bits
    let nacc := if thin32 (cands.getD j 0 &&& t) then acc else acc &&& (~~~((1 : UInt64) <<< j.toUInt64))
    filterByPair cands t (bits &&& (bits - 1)) nacc
termination_by bits.toNat
decreasing_by
  have hne : bits ≠ 0 := by simpa using h
  have hpos : 0 < bits.toNat := by
    cases h0 : bits.toNat with
    | zero => exact False.elim (hne (UInt64.toNat_inj.mp h0))
    | succ _ => omega
  have hsub : (bits - 1).toNat = bits.toNat - 1 :=
    UInt64.toNat_sub_of_le bits 1 (by rw [UInt64.le_iff_toNat_le]; change 1 ≤ bits.toNat; omega)
  rw [UInt64.toNat_and, hsub]
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by omega)

def filterByNew (cands : Array UInt32) (mi : UInt32) (live : UInt64) : List UInt32 → UInt64
  | [] => live
  | x :: xs =>
    let t := x &&& mi
    let nlive := if thin32 t then live else filterByPair cands t live live
    filterByNew cands mi nlive xs

def applyColMasks (colMasks : Array UInt64) (rem : UInt32) (colRem : UInt64) (live : UInt64) : UInt64 :=
  if colRem == 0 then live
  else
    let rec go : Nat → UInt64 → UInt64
      | 0, lv => lv
      | j' + 1, lv =>
        let r := ((colRem >>> (4 * j').toUInt64) &&& (0xf : UInt64)).toUInt32
        if r == 0 then go j' lv
        else if r > rem then 0
        else if r == rem then
          let nlv := lv &&& colMasks.getD j' 0
          if nlv == 0 then 0 else go j' nlv
        else if (lv &&& colMasks.getD j' 0) == 0 then 0 else go j' lv
    go 11 live

def initColRem (prev : List UInt32) : UInt64 :=
  (List.range 11).foldl (fun cr j =>
    let cnt := (prev.filter fun m => ((m >>> j.toUInt32) &&& 1) != 0).length
    let r := if cnt ≥ 8 then 0 else 8 - cnt
    cr ||| (r.toUInt64 <<< (4 * j).toUInt64)) 0

def dfsSmall (start : Nat) (cands weights : Array UInt32) (compatOld colMasks : Array UInt64)
    (oldPrev : List UInt32) : Nat → UInt32 → UInt64 → UInt64 → List UInt32 → Bool
  | 0, need, colRem, _, newPrev =>
    if need != 0 || colRem != 0 then true
    else cut11 start (newPrev ++ oldPrev) 0
  | r + 1, need, colRem, live, newPrev =>
    let remU := (r + 1).toUInt32
    let lv := applyColMasks colMasks remU colRem live
    if lv == 0 then true
    else
      allBits64 lv fun i =>
        let w := weights.getD i 0
        if w * remU < need then true
        else
          let mi := cands.getD i 0
          let nneed := if w ≥ need then 0 else need - w
          let nz := (colRem ||| (colRem >>> 1) ||| (colRem >>> 2) ||| (colRem >>> 3)) &&& (0x1111111111111111 : UInt64)
          let ncr := colRem - (nz &&& nib11.getD mi.toNat 0)
          let tailMask := (~~~(0 : UInt64)) <<< i.toUInt64
          let nlive := filterByNew cands mi (lv &&& tailMask &&& compatOld.getD i 0) newPrev
          dfsSmall start cands weights compatOld colMasks oldPrev r nneed ncr nlive (mi :: newPrev)

def tree (start s n : Nat) : Nat → Nat → Nat → Nat → UInt32 → List Nat → Nat → Bool
  | 0, need, _, _, _, prev, _ =>
    decide (0 < need) || cut11 start (prev.map Nat.toUInt32) 0
  | r+1, need, hi, lo, ties, prev, pool =>
    let rem := r+1
    let stop := if rem > 13 && rem != 16 then false else pruned start (prev.map Nat.toUInt32) rem
    if skip s n rem prev || stop then true else
    let minRow := if need > hi * r then need - hi * r else 0
    if rem ≤ 8 && ties == 0 && minRow ≥ 4 then
      let pairs := extractCandsList pool minRow hi lo hi
      if pairs.length ≤ 64 then
        if pairs.isEmpty then true
        else
          let cands := (pairs.map Prod.fst).toArray
          let weights := (pairs.map Prod.snd).toArray
          let oldPrev := prev.map Nat.toUInt32
          let compatOld := buildCompatOld cands oldPrev
          let colMasks := buildColMasks cands
          let cr := initColRem oldPrev
          let live0 : UInt64 := if cands.size == 64 then ~~~(0 : UInt64) else ((1 : UInt64) <<< cands.size.toUInt64) - 1
          dfsSmall start cands weights compatOld colMasks oldPrev rem need.toUInt32 cr live0 []
      else
        let allowed := pool
        allDown hi fun d =>
          if d * rem < need then true else
          let avail := allowed &&& byWeight.getD d 0
          let usable := if d == hi && lo != 0 then avail &&& atLeast.getD lo 0 else avail
          schedule rem (fun m =>
            let next := shrink m pool prev
            tree start s n r (need-d) d m 0 (m::prev) next)
            usable
    else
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
