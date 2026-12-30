import Pack

/-!
Bitset-pool native Lean 4 engine for Width 10 (k = 10, 17 rows, totalW = 197).
Matches `solvers/z18_anchor_mt.cpp`'s 4xUInt64 bitset `Pool` architecture:
  - Each popcount bucket d ∈ 0..10 has ≤ C(10,5) = 252 ≤ 256 masks = 4 UInt64 words!
  - Precomputed flat tables: `avoid4`, `canon`, `containing`, `triLo10`, `triHi10`, `nib10`.
  - De Bruijn `ctz64` bit-scan iterates ONLY over valid surviving candidates.
  - `isCanon4` prefix-canonicality check at depth 4 (valid by `Rect.Canon`).
  - Precomputed 120-bit column-triple BB (`collectRows10`) + `noExcessHigh` + `Pack.check` fallback.
  - Sharded `check10Shard` for true 10-core `make -j 10` parallel `.olean` compilation.
-/
namespace Z18Eq196.Fast10

@[inline] def clear32 (x : UInt32) : UInt32 := x &&& (x - 1)
@[inline] def thin32 (x : UInt32) : Bool := clear32 (clear32 (clear32 x)) == 0

@[inline] def pop32 (x : UInt32) : UInt32 :=
  let x := x - ((x >>> 1) &&& (0x55555555 : UInt32))
  let x := (x &&& (0x33333333 : UInt32)) + ((x >>> 2) &&& (0x33333333 : UInt32))
  let x := (x + (x >>> 4)) &&& (0x0f0f0f0f : UInt32)
  let x := x + (x >>> 8)
  (x + (x >>> 16)) &&& (0x3f : UInt32)

@[inline] def pop64 (x : UInt64) : UInt32 :=
  let x := x - ((x >>> 1) &&& (0x5555555555555555 : UInt64))
  let x := (x &&& (0x3333333333333333 : UInt64)) + ((x >>> 2) &&& (0x3333333333333333 : UInt64))
  let x := (x + (x >>> 4)) &&& (0x0f0f0f0f0f0f0f0f : UInt64)
  let x := x + (x >>> 8)
  let x := x + (x >>> 16)
  ((x + (x >>> 32)) &&& (0x7f : UInt64)).toUInt32

def debruijn64 : Array Nat := #[
  0, 1, 48, 2, 57, 49, 28, 3, 61, 58, 50, 42, 38, 29, 17, 4,
  62, 55, 59, 36, 53, 51, 43, 22, 45, 39, 33, 30, 24, 18, 12, 5,
  63, 47, 56, 27, 60, 41, 37, 16, 54, 35, 52, 21, 44, 32, 23, 11,
  46, 26, 40, 15, 34, 20, 31, 10, 25, 14, 19, 9, 13, 8, 7, 6
]

@[inline] def ctz64 (x : UInt64) : Nat :=
  let lsb := x &&& (~~~x + 1)
  let idx := ((lsb * (0x03f79d71b4cb0a89 : UInt64)) >>> 58).toNat
  debruijn64.getD idx 0

@[inline] def aligned32 (ties m : UInt32) : Bool :=
  (ties &&& (m >>> 1) &&& (~~~m)) == 0

@[inline] def nextTies (ties m : UInt32) : UInt32 :=
  ties &&& (~~~(m ^^^ (m >>> 1)))

/-- Buckets for width 10: `bks10[d]` has all 10-bit masks of popcount `d` in ascending order. -/
def bks10 : Array (Array UInt32) :=
  let all := ((List.range 1024).map Nat.toUInt32).toArray
  (List.range 11).toArray.map fun d =>
    all.filter fun m => (pop32 m).toNat == d

/-- 4 unboxed UInt64 words (stored inline as 32 scalar bytes in Lean's C runtime — ZERO per-word boxing!). -/
structure Word4 where
  w0 : UInt64
  w1 : UInt64
  w2 : UInt64
  w3 : UInt64
  deriving Inhabited

@[inline] def Word4.and (a b : Word4) : Word4 :=
  ⟨a.w0 &&& b.w0, a.w1 &&& b.w1, a.w2 &&& b.w2, a.w3 &&& b.w3⟩

@[inline] def Word4.setBit (a : Word4) (idx : Nat) : Word4 :=
  let bit : UInt64 := (1 : UInt64) <<< (idx &&& 63).toUInt64
  match idx >>> 6 with
  | 0 => { a with w0 := a.w0 ||| bit }
  | 1 => { a with w1 := a.w1 ||| bit }
  | 2 => { a with w2 := a.w2 ||| bit }
  | _ => { a with w3 := a.w3 ||| bit }

@[inline] def Word4.getWord (a : Word4) (w : Nat) : UInt64 :=
  match w with
  | 0 => a.w0
  | 1 => a.w1
  | 2 => a.w2
  | _ => a.w3

def fullPool10 : Array Word4 := Id.run do
  let mut p : Array Word4 := Array.replicate 11 ⟨0, 0, 0, 0⟩
  for d in [:11] do
    let sz := (bks10.getD d #[]).size
    let mut w : Word4 := ⟨0, 0, 0, 0⟩
    for idx in [:sz] do w := w.setBit idx
    p := p.set! d w
  return p

def avoid4Table : Array Word4 := Id.run do
  let mut tbl : Array Word4 := Array.replicate (1024 * 11) ⟨0, 0, 0, 0⟩
  for common in [:1024] do
    let cu := common.toUInt32
    let base := common * 11
    for d in [:11] do
      let bk := bks10.getD d #[]
      let mut w : Word4 := ⟨0, 0, 0, 0⟩
      for idx in [:bk.size] do
        if thin32 (bk.getD idx 0 &&& cu) then w := w.setBit idx
      tbl := tbl.set! (base + d) w
  return tbl

def canonTable : Array Word4 := Id.run do
  let mut tbl : Array Word4 := Array.replicate (512 * 11) ⟨0, 0, 0, 0⟩
  for ties in [:512] do
    let tu := ties.toUInt32
    let base := ties * 11
    for d in [:11] do
      let bk := bks10.getD d #[]
      let mut w : Word4 := ⟨0, 0, 0, 0⟩
      for idx in [:bk.size] do
        if aligned32 tu (bk.getD idx 0) then w := w.setBit idx
      tbl := tbl.set! (base + d) w
  return tbl

def containTable : Array Word4 := Id.run do
  let mut tbl : Array Word4 := Array.replicate (1024 * 11) ⟨0, 0, 0, 0⟩
  for req in [:1024] do
    let ru := req.toUInt32
    let base := req * 11
    for d in [:11] do
      let bk := bks10.getD d #[]
      let mut w : Word4 := ⟨0, 0, 0, 0⟩
      for idx in [:bk.size] do
        if (bk.getD idx 0 &&& ru) == ru then w := w.setBit idx
      tbl := tbl.set! (base + d) w
  return tbl

def nib10 : Array UInt64 :=
  ((List.range 1024).map fun m =>
    (List.range 10).foldl (fun acc j =>
      if (m >>> j) &&& 1 == 1 then acc ||| ((1 : UInt64) <<< (4 * j).toUInt64) else acc) 0).toArray

def makeTriTables10 : Array UInt64 × Array UInt64 := Id.run do
  let mut tMasks : Array UInt32 := Array.mkEmpty 120
  for a in [:10] do
    for b in [a+1:10] do
      for c in [b+1:10] do
        tMasks := tMasks.push (((1 : UInt32) <<< a.toUInt32) ||| ((1 : UInt32) <<< b.toUInt32) ||| ((1 : UInt32) <<< c.toUInt32))
  let mut lo : Array UInt64 := Array.mkEmpty 1024
  let mut hi : Array UInt64 := Array.mkEmpty 1024
  for m in [:1024] do
    let mu := m.toUInt32
    let mut wl : UInt64 := 0
    let mut wh : UInt64 := 0
    for idx in [:64] do
      let tm := tMasks.getD idx 0
      if (mu &&& tm) == tm then wl := wl ||| ((1 : UInt64) <<< idx.toUInt64)
    for idx in [64:120] do
      let tm := tMasks.getD idx 0
      if (mu &&& tm) == tm then wh := wh ||| ((1 : UInt64) <<< (idx - 64).toUInt64)
    lo := lo.push wl
    hi := hi.push wh
  return (lo, hi)

def triTables10 : Array UInt64 × Array UInt64 := makeTriTables10
def triLo10 : Array UInt64 := triTables10.1
def triHi10 : Array UInt64 := triTables10.2

def initColRem10 (minCol : Nat) : UInt64 :=
  (List.range 10).foldl (fun acc j => acc ||| (minCol.toUInt64 <<< (4 * j).toUInt64)) 0

@[inline] def checkCols10 (rem : UInt32) (colRem : UInt64) : UInt32 :=
  if rem ≥ 10 then 0
  else Id.run do
    let mut forced : UInt32 := 0
    let mut j : UInt32 := 0
    while j < 10 do
      let r := ((colRem >>> (4 * j).toUInt64) &&& (0xf : UInt64)).toUInt32
      if r > rem then return (0xffffffff : UInt32)
      if r == rem then forced := forced ||| ((1 : UInt32) <<< j)
      j := j + 1
    return forced

def collectRows10 (rows : Array UInt32) (minSz : UInt32) (topBit : UInt32) :
    Nat → UInt32 → UInt32 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Array UInt32 → Array UInt32
  | 0, sz, cur, _, _, _, _, _, _, acc =>
    if sz ≥ minSz then acc.push (cur ||| topBit) else acc
  | i + 1, sz, cur, c1l, c2l, c3l, c1h, c2h, c3h, acc =>
    if sz + (i + 1).toUInt32 < minSz then acc
    else
      let m := (rows.getD i 0).toNat
      let rl := triLo10.getD m 0
      let rh := triHi10.getD m 0
      let acc :=
        if (c3l &&& rl) != 0 || (c3h &&& rh) != 0 then acc
        else
          let n3l := c3l ||| (c2l &&& rl)
          let n2l := c2l ||| (c1l &&& rl)
          let n1l := c1l ||| rl
          let n3h := c3h ||| (c2h &&& rh)
          let n2h := c2h ||| (c1h &&& rh)
          let n1h := c1h ||| rh
          collectRows10 rows minSz topBit i (sz + 1) (cur ||| ((1 : UInt32) <<< i.toUInt32))
            n1l n2l n3l n1h n2h n3h acc
      if sz + i.toUInt32 < minSz then acc
      else collectRows10 rows minSz topBit i sz cur c1l c2l c3l c1h c2h c3h acc

def allIdx (a : Array UInt32) (i : Nat) (f : Nat → UInt32 → Bool) : Bool :=
  if h : i < a.size then
    if !f i a[i] then false
    else allIdx a (i + 1) f
  else true
termination_by a.size - i

def noExcessHigh (two : Array UInt32) : Nat → Nat → Array UInt32 → Bool
  | _, 0, _ => false
  | 0, _, _ => true
  | rem + 1, needExc, high =>
    allIdx high 0 fun i m =>
      let ex := (pop32 m).toNat - 10
      if ex ≥ needExc then false
      else
        let next := Id.run do
          let mut out : Array UInt32 := Array.mkEmpty (high.size - i)
          for j in [i:high.size] do
            let n := high.getD j 0
            let both := m &&& n
            if two.all fun t => thin32 (both &&& t) then
              out := out.push n
          return out
        noExcessHigh two rem (needExc - ex) next

def leafReject10 (outNeed : Nat) (revRows : List UInt32) : Bool :=
  let rowsArr := revRows.reverse.toArray
  let all56 : UInt64 := ((1 : UInt64) <<< 56) - 1
  let h1 := collectRows10 rowsArr 10 ((1 : UInt32) <<< 17) 17 0 0 (~~~(0 : UInt64)) 0 0 all56 0 0 #[]
  let high := collectRows10 rowsArr 11 0 17 0 0 0 0 0 0 0 0 h1
  if high.isEmpty then true
  else
    let cols : Array UInt32 := (List.range 10).toArray.map fun j =>
      revRows.foldl (fun acc r => (acc <<< 1) ||| ((r >>> j.toUInt32) &&& 1)) 1
    let pairsArr : Array UInt32 := Id.run do
      let mut ps : Array UInt32 := Array.mkEmpty 45
      for a in [:10] do
        let ca := cols.getD a 0
        for b in [a+1:10] do
          let cab := ca &&& cols.getD b 0
          if !thin32 cab then ps := ps.push cab
      return ps
    if noExcessHigh pairsArr 8 (outNeed - 80) high then true
    else
      -- Fast BB-collected `all` (size ≥ 10) instead of scanning 109,500 masks!
      let a1 := collectRows10 rowsArr 9 ((1 : UInt32) <<< 17) 17 0 0 (~~~(0 : UInt64)) 0 0 all56 0 0 #[]
      let all := collectRows10 rowsArr 10 0 17 0 0 0 0 0 0 0 0 a1
      let rowsNat := rowsArr.toList.map UInt32.toNat
      let r := Pack.rules rowsNat 10
      let three := Pack.fastList r.three
      let two := Pack.fastList r.two
      Pack.reject32 three two all 8 outNeed high []

def isCanon4 (r0 r1 r2 r3 : UInt32) : Bool := Id.run do
  let rs : Array UInt32 := #[r0, r1, r2, r3]
  let ps : Array UInt32 := #[pop32 r0, pop32 r1, pop32 r2, pop32 r3]
  let perms : Array (Array Nat) := #[
    #[0,1,3,2], #[0,2,1,3], #[0,2,3,1], #[0,3,1,2], #[0,3,2,1],
    #[1,0,2,3], #[1,0,3,2], #[1,2,0,3], #[1,2,3,0], #[1,3,0,2], #[1,3,2,0],
    #[2,0,1,3], #[2,0,3,1], #[2,1,0,3], #[2,1,3,0], #[2,3,0,1], #[2,3,1,0],
    #[3,0,1,2], #[3,0,2,1], #[3,1,0,2], #[3,1,2,0], #[3,2,0,1], #[3,2,1,0]
  ]
  for perm in perms do
    let p0 := perm.getD 0 0; let p1 := perm.getD 1 0
    let p2 := perm.getD 2 0; let p3 := perm.getD 3 0
    if ps.getD p0 0 != ps.getD 0 0 || ps.getD p1 0 != ps.getD 1 0 ||
       ps.getD p2 0 != ps.getD 2 0 || ps.getD p3 0 != ps.getD 3 0 then continue
    let a0 := rs.getD p0 0; let a1 := rs.getD p1 0
    let a2 := rs.getD p2 0; let a3 := rs.getD p3 0
    let mut cols : Array UInt32 := Array.mkEmpty 10
    for j in [:10] do
      let ju := j.toUInt32
      let h := (((a0 >>> ju) &&& 1) <<< 3) ||| (((a1 >>> ju) &&& 1) <<< 2) |||
               (((a2 >>> ju) &&& 1) <<< 1) ||| ((a3 >>> ju) &&& 1)
      cols := cols.push h
    for i in [1:10] do
      let v := cols.getD i 0
      let mut t := i
      while t > 0 && cols.getD (t - 1) 0 < v do
        cols := cols.set! t (cols.getD (t - 1) 0)
        t := t - 1
      cols := cols.set! t v
    let mut b0 : UInt32 := 0; let mut b1 : UInt32 := 0
    let mut b2 : UInt32 := 0; let mut b3 : UInt32 := 0
    for j in [:10] do
      let c := cols.getD j 0
      let bit := (1 : UInt32) <<< j.toUInt32
      if (c &&& 8) != 0 then b0 := b0 ||| bit
      if (c &&& 4) != 0 then b1 := b1 ||| bit
      if (c &&& 2) != 0 then b2 := b2 ||| bit
      if (c &&& 1) != 0 then b3 := b3 ||| bit
    if b0 < r0 then return false
    if b0 == r0 then
      if b1 < r1 then return false
      if b1 == r1 then
        if b2 < r2 then return false
        if b2 == r2 && b3 < r3 then return false
  return true

/-- Tail-recursive pool update (zero ForInStep/Prod allocations!). -/
def updateBucket (pool : Array Word4) (base : Nat) (v upper : Nat) : Array Word4 :=
  if v > upper then pool
  else
    let cur := pool.getD v ⟨0,0,0,0⟩
    let av := avoid4Table.getD (base + v) ⟨0,0,0,0⟩
    let w0 := cur.w0 &&& av.w0
    let w1 := cur.w1 &&& av.w1
    let w2 := cur.w2 &&& av.w2
    let w3 := cur.w3 &&& av.w3
    let next :=
      if w0 != cur.w0 || w1 != cur.w1 || w2 != cur.w2 || w3 != cur.w3 then
        pool.set! v ⟨w0, w1, w2, w3⟩
      else pool
    updateBucket next base (v + 1) upper
termination_by upper + 1 - v

def updatePool (pool : Array Word4) : List UInt32 → UInt32 → Nat → Nat → Array Word4
  | [], _, _, _ => pool
  | r :: rs, m, floorRow, upper =>
    let common := m &&& r
    let next := if thin32 common then pool else updateBucket pool (common.toNat * 11) floorRow upper
    updatePool next rs m floorRow upper

@[inline] def checkCols10Loop (rem : UInt32) (colRem : UInt64) : Nat → UInt32 → UInt32
  | 0, forced => forced
  | j + 1, forced =>
    let r := ((colRem >>> (4 * j).toUInt64) &&& (0xf : UInt64)).toUInt32
    if r > rem then (0xffffffff : UInt32)
    else
      let nf := if r == rem then forced ||| ((1 : UInt32) <<< j.toUInt32) else forced
      checkCols10Loop rem colRem j nf

@[inline] def checkCols10Fast (rem : UInt32) (colRem : UInt64) : UInt32 :=
  if rem ≥ 10 then 0 else checkCols10Loop rem colRem 10 0

@[specialize] def allBits (bits : UInt64) (f : Nat → Bool) : Bool :=
  if h : bits == 0 then true
  else
    let b := ctz64 bits
    if !f b then false
    else allBits (bits &&& (bits - 1)) f
termination_by bits.toNat
decreasing_by
  have hne : bits ≠ 0 := by simpa using h
  have hpos : 0 < bits.toNat := by
    cases h0 : bits.toNat with
    | zero => exact False.elim (hne (UInt64.toNat_inj.mp h0))
    | succ _ => omega
  have hsub : (bits - 1).toNat = bits.toNat - 1 :=
    UInt64.toNat_sub_of_le bits 1 (by rw [UInt64.le_iff_toNat_le]; simp; omega)
  rw [UInt64.toNat_and, hsub]
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by omega)

@[specialize] def allWords (startW : Nat) (f : Nat → Bool) : Bool :=
  let rec go (w : Nat) : Bool :=
    if w ≥ 4 then true
    else if !f w then false
    else go (w + 1)
  termination_by 4 - w
  go startW

@[specialize] def allDownRange (hi lo : Nat) (f : Nat → Bool) : Bool :=
  if hi < lo then true
  else if !f hi then false
  else match hi with
    | 0 => true
    | h' + 1 => allDownRange h' lo f

/-- Pure tail-recursive, `@[specialize]`-inlined bitset-pool DFS for width 10. -/
def dfsPool10 (outNeed floorRow : Nat) :
    Nat → UInt32 → Nat → Nat → UInt32 → UInt64 → UInt32 → Array Word4 → List UInt32 → Bool
  | 0, left, _, _, _, _, defSum, _, prev =>
    if left != 0 || defSum != 0 then true
    else leafReject10 outNeed prev
  | rem + 1, left, hiPop, startIdx, ties, colRem, defSum, pool, prev =>
    let remU := (rem + 1).toUInt32
    if defSum > left || left.toNat < floorRow * (rem + 1) then true
    else
      let canonOk :=
        if rem == 12 then
          match prev with
          | [r3, r2, r1, r0] => isCanon4 r0 r1 r2 r3
          | _ => true
        else true
      if !canonOk then true
      else
        let forced := checkCols10Fast remU colRem
        if forced == (0xffffffff : UInt32) then true
        else
          let low := (left.toNat + rem) / (rem + 1)
          let high := min hiPop (left.toNat - floorRow * rem)
          let canonBase := ties.toNat * 11
          let contBase := forced.toNat * 11
          let hasForced := forced != 0
          allDownRange high low fun d =>
            let begin := if d == hiPop then startIdx else 0
            let startW := begin >>> 6
            let beginMod := (begin &&& 63).toUInt64
            let bk := bks10.getD d #[]
            let pW := pool.getD d ⟨0,0,0,0⟩
            let cW := canonTable.getD (canonBase + d) ⟨0,0,0,0⟩
            let fW := if hasForced then containTable.getD (contBase + d) ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩
            allWords startW fun w =>
              let b0 := pW.getWord w &&& cW.getWord w
              let b1 := if hasForced then b0 &&& fW.getWord w else b0
              let bits := if w == startW then b1 &&& ((~~~(0 : UInt64)) <<< beginMod) else b1
              let wOff := w <<< 6
              allBits bits fun b =>
                let kIdx := wOff + b
                let m := bk.getD kIdx 0
                let nt := nextTies ties m
                let nz := (colRem ||| (colRem >>> 1) ||| (colRem >>> 2) ||| (colRem >>> 3)) &&& (0x1111111111111111 : UInt64)
                let dec := nz &&& nib10.getD m.toNat 0
                let ncr := colRem - dec
                let ndef := defSum - pop64 dec
                let nleft := left - d.toUInt32
                let nupper := if rem == 0 then 0 else min d (nleft.toNat - floorRow * (rem - 1))
                let npool := if rem == 0 then pool else updatePool pool prev m floorRow nupper
                dfsPool10 outNeed floorRow rem nleft d kIdx nt ncr ndef npool (m :: prev)

/-- Run width-10 bitset-pool verification for shard `shardIdx` of `numShards` (split at depth 4). -/
def check10Shard (target maxPop minCol floorRow totalW shardIdx numShards : Nat) : Bool :=
  let outNeed := totalW - 10 - target
  let ties0 : UInt32 := 511
  let cr0 := initColRem10 minCol
  let def0 : UInt32 := (10 * minCol).toUInt32
  if numShards ≤ 1 then
    dfsPool10 outNeed floorRow 17 target.toUInt32 (min 10 maxPop) 0 ties0 cr0 def0 fullPool10 []
  else
    let rec collect4 : Nat → UInt32 → Nat → Nat → UInt32 → UInt64 → UInt32 → Array Word4 → List UInt32 →
        Array (UInt32 × Nat × Nat × UInt32 × UInt64 × UInt32 × Array Word4 × List UInt32) →
        Array (UInt32 × Nat × Nat × UInt32 × UInt64 × UInt32 × Array Word4 × List UInt32)
      | 0, left, hiPop, startIdx, ties, colRem, defSum, pool, prev, acc =>
        let ok := match prev with
          | [r3, r2, r1, r0] => isCanon4 r0 r1 r2 r3
          | _ => true
        if ok then acc.push (left, hiPop, startIdx, ties, colRem, defSum, pool, prev) else acc
      | s + 1, left, hiPop, startIdx, ties, colRem, defSum, pool, prev, acc =>
        let rem := 13 + s
        if defSum > left || left.toNat < floorRow * (rem + 1) then acc
        else Id.run do
          let mut out := acc
          let low := (left.toNat + rem) / (rem + 1)
          let high := min hiPop (left.toNat - floorRow * rem)
          if high < low then return out
          let canonBase := ties.toNat * 11
          let mut d := high
          while true do
            let begin := if d == hiPop then startIdx else 0
            let startW := begin >>> 6
            let bk := bks10.getD d #[]
            let w4 := Word4.and (pool.getD d ⟨0,0,0,0⟩) (canonTable.getD (canonBase + d) ⟨0,0,0,0⟩)
            for w in [startW:4] do
              let mut bits := w4.getWord w
              if w == startW then bits := bits &&& ((~~~(0 : UInt64)) <<< (begin &&& 63).toUInt64)
              while bits != 0 do
                let b := ctz64 bits
                bits := bits &&& (bits - 1)
                let kIdx := (w <<< 6) + b
                let m := bk.getD kIdx 0
                let nt := nextTies ties m
                let nz := (colRem ||| (colRem >>> 1) ||| (colRem >>> 2) ||| (colRem >>> 3)) &&& (0x1111111111111111 : UInt64)
                let dec := nz &&& nib10.getD m.toNat 0
                let ncr := colRem - dec
                let ndef := defSum - pop64 dec
                let nleft := left - d.toUInt32
                let nupper := min d (nleft.toNat - floorRow * (rem - 1))
                let npool := updatePool pool prev m floorRow nupper
                out := collect4 s nleft d kIdx nt ncr ndef npool (m :: prev) out
            if d == low then break
            d := d - 1
          return out
    let tasks := collect4 4 target.toUInt32 (min 10 maxPop) 0 ties0 cr0 def0 fullPool10 [] #[]
    Id.run do
      for idx in [:tasks.size] do
        if idx % numShards == shardIdx then
          let (left, hiPop, startIdx, ties, colRem, defSum, pool, prev) :=
            tasks.getD idx (0,0,0,0,0,0,#[],[])
          if !dfsPool10 outNeed floorRow 13 left hiPop startIdx ties colRem defSum pool prev then
            return false
      return true

end Z18Eq196.Fast10
