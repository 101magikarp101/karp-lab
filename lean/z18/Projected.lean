import Certified10
namespace Z18Eq196.Fast10

/-- Project an 11-column core to its first 10 columns (used only for the rare
anchored high-support branch and the rare full-packing fallback). -/
def project (ms : List Nat) := (ms.map fun x => (x % 1024).toUInt32).toArray

def anchoredSupports (rows : Array UInt32) (k : Nat) :=
  let all56 : UInt64 := ((1 : UInt64) <<< 56) - 1
  collectRows10 rows (k - 1).toUInt32 ((1 : UInt32) <<< 17)
    17 0 0 (~~~(0 : UInt64)) 0 0 all56 0 0 #[]

def supports (rows : Array UInt32) (k : Nat) :=
  collectRows10 rows k.toUInt32 0 17 0 0 0 0 0 0 0 0 (anchoredSupports rows k)

def screened (ms : List Nat) (k : Nat) :=
  let three := Pack.fastList (Pack.rules ms 11).three
  (supports (project ms) k).filter (Pack.valid32 three)

def violatedTriples11Pair (a : UInt32) : List UInt32 → Array UInt32 → Array UInt32
  | [], acc => acc
  | b :: qs, acc =>
    let ab := a &&& b
    if thin32 ab then violatedTriples11Pair a qs acc
    else
      let acc3 := qs.foldl (fun ac c =>
        let abc := ab &&& c
        if thin32 abc then ac else ac.push abc) acc
      violatedTriples11Pair a qs acc3

/-- Unanchored violated column-triples (17-bit masks with popcount ≥ 4). -/
def violatedTriples11 (ms : List Nat) : Array UInt32 :=
  let all17 : UInt32 := ((1 : UInt32) <<< 17) - 1
  let cs := (List.range 11).map fun j => (Pack.column ms j).toUInt32 &&& all17
  let rec goTri : List UInt32 → Array UInt32 → Array UInt32
    | [], acc => acc
    | a :: rs, acc => goTri rs (violatedTriples11Pair a rs acc)
  goTri cs #[]

/-- Non-vacuous column-pair masks (18-bit, including anchor bit 17) for 11 columns. -/
def fastTwo11 (ms : List Nat) : Array UInt32 :=
  let cs := (List.range 11).map fun j => (Pack.column ms j).toUInt32
  let rec go : List UInt32 → Array UInt32 → Array UInt32
    | [], acc => acc
    | a :: rs, acc =>
      let acc' := rs.foldl (fun ac b =>
        let ab := a &&& b
        if thin32 ab then ac else ac.push ab) acc
      go rs acc'
  go cs #[]

/-- Emit all subsets S with locked ⊆ S ⊆ cur and pop32 S ≥ minSz. -/
def emitSubsets (cur locked : UInt32) (minSz : UInt32) (acc : Array UInt32) : Array UInt32 :=
  let free := cur &&& (~~~locked)
  let baseSz := pop32 locked
  let rec go (f s sz : UInt32) (a : Array UInt32) : Array UInt32 :=
    if h : f == 0 then
      if sz ≥ minSz then a.push s else a
    else if sz + pop32 f < minSz then a
    else
      let f' := f &&& (f - 1)
      let lsb := f ^^^ f'
      let a1 := go f' (s ||| lsb) (sz + 1) a
      go f' s sz a1
  termination_by f.toNat
  decreasing_by
    all_goals
      have hne : f ≠ 0 := by simpa using h
      have hpos : 0 < f.toNat := by
        cases h0 : f.toNat with
        | zero => exact False.elim (hne (UInt32.toNat_inj.mp h0))
        | succ _ => omega
      have hsub : (f - 1).toNat = f.toNat - 1 :=
        UInt32.toNat_sub_of_le f 1 (by rw [UInt32.le_iff_toNat_le]; simp; omega)
      rw [UInt32.toNat_and, hsub]
      exact Nat.lt_of_le_of_lt Nat.and_le_right (by omega)
  go free locked baseSz acc

def okFromTris (tris : Array UInt32) (cur : UInt32) (idx : Nat) : Bool :=
  if h : idx < tris.size then
    if thin32 (cur &&& tris[idx]) then okFromTris tris cur (idx + 1) else false
  else true
termination_by tris.size - idx

def findBadTri (tris : Array UInt32) (cur : UInt32) (idx : Nat) : Option (Nat × UInt32) :=
  if h : idx < tris.size then
    let m := cur &&& tris[idx]
    if !thin32 m then some (idx, m)
    else findBadTri tris cur (idx + 1)
  else none
termination_by tris.size - idx

/-- Hitting-set support generator: finds all unanchored 17-bit supports of weight ≥ minSz
hitting every triple in `tris` in at most 3 rows, by dropping at most `budget` rows. -/
def collectHit (tris : Array UInt32) (minSz : UInt32) :
    Nat → Nat → UInt32 → UInt32 → Array UInt32 → Array UInt32
  | 0, startIdx, cur, locked, acc =>
    if okFromTris tris cur startIdx then emitSubsets cur locked minSz acc else acc
  | budget + 1, startIdx, cur, locked, acc =>
    match findBadTri tris cur startIdx with
    | none => emitSubsets cur locked minSz acc
    | some (idx, m) =>
      let free := m &&& (~~~locked)
      let needDrop := (pop32 m).toNat - 3
      let pFree := (pop32 free).toNat
      if pFree < needDrop || needDrop > budget + 1 then acc
      else
        let rec branch (remFree lock : UInt32) (tries : Nat) (a : Array UInt32) : Array UInt32 :=
          match tries with
          | 0 => a
          | k + 1 =>
            if remFree == 0 then a
            else
              let rf' := remFree &&& (remFree - 1)
              let lsb := remFree ^^^ rf'
              let a1 := collectHit tris minSz budget idx (cur &&& (~~~lsb)) lock a
              branch rf' (lock ||| lsb) k a1
        branch free locked (pFree - needDrop + 1) acc

/-- Split active pair constraints for `m` into exact 4-bit masks (1-op check) and ≥5-bit masks. -/
def filterActiveSplit (m : UInt32) (two : Array UInt32) : Array UInt32 × Array UInt32 :=
  two.foldl (fun (p : Array UInt32 × Array UInt32) t =>
    let mt := m &&& t
    if !thin32 mt then
      let b4 := clear32 (clear32 (clear32 (clear32 mt)))
      if b4 == 0 then (p.1.push mt, p.2) else (p.1, p.2.push mt)
    else p) (Array.mkEmpty 16, Array.mkEmpty 8)

@[inline] def okSplit (a4 a5 : Array UInt32) (n : UInt32) : Bool :=
  let rec go4 (k : Nat) : Bool :=
    if h : k < a4.size then
      let q := a4[k]
      if (n &&& q) == q then false else go4 (k + 1)
    else true
  termination_by a4.size - k
  let rec go5 (k : Nat) : Bool :=
    if h : k < a5.size then
      if thin32 (n &&& a5[k]) then go5 (k + 1) else false
    else true
  termination_by a5.size - k
  go4 0 && go5 0

@[specialize] def allIdxHigh (a : Array UInt32) (f : Nat → UInt32 → Bool) : Bool :=
  let rec go (i : Nat) : Bool :=
    if h : i < a.size then
      if !f i a[i] then false else go (i + 1)
    else true
  termination_by a.size - i
  go 0

def filterNextFast (a4 a5 : Array UInt32) (high : Array UInt32) (startJ : Nat) : Array UInt32 × Nat :=
  let rec go (j : Nat) (arr : Array UInt32) (mx : Nat) : Array UInt32 × Nat :=
    if h : j < high.size then
      let nj := high[j]
      if okSplit a4 a5 nj then
        let ej := (pop32 nj).toNat - 10
        go (j + 1) (arr.push nj) (max mx ej)
      else go (j + 1) arr mx
    else (arr, mx)
  termination_by high.size - j
  go startJ (Array.mkEmpty 16) 0

def noExcessFast (two : Array UInt32) : Nat → Nat → Array UInt32 → Bool
  | _, 0, _ => false
  | 0, _, _ => true
  | rem + 1, needExc, high =>
    if high.isEmpty then true
    else
      allIdxHigh high fun i m =>
        let ex := (pop32 m).toNat - 10
        if ex ≥ needExc then false
        else
          let remNeed := needExc - ex
          let (a4, a5) := filterActiveSplit m two
          let startJ := if a4.isEmpty && a5.isEmpty then i else i + 1
          let (next, maxEx) := filterNextFast a4 a5 high startJ
          if rem * maxEx < remNeed then true
          else noExcessFast two rem remNeed next

def high11 (ms : List Nat) : Array UInt32 :=
  let all17 : UInt32 := ((1 : UInt32) <<< 17) - 1
  let tris := violatedTriples11 ms
  let hU := collectHit tris 11 6 0 all17 0 #[]
  let hA := anchoredSupports (project ms) 11
  if hA.isEmpty then hU
  else
    let three := Pack.fastList (Pack.rules ms 11).three
    hA.foldl (fun acc m => if Pack.valid32 three m then acc.push m else acc) hU

def leaf11 (ms : List Nat) (need : Nat) : Bool :=
  let high := high11 ms
  let needExc := need - 70
  if needExc > 0 && high.isEmpty then true
  else
    let maxEx := high.foldl (fun acc m => max acc ((pop32 m).toNat - 10)) 0
    if maxEx * 7 < needExc then true
    else
      let two := fastTwo11 ms
      if noExcessFast two 7 needExc high then true
      else
        let r := Pack.rules ms 11
        Pack.reject32 (Pack.fastList r.three) (Pack.fastList r.two) (screened ms 10) 7 need high []

end Z18Eq196.Fast10
