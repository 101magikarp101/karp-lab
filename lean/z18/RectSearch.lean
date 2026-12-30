import Std

/-!
Fast native-compiled canonical rectangular core search in Lean 4.
Matches Z18Eq196.Rect.Form:
  - rows are k-bit UInt32 masks (< 2^k)
  - sorted by decreasing popcount, then ascending mask value
  - adjacent tied columns (bit j and bit j+1) must break ties with bit j = 1, bit j+1 = 0
  - no 3 rows share 4 columns (tracked via pairs of ≥4-bit intersections)
-/
namespace Z18Eq196.RectSearch

@[inline] def clear32 (x : UInt32) : UInt32 := x &&& (x - 1)
@[inline] def thin32 (x : UInt32) : Bool := clear32 (clear32 (clear32 x)) == 0

@[inline] def pop32 (x : UInt32) : UInt32 :=
  let x := x - ((x >>> 1) &&& (0x55555555 : UInt32))
  let x := (x &&& (0x33333333 : UInt32)) + ((x >>> 2) &&& (0x33333333 : UInt32))
  let x := (x + (x >>> 4)) &&& (0x0f0f0f0f : UInt32)
  let x := x + (x >>> 8)
  (x + (x >>> 16)) &&& (0x3f : UInt32)

/-- Masks of width k grouped by popcount d = 0..k, each bucket in ascending value order. -/
def buckets (k : Nat) : Array (Array UInt32) :=
  let all := ((List.range (1 <<< k)).map Nat.toUInt32).toArray
  (List.range (k + 1)).toArray.map fun d =>
    all.filter fun m => (pop32 m).toNat == d

/-- A mask m violates adjacent column tie-breaking iff some tied j has bit j = 0 and bit j+1 = 1. -/
@[inline] def aligned32 (ties m : UInt32) : Bool :=
  (ties &&& (m >>> 1) &&& (~~~m)) == 0

/-- Columns j and j+1 remain tied iff bit j == bit j+1 in m. -/
@[inline] def nextTies (ties m : UInt32) : UInt32 :=
  ties &&& (~~~(m ^^^ (m >>> 1)))

@[inline] def safeStep (pairs : Array UInt32) (m : UInt32) : Bool :=
  pairs.all fun p => thin32 (m &&& p)

def addPairs (prev : List UInt32) (m : UInt32) (pairs : Array UInt32) : Array UInt32 :=
  prev.foldl (fun acc r =>
    let p := r &&& m
    if thin32 p then acc else acc.push p) pairs

def allDown : Nat → (Nat → Bool) → Bool
  | 0, f => f 0
  | d + 1, f => f (d + 1) && allDown d f

/-- Returns true iff NO canonical completion of `rem` rows with total weight ≥ `need` exists. -/
def dfs (bks : Array (Array UInt32)) (maxPop : Nat) :
    Nat → Nat → Nat → UInt32 → UInt32 → List UInt32 → Array UInt32 → Bool
  | 0, need, _, _, _, _, _ => decide (0 < need)
  | rem + 1, need, hiPop, loMask, ties, prev, pairs =>
    allDown (min hiPop maxPop) fun d =>
      if d * (rem + 1) < need then true
      else
        (bks.getD d #[]).all fun m =>
          if d == hiPop && m < loMask then true
          else if !aligned32 ties m then true
          else if !safeStep pairs m then true
          else
            let nt := nextTies ties m
            let np := addPairs prev m pairs
            dfs bks maxPop rem (need - d) d m nt (m :: prev) np

def initTies (k : Nat) : UInt32 :=
  if k ≤ 1 then 0 else ((1 <<< (k - 1)) - 1).toUInt32

/-- True iff no canonical k-column core of `rows` rows has weight ≥ `target`
(with max row popcount ≤ `maxPop`). -/
def noCore (k rows target maxPop : Nat) : Bool :=
  let bks := buckets k
  dfs bks maxPop rows target (min k maxPop) 0 (initTies k) [] #[]

/-- Parallel top-level split for larger searches: splits the first row across Tasks. -/
def noCorePar (k rows target maxPop : Nat) : Bool :=
  match rows with
  | 0 => decide (0 < target)
  | rem + 1 =>
    let bks := buckets k
    let ties := initTies k
    let topPop := min k maxPop
    let firstChoices : List (Nat × UInt32) :=
      ((List.range (topPop + 1)).reverse.filter fun d => d * (rem + 1) ≥ target).flatMap fun d =>
        ((bks.getD d #[]).toList.filter fun m => aligned32 ties m).map fun m => (d, m)
    let tasks := firstChoices.map fun (d, m) =>
      Task.spawn fun _ =>
        dfs bks maxPop rem (target - d) d m (nextTies ties m) [m] #[]
    tasks.all fun t => t.get

end Z18Eq196.RectSearch
