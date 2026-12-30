import Std

/-!
Check outside-column exclusions without using the C++ or Metal packers.
Bit 17 is the anchor. Each other bit indexes a supplied row mask.
We use only necessary constraints involving at least two fixed columns.
Optimized with unboxed UInt32 bitmasks, SWAR popcount, flat Arrays,
and popcount-ordered non-vacuous constraint lists.
-/
namespace Pack
abbrev Core := List Nat

def column (rows : Core) (j : Nat) : Nat :=
  rows.foldr (fun r c => 2 * c + ((r >>> j) &&& 1)) 1

def pairs : List Nat → List Nat
  | [] => []
  | x::xs => xs.map (fun y => x &&& y) ++ pairs xs

def triples : List Nat → List Nat
  | [] => []
  | x::xs => (pairs xs).map (fun y => x &&& y) ++ triples xs

def bits : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, x => (x &&& 1) + bits n (x >>> 1)
def size (x : Nat) := bits 18 x

@[inline] def clear (x : Nat) := x &&& (x - 1)
@[inline] def thin (x : Nat) := clear (clear (clear x)) == 0

@[inline] def clear32 (x : UInt32) : UInt32 := x &&& (x - 1)
@[inline] def thin32 (x : UInt32) : Bool := clear32 (clear32 (clear32 x)) == 0

@[inline] def pop32 (x : UInt32) : UInt32 :=
  let x := x - ((x >>> 1) &&& (0x55555555 : UInt32))
  let x := (x &&& (0x33333333 : UInt32)) + ((x >>> 2) &&& (0x33333333 : UInt32))
  let x := (x + (x >>> 4)) &&& (0x0f0f0f0f : UInt32)
  let x := x + (x >>> 8)
  (x + (x >>> 16)) &&& (0x3f : UInt32)

structure Rules where
  three : List Nat
  two : List Nat

def rules (rows : Core) (k : Nat) : Rules :=
  let cs := (List.range k).map (column rows)
  ⟨triples cs, pairs cs⟩

/-- Drop vacuous masks (popcount ≤ 3) and place high-popcount masks first
for early exit, keeping a subset of the original list for trivial soundness. -/
def fastList (xs : List Nat) : Array UInt32 :=
  let us := xs.map Nat.toUInt32
  let hi := us.filter fun t => pop32 t ≥ 6
  let md := us.filter fun t => pop32 t == 5
  let lo := us.filter fun t => pop32 t == 4
  (hi ++ md ++ lo).toArray

@[inline] def valid32 (three : Array UInt32) (m : UInt32) : Bool :=
  three.all fun t => thin32 (m &&& t)

@[inline] def compatible32 (two : Array UInt32) (m n : UInt32) : Bool :=
  let both := m &&& n
  two.all fun t => thin32 (both &&& t)

@[inline] def before32 (m n : UInt32) : Bool :=
  let sm := pop32 m
  let sn := pop32 n
  sm > sn || (sm == sn && m ≥ n)

def before (m n : Nat) : Bool :=
  size m > size n || (size m == size n && m ≥ n)

-- Precomputed shared UInt32 arrays (built once per process).
def allMasks32 : Array UInt32 :=
  ((List.range 262144).map Nat.toUInt32).toArray

def largeMasks32 : Array UInt32 :=
  allMasks32.filter fun u => pop32 u ≥ 10

def reject32 (three two : Array UInt32) :
    Array UInt32 → Nat → Nat → Array UInt32 → List UInt32 → Bool
  | _, 0, need, _, _ => decide (0 < need)
  | all, n+1, need, high, prior =>
    if need ≤ 10*(n+1) then
      let candidates := if 9*(n+1) < need then all else
        allMasks32.filter fun m => (pop32 m).toNat * (n+1) ≥ need && valid32 three m
      candidates.all fun m =>
        !(prior.all fun p => before32 p m && compatible32 two p m) ||
        let nextAll := all.filter fun t => before32 m t && compatible32 two m t
        let nextHigh := high.filter fun t => before32 m t && compatible32 two m t
        reject32 three two nextAll n (need - (pop32 m).toNat) nextHigh (m::prior)
    else
      high.all fun m =>
        (pop32 m).toNat * (n+1) < need ||
        let nextHigh := high.filter fun t => before32 m t && compatible32 two m t
        reject32 three two all n (need - (pop32 m).toNat) nextHigh (m::prior)

def check (r : Rules) (n need : Nat) : Bool :=
  let three := fastList r.three
  let two := fastList r.two
  let all := largeMasks32.filter (valid32 three)
  reject32 three two all n need (all.filter fun m => pop32 m > 10) []

def parse (s : String) : List Core :=
  (s.trim.splitOn "\n").map fun row =>
    (row.splitOn " ").map fun x => x.toNat?.getD 999999

def batch : List Core :=
  parse (include_str "../../experiments/z18/load110-d6-4222-core.txt") ++
  parse (include_str "../../experiments/z18/load110-m7p5-d6-survivors.txt")

def run (rows : Core) : Bool :=
  rows.length == 17 && rows.all (· < 2048) && check (rules rows 11) 7 76

/-- Evaluate independent sublists concurrently. In Lean's logic
Task.get of Task.spawn reduces definitionally to the original call. -/
def parallelAll (f : Core → Bool) : Nat → List Core → Bool
  | 0, rows => rows.all f
  | n+1, rows =>
    let k := rows.length / 2
    let left := Task.spawn fun _ => parallelAll f n (rows.take k)
    let right := parallelAll f n (rows.drop k)
    right && left.get

def runTen (rows : Core) : Bool :=
  rows.length == 17 && rows.all (· < 1024) && check (rules rows 10) 8 84

end Pack
