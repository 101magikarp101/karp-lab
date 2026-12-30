import Std

/-!
Check outside-column exclusions without using the C++ or Metal packers.
Bit 17 is the anchor. Each other bit indexes a supplied row mask.
We use only necessary constraints involving at least two fixed columns.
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

structure Rules where
  three : List Nat
  two : List Nat

def rules (rows : Core) (k : Nat) : Rules :=
  let cs := (List.range k).map (column rows)
  ⟨triples cs, pairs cs⟩

def valid (r : Rules) (m : Nat) : Bool :=
  r.three.all fun t => thin (m &&& t)

def compatible (r : Rules) (m n : Nat) : Bool :=
  let both := m &&& n
  r.two.all fun t => thin (both &&& t)

def before (m n : Nat) : Bool :=
  size m > size n || (size m == size n && m ≥ n)

-- Shared between every core in the batch.
def largeMasks := (List.range 262144).filter fun m => size m ≥ 10

def pool (r : Rules) := largeMasks.filter (valid r)

/-- The first mask must be at least the average size. While that exceeds
ten, enumerate only high supports. At equality also allow ten-bit masks, deferring all low-support compatibility tests until then. -/
def reject (r : Rules) (all : List Nat) : Nat → Nat → List Nat → List Nat → Bool
  | 0, need, _, _ => decide (0 < need)
  | n+1, need, high, prior =>
    if need ≤ 10*(n+1) then
      let candidates := if 9*(n+1) < need then all else
        (List.range 262144).filter fun m => size m * (n+1) ≥ need && valid r m
      candidates.all fun m =>
        !(prior.all fun p => before p m && compatible r p m) ||
        reject r all n (need - size m)
          (high.filter fun t => before m t && compatible r m t) (m::prior)
    else
      high.all fun m =>
        size m * (n+1) < need ||
        reject r all n (need - size m)
          (high.filter fun t => before m t && compatible r m t) (m::prior)

def check (r : Rules) (n need : Nat) : Bool :=
  let all := pool r
  reject r all n need (all.filter fun m => size m > 10) []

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
