import Rect

/-! Prune a row prefix by exhibiting a better row and column permutation.
The algorithm only explores alternatives with an equal key up to the
current position. Each extension sorts columns by their binary history. -/
namespace Z18Eq196.Rect

def choices {α : Type} : List α → List (α × List α)
  | [] => []
  | x::xs => (x,xs) :: (choices xs).map (fun p => (p.1,x::p.2))

def shuffleMask (js : List Nat) (m : Nat) : Nat :=
  js.foldr (fun j z => (if m.testBit j then 1 else 0) + 2*z) 0

def hist (rev : List Nat) (j : Nat) : Nat :=
  rev.foldr (fun m z => (if m.testBit j then 1 else 0) + 2*z) 0

/-- Each group contains columns still indistinguishable on the rows
already chosen. The cheaper prediction only chooses which permutations
to try. A rejection always requires an explicit lexicographic witness. -/
@[inline] def pop (v : Nat) : Nat :=
  let x := v.toUInt32
  let x := x - ((x >>> 1) &&& (0x55555555 : UInt32))
  let x := (x &&& (0x33333333 : UInt32)) + ((x >>> 2) &&& (0x33333333 : UInt32))
  let x := (x + (x >>> 4)) &&& (0x0f0f0f0f : UInt32)
  ((x + (x >>> 8)) &&& (0x1f : UInt32)).toNat

def predict (m : Nat) : List Nat → Nat
  | [] => 0
  | g::gs => ((1 <<< pop (g &&& m)) - 1) ||| (predict m gs <<< pop g)

def refineGroups (m : Nat) : List Nat → List Nat
  | [] => []
  | g::gs =>
    let p := g &&& m
    let t := refineGroups m gs
    if p == 0 || p == g then g::t else p::(g-p)::t

def stepBetter (k : Nat) (origKeys : List Nat) :
    List Nat → List Nat → List Nat → List Nat → Bool
  | _, [], _, _ => false
  | orig, a::as, rev, groups =>
    (choices orig).any fun (m, rest) =>
      if pop m != pop a then false else
      let b := predict m groups
      if b > a then false else if b == a then
        stepBetter k origKeys rest as (m::rev) (refineGroups m groups)
      else
        let js := (List.range k).mergeSort (fun i j => hist (m::rev) i ≥ hist (m::rev) j)
        let alt := ((m::rev).reverse.map fun t => key k (shuffleMask js t))
        alt.lex (origKeys.take alt.length)

def improves (k : Nat) (l : List Nat) := stepBetter k (l.map (key k)) l l [] [(1 <<< k)-1]
end Z18Eq196.Rect
