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

def stepBetter (k : Nat) (origKeys : List Nat) :
    List Nat → List Nat → List Nat → Bool
  | _, [], _ => false
  | orig, a::as, rev =>
    (choices orig).any fun (m, rest) =>
      if bits k m != bits k a then false else
      let js := (List.range k).mergeSort (fun i j => hist (m::rev) i ≥ hist (m::rev) j)
      let alt := ((m::rev).reverse.map fun t => key k (shuffleMask js t))
      let target := origKeys.take alt.length
      alt.lex target || (alt == target && stepBetter k origKeys rest as (m::rev))

end Z18Eq196.Rect
namespace Z18Eq196.Rect
def improves (k : Nat) (l : List Nat) := stepBetter k (l.map (key k)) l l []
end Z18Eq196.Rect
