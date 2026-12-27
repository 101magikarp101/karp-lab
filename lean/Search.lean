import Std

/-!
# A finite decision procedure for modular Sidon sets

Each item in a search pool stores the circular distances it would add to
the chosen prefix. The masks have room for 128 different distances.
-/

namespace Cyclic.Search

structure Mask where
  lo : UInt64
  hi : UInt64
deriving DecidableEq

@[inline] def empty : Mask := ⟨0, 0⟩

@[inline] def flag (i : Nat) : Mask :=
  if i < 64 then ⟨1 <<< i.toUInt64, 0⟩ else ⟨0, 1 <<< (i - 64).toUInt64⟩

@[inline] def join (a b : Mask) : Mask := ⟨a.lo ||| b.lo, a.hi ||| b.hi⟩

@[inline] def hits (a b : Mask) : Bool :=
  ((a.lo &&& b.lo) ||| (a.hi &&& b.hi)) != 0

@[inline] def distance (n x y : Nat) : Nat :=
  let d := if x < y then y - x else x - y
  min d (n - d)

@[inline] def edge (n x y : Nat) : Mask := flag (distance n x y)

structure Item where
  mark : Nat
  edges : Mask
deriving DecidableEq

def seen (n x : Nat) : List Nat → Mask
  | [] => empty
  | a :: as => join (edge n x a) (seen n x as)

def encode (n : Nat) (prev : List Nat) (x : Nat) : Item := ⟨x, seen n x prev⟩

def taken (n : Nat) : List Nat → Mask
  | [] => empty
  | x :: xs => join (seen n x xs) (taken n xs)

/-- An empty table skips triple restrictions. Otherwise cell (x,y,z)
records whether the three marks are forbidden together. -/
abbrev Bans := Array (Array (Array Bool))

@[inline] def forbidden (ban : Bans) (prev : List Nat) (x y : Nat) : Bool :=
  !ban.isEmpty && prev.any fun z => ((ban[x]!)[y]!)[z]!

@[inline] def legal (n : Nat) (ban : Bans) (prev : List Nat) (used : Mask) (x y : Item) : Bool :=
  !hits x.edges y.edges && !hits (edge n x.mark y.mark) (join used y.edges) &&
  !forbidden ban prev x.mark y.mark

@[inline] def update (n : Nat) (x y : Item) : Item :=
  ⟨y.mark, join (edge n y.mark x.mark) y.edges⟩

def trim (n : Nat) (ban : Bans) (prev : List Nat) (used : Mask) (x : Item) :
    List Item → List Item
  | [] => []
  | y :: ys =>
    let tail := trim n ban prev used x ys
    if legal n ban prev used x y then update n x y :: tail else tail

/-- Iterate through possible next marks, retaining the suffix after each.
Stop when the suffix has fewer than k items. -/
@[specialize] def choose (k : Nat) (f : Item → List Item → Bool) :
    Nat → List Item → Bool
  | _, [] => false
  | left, x :: xs => (left > k) && (f x xs || choose k f (left - 1) xs)

def search (n : Nat) (ban : Bans) : Nat → List Nat → Mask → List Item → Bool
  | 0, _, _, _ => true
  | k + 1, prev, used, pool =>
    choose k (fun x rest =>
      let next := join x.edges used
      k == 0 || search n ban k (x.mark :: prev) next (trim n ban prev next x rest))
      pool.length pool

def force (n : Nat) (ban : Bans) (k : Nat) :
    List Nat → List Nat → List Item → Bool
  | [], prev, pool => search n ban k prev (taken n prev) pool
  | x :: xs, prev, pool =>
    let item := encode n prev x
    let used := join item.edges (taken n prev)
    decide (item ∈ pool) &&
      force n ban k xs (x :: prev) (trim n ban prev used item (pool.erase item))

def run (n k : Nat) (ban : Bans) (required domain : List Nat) : Bool :=
  force n ban (k - required.length) required [] (domain.map (encode n []))

end Cyclic.Search
