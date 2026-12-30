import Search

/-!
# Tables for normalizing ordered triples

The first two marks move to 0 and 1. A triple has type t if its third
mark can then move to t. The table considers all six orders of the marks.
-/

namespace Cyclic.Search

def shift (n a x : Nat) : Nat := (x + (n - a)) % n

def affine (n a u x : Nat) : Nat := u * shift n a x % n

def table {α : Type} (n : Nat) (f : Nat → α) : Array α :=
  Array.ofFn fun i : Fin n => f i.val

/-- A failed lookup returns zero. A proposed scale is always checked
by multiplication before being used in a normalization. -/
def scales (n : Nat) : Array Nat :=
  table n fun d => ((List.range n).find? fun u => d * u % n == 1).getD 0

def usable (n : Nat) (inv : Array Nat) (d : Nat) : Bool :=
  d * inv[d]! % n == 1

def ordered (n : Nat) (inv : Array Nat) (four : Bool) (x y z : Nat) : Bool :=
  let d := shift n x y
  let t := affine n x inv[d]! z
  usable n inv d && (t == 3 || (four && t == 4))

def anyOrder (f : Nat → Nat → Nat → Bool) (x y z : Nat) : Bool :=
  f x y z || f x z y || f y x z || f y z x || f z x y || f z y x

def bans (n : Nat) (four : Bool) : Bans :=
  let inv := scales n
  table n fun x => table n fun y => table n fun z =>
    anyOrder (ordered n inv four) x y z

def residual (n : Nat) : List Nat :=
  let inv := scales n
  (List.range n).filter fun d => !usable n inv d

end Cyclic.Search
