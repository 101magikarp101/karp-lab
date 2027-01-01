import QuadSound
import Lean

/-!
Kernel search for 17 by (w+1) cores around a pivot column.

Rows through the pivot ("A rows") and the other rows ("C rows") are chosen in
stages, each stage being all w-bit masks of one size.  A stage is one large
number with a field of B bits per mask, so that all candidates are filtered by
four bignum operations.  Only accelerated Nat operations and bare recursors
are used.  `force` evaluates a number before it is substituted.
-/
namespace Pivot
open Z18Eq196 Z18Eq196.Rect

/-- Bit vector of a predicate over a list. -/
def mk {α : Type} (p : α → Bool) : List α → Nat
  | [] => 0
  | x::xs => Nat.add (cond (p x) 1 0) (Nat.mul 2 (mk p xs))

def packF (B : Nat) : List Nat → Nat
  | [] => 0
  | x::xs => Nat.add x (Nat.mul (Nat.pow 2 B) (packF B xs))

def sub (q m : Nat) : Bool := Nat.beq (Nat.land q m) q

/-- Masks with d ones, in increasing order. -/
def layer (w d : Nat) : List Nat := (List.range (2^w)).filter fun q => Nat.beq (bits w q) d

/-- Parameters of one width. Field 0 of every packed word is free and holds a salt. -/
structure Par where
  w : Nat
  B : Nat
  B1 : Nat      -- B-1
  G : Nat       -- 2^B
  M : Nat       -- 2^B-1
  Q : Nat       -- 2B-1
  L : Nat       -- number of leaf triples
  BK : Nat      -- width of a leaf code
deriving DecidableEq

/-- One stage: kind (true for A rows), P signatures, H guards, R ones, K order masks, Z leaf codes -/
structure Stage where
  k : Bool
  n : Nat
  P : Nat
  H : Nat
  R : Nat
  K : Nat
  Z : Nat
deriving DecidableEq

local macro "ite!" c:term:max a:term:max b:term:max : term =>
  `(Bool.rec (motive := fun _ => Bool) $b $a $c)

noncomputable def force (x : Nat) (f : Nat → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (f 0) (fun p _ => f (Nat.succ p)) x

noncomputable def isZero (x : Nat) (a b : Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) a (fun _ _ => b) x

noncomputable def avail (p : Par) (s : Stage) (T i : Nat) : Nat :=
  Nat.shiftLeft (Nat.shiftRight (Nat.land (Nat.sub s.H (Nat.land s.P (Nat.mul T s.R))) s.H)
    (Nat.mul p.B i)) (Nat.mul p.B i)

/-- visit set fields from the bottom; `out` is the answer once the fuel is used -/
noncomputable def loop (p : Par) (R : Nat) (out : Bool) (go : Nat → Bool) (done : Bool) (F : Nat) : Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun _ => out)
    (fun _ ih S =>
      force (Nat.mod (Nat.land (Nat.xor S (Nat.sub S p.G)) R) p.M) fun i =>
      isZero i done (ite! (go i)
        (force (Nat.xor S (Nat.add (Nat.pow 2 (Nat.add (Nat.mul p.B i) p.B1)) i)) ih) false)) F

/-- first index, rows left of each kind, slacks, multiplicity, once, twice, rows -/
abbrev St := Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → List Nat → Bool

noncomputable def fieldOf (B P i : Nat) : Nat := Nat.mod (Nat.shiftRight P (Nat.mul B i)) (Nat.pow 2 B)

noncomputable def nodeA (p : Par) (s : Stage) (next skip : St) : St :=
  fun i nA nC sA sT mu o t rs =>
    isZero nA (skip 0 nA nC sA sT 0 o t rs) (force t fun t => force o fun o =>
      force (Nat.add (avail p s t i) (Nat.mod (Nat.add t (Nat.add o i)) 2305843009213693951)) fun S =>
      loop p s.R false
        (fun i => force (Nat.mod (Nat.shiftRight s.P (Nat.mul p.B i)) p.G) fun g =>
          next i (Nat.sub nA 1) nC sA sT mu (Nat.lor o g)
            (Nat.land (Nat.lor t (Nat.land o g)) (Nat.mod (Nat.shiftRight s.K (Nat.mul p.B i)) p.G))
            (fieldOf p.BK s.Z i :: rs))
        (ite! (Nat.ble nA sA) (ite! (Nat.ble nA sT)
          (skip 0 nA nC (Nat.sub sA nA) (Nat.sub sT nA) 0 o t rs) true) true)
        (Nat.add s.n 2) S)

noncomputable def nodeC (p : Par) (s : Stage) (next skip : St) : St :=
  fun i nA nC sA sT mu o t rs =>
    isZero nC (skip 0 nA nC sA sT 0 o t rs) (force t fun t =>
      force (Nat.add (avail p s t i) (Nat.mod (Nat.add t i) 2305843009213693951)) fun S =>
      force (isZero' i (half p s o) mu) fun mu =>
      force (Nat.sub (Nat.succ (Nat.mod (Nat.shiftRight S p.Q) p.M))
        (Nat.shiftRight (Nat.add (Nat.sub nC sT) mu) mu)) fun F =>
      isZero F true (force o fun o => loop p s.R true
        (fun i => force (Nat.mod (Nat.shiftRight s.P (Nat.mul p.B i)) p.G) fun g =>
          next i nA (Nat.sub nC 1) sA sT mu (Nat.lor o g) (Nat.lor t (Nat.land o g))
            (fieldOf p.BK s.Z i :: rs))
        (ite! (Nat.ble nC sT) (skip 0 nA nC sA (Nat.sub sT nC) 0 o t rs) true) F S))
where
  isZero' (x a b : Nat) : Nat := Nat.rec (motive := fun _ => Nat) a (fun _ _ => b) x
  /-- 1 if some mask could still be used twice, else 0 -/
  half (p : Par) (s : Stage) (o : Nat) : Nat :=
    Bool.rec (motive := fun _ => Nat) 0 1 (Nat.ble p.G (avail p s o 0))

noncomputable def search (p : Par) (leaf : List Nat → Bool) (n : Nat) : List Stage → St :=
  Nat.rec (motive := fun _ => List Stage → St) (fun _ _ _ _ _ _ _ _ _ rs => leaf rs)
    (fun _ next sch => List.rec (motive := fun _ => St) (fun _ _ _ _ _ _ _ _ _ => true)
      (fun s rest ih => Bool.rec (motive := fun _ => St)
        (nodeC p s (next (s::rest)) ih) (nodeA p s (next (s::rest)) ih) s.k) sch) n

/-! ### leaf test -/

/-- Fold the suffix words (rows that must all be used once no skips are left). -/
noncomputable def chk (L : Nat) (l : List Nat) : Nat → Nat → Bool :=
  List.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => false)
    (fun x _ ih sk z =>
      ite! (ite! (Nat.beq (Nat.land z (Nat.shiftLeft x (Nat.mul 2 L))) 0)
          (force (Nat.lor z (Nat.add x (Nat.shiftLeft (Nat.land z (Nat.add x (Nat.shiftLeft x L))) L))) (ih sk)) true)
        (Nat.rec (motive := fun _ => Bool) true (fun s _ => ih s z) sk) false) l

/-- Is some other column at least as good as a pivot, with a larger key? -/
noncomputable def beaten (al be ga key : Nat) (w : Nat) (Y : Nat) : Bool :=
  Nat.rec (motive := fun _ => Bool) false
    (fun z ih => force (Nat.mod (Nat.shiftRight Y (Nat.mul 16 z)) 65536) fun v =>
      ite! (Nat.ble (Nat.succ key) v)
        (ite! (Nat.ble (Nat.add (Nat.mul be (Nat.div v 256)) ga) (Nat.mul al (Nat.mod v 256))) true ih) ih) w

noncomputable def prep (p : Par) (fin : List Nat → Nat → Bool) (l : List Nat) : List Nat → Nat → Bool :=
  List.rec (motive := fun _ => List Nat → Nat → Bool) fin
    (fun x _ ih a y => force (Nat.mod x (Nat.pow 2 p.L)) fun c =>
      force (Nat.add y (Nat.shiftRight x p.L)) fun y => ih (c::a) y) l

noncomputable def leaf (p : Par) (sk al be ga : Nat) (rs : List Nat) : Bool :=
  prep p (fun l Y => force (Nat.shiftRight Y (Nat.mul 16 p.w)) fun key =>
    ite! (beaten al be ga key p.w Y) true (chk p.L l sk 0)) rs [] 0

/-- hash gate: split after the first D rows -/
noncomputable def gate (N j : Nat) (rs : List Nat) (b : Bool) : Bool :=
  ite! (Nat.beq (Nat.mod (List.rec (motive := fun _ => Nat) 0 (fun x _ h => Nat.add (Nat.mul 3 h) (Nat.mod x 1000003)) rs) N) j) b true

noncomputable def run (p : Par) (sch : List Stage) (sk al be ga h T w0 D N j : Nat) : Bool :=
  Nat.rec (motive := fun _ => List Stage → St)
    (fun sch i nA nC sA sT mu o t rs => gate N j rs (search p (leaf p sk al be ga) (Nat.sub 17 D) sch i nA nC sA sT mu o t rs))
    (fun _ next sch => List.rec (motive := fun _ => St) (fun _ _ _ _ _ _ _ _ _ => true)
      (fun s rest ih => Bool.rec (motive := fun _ => St)
        (nodeC p s (next (s::rest)) ih) (nodeA p s (next (s::rest)) ih) s.k) sch) D
    sch 0 h (Nat.sub 17 h) (Nat.sub (Nat.mul h p.w) T)
    (Nat.sub (Nat.add (Nat.mul h (Nat.add p.w 1)) (Nat.mul (Nat.sub 17 h) p.w)) w0) 0 0
    (Nat.mul (Nat.sub (Nat.pow 2 (Nat.sub p.w 1)) 1) (Nat.pow 2 (Nat.sub p.B p.w))) []

/-! ### data -/

/-- 4-subsets, then 3-subsets, then w-1 order bits, then the guard. -/
def sigA (w : Nat) (q4 q3 : List Nat) (m : Nat) : Nat :=
  mk (fun q => sub q m) q4 + 2^q4.length * (mk (fun q => sub q m) q3 +
    2^q3.length * Quad.table (fun j => !m.testBit j && m.testBit (j+1)) (w-1))
def tieA (w : Nat) (q4 q3 : List Nat) (m : Nat) : Nat :=
  2^(q4.length+q3.length) - 1 + 2^(q4.length+q3.length) *
    Quad.table (fun j => m.testBit j == m.testBit (j+1)) (w-1)
/-- spread v over the 16-bit column fields of m -/
def spread (v m : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => spread v m j + cond (m.testBit j) (v * 2^(16*j)) 0
/-- leaf code of a row: covered column triples (pivot pairs last), then the column sums -/
def codeOf (w : Nat) (q3 q2 : List Nat) (k : Bool) (m : Nat) : Nat :=
  let L := q3.length + q2.length
  let r := bits w m + cond k 1 0
  mk (fun q => sub q m) q3 + 2^q3.length * cond k (mk (fun q => sub q m) q2) 0 +
    2^L * (spread (256 + (r-1)) m w + cond k ((256 + (r-1)) * 2^(16*w)) 0)

def stageOf (w : Nat) (q4 q3 q2 : List Nat) (k : Bool) (d : Nat) : Stage :=
  let B := q4.length + q3.length + w
  let BK := q3.length + q2.length + 16*(w+1)
  let ms := layer w d
  let u := packF B (ms.map fun _ => 1)
  ⟨k, ms.length, 2^B * packF B (ms.map fun m => cond k (sigA w q4 q3 m) (mk (fun q => sub q m) q4)),
   2^B * (2^(B-1) * u), 2^B * u, 2^B * packF B (ms.map (tieA w q4 q3)), 2^BK * packF BK (ms.map (codeOf w q3 q2 k))⟩

def parOf (w : Nat) (q4 q3 q2 : List Nat) : Par :=
  let B := q4.length + q3.length + w
  ⟨w, B, B-1, 2^B, 2^B-1, 2*B-1, q3.length + q2.length, q3.length + q2.length + 16*(w+1)⟩

/-- pivot rows first -/
def order1 (w : Nat) : List (Bool × Nat) :=
  (List.range (w+1)).reverse.map (fun d => (true,d)) ++ (List.range (w+1)).reverse.map (fun d => (false,d))
/-- alternate by full row size: pivot rows with r-1 other ones, then other rows with r -/
def order2 (w : Nat) : List (Bool × Nat) :=
  (true,w) :: ((List.range w).reverse.flatMap fun d => [(true,d),(false,d+1)]) ++ [(false,0)]

/-- The k-subsets in a scrambled order, so that the low 64 bits of a signature
(the part which the kernel hashes) separate most rows. -/
def scrambled (w j : Nat) : List Nat :=
  (layer w j).mergeSort fun a b =>
    (a*2654435761+12345)*(a+77) % 4294967291 ≤ (b*2654435761+12345)*(b+77) % 4294967291

open Lean
instance : ToExpr Stage where
  toTypeExpr := mkConst ``Stage
  toExpr s := mkAppN (mkConst ``Stage.mk) <| #[toExpr s.k] ++ #[s.n,s.P,s.H,s.R,s.K,s.Z].map mkRawNatLit
instance : ToExpr Par where
  toTypeExpr := mkConst ``Par
  toExpr s := mkAppN (mkConst ``Par.mk) <| #[s.w,s.B,s.B1,s.G,s.M,s.Q,s.L,s.BK].map mkRawNatLit
def natList (l : List Nat) : Expr :=
  l.foldr (fun n e => mkApp3 (mkConst ``List.cons [0]) (mkConst ``Nat) (mkRawNatLit n) e) (mkApp (mkConst ``List.nil [0]) (mkConst ``Nat))
end Pivot
