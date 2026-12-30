import Projected
import Extend
namespace Z18Eq196.RectSearch

def colFails (prev : List UInt32) (rem : Nat) :=
  (List.range 11).any fun j =>
    (prev.filter (fun m => m.toNat.testBit j)).length + rem < 8

/-- Check a single possible first row size. At a leaf the outside
weight is determined by the actual final load, even when above 110. -/
def cut11 (first : Nat) (prev : List UInt32) (rem : Nat) : Bool :=
  if rem == 16 then
    match prev with
    | [m] => pop32 m != first.toUInt32
    | _ => false
  else if rem > 9 then false
  else if colFails prev rem then true
  else if rem == 0 then
    let ms := prev.reverse.map UInt32.toNat
    let total := (prev.map fun x => (pop32 x).toNat).sum
    if first ≤ 8 then Fast10.leaf11 ms (186 - total)
    else Pack.check (Pack.rules ms 11) 7 (186 - total)
  else false

def test11 (d : Nat) := checkExtension (cut11 d) 11 17 110

end Z18Eq196.RectSearch
