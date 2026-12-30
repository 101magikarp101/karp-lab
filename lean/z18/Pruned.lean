import Eleven
import Canon
namespace Z18Eq196.RectSearch

/-- Test symmetry only where its cost can be amortized. -/
def symmetry (prev : List UInt32) (rem : Nat) : Bool :=
  (rem ≤ 13 && rem ≥ 9) && Rect.improves 11 (prev.reverse.map UInt32.toNat)

def pruned (d : Nat) : Cut := fun prev rem =>
  cut11 d prev rem || symmetry prev rem

def canonicalTest (d : Nat) := checkExtension (pruned d) 11 17 110

end Z18Eq196.RectSearch
