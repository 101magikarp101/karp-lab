import Facts
import Tab10
/-! The tables for width 10 are right. -/
namespace Karp.K10
open Z18 Z18Eq196 Z18Eq196.Rect
noncomputable def fd : Nat → Nat := look 20 fp fT
noncomputable def S (x : Nat) : Nat := sigA N4 x o4
theorem sgEq : sg4 10 l4 = S := by
  have a : N4 = (List.range 10).map (avoid 1 l4) := by decide +kernel
  have b : o4 = pack 1 (l4.map fun _ => 1) := by decide +kernel
  funext x; unfold sg4 S; rw [← a, ← b]
theorem four : (l4.all fun T => Nat.ble 4 (bits 10 T)) = true := by decide +kernel
theorem len : l4.length = 210 := by decide +kernel
theorem tab : tabOk (219+1) 10 ((heavyList 10).map (hsig S 210 10)) (heavyList 10) hP hR hH hX 219 = true := by decide +kernel
theorem ord : desc 10 (heavyList 10) = true := by decide +kernel
theorem chain : chainOk S 210 10 [p6,p5,p4,p3,p2,p1,p0] 0 = true := by decide +kernel
end Karp.K10
