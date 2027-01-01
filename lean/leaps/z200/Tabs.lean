import Engine
/-! Literal tables. They are verified against their definitions in `TabsOk`. -/
namespace Pivot
open Lean
def s4_9 : List Nat := by_elab return natList (scrambled 9 4)
def s3_9 : List Nat := by_elab return natList (scrambled 9 3)
def s2_9 : List Nat := by_elab return natList (scrambled 9 2)
def s4_10 : List Nat := by_elab return natList (scrambled 10 4)
def s3_10 : List Nat := by_elab return natList (scrambled 10 3)
def s2_10 : List Nat := by_elab return natList (scrambled 10 2)
def p9 : Par := by_elab return toExpr (parOf 9 s4_9 s3_9 s2_9)
def p10 : Par := by_elab return toExpr (parOf 10 s4_10 s3_10 s2_10)
def seq9 : List Stage := by_elab return toExpr ((order1 9).map fun x => stageOf 9 s4_9 s3_9 s2_9 x.1 x.2)
def alt9 : List Stage := by_elab return toExpr ((order2 9).map fun x => stageOf 9 s4_9 s3_9 s2_9 x.1 x.2)
def alt10 : List Stage := by_elab return toExpr ((order2 10).map fun x => stageOf 10 s4_10 s3_10 s2_10 x.1 x.2)
end Pivot
