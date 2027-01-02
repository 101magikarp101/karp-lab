import RunsA2
/-! Completions of prefixes for width 11. Each part imports the previous one, so that they build one at a time. -/
set_option maxRecDepth 1000000
set_option Elab.async false
namespace Karp.K11
theorem r36 : runT 160 A111.front chk A111.t36 1588 = true := by decide +kernel
theorem r37 : runT 160 A111.front chk A111.t37 1592 = true := by decide +kernel
theorem r38 : runT 160 A111.front chk A111.t38 1593 = true := by decide +kernel
theorem r39 : runT 160 A111.front chk A111.t39 1599 = true := by decide +kernel
theorem r40 : runT 160 A111.front chk A111.t40 1600 = true := by decide +kernel
theorem r41 : runT 160 A111.front chk A111.t41 1604 = true := by decide +kernel
theorem r42 : runT 160 A111.front chk A111.t42 1611 = true := by decide +kernel
theorem r43 : runT 160 A111.front chk A111.t43 1612 = true := by decide +kernel
theorem r44 : runT 160 A111.front chk A111.t44 1616 = true := by decide +kernel
theorem r45 : runT 160 A111.front chk A111.t45 1617 = true := by decide +kernel
theorem r46 : runT 160 A111.front chk A111.t46 1618 = true := by decide +kernel
theorem r47 : runT 160 A111.front chk A111.t47 1619 = true := by decide +kernel
theorem q36 : Part 160 A111.front chk 0 1592 := Part.step up2 r36 (by decide +kernel)
theorem q37 : Part 160 A111.front chk 0 1593 := Part.step q36 r37 (by decide +kernel)
theorem q38 : Part 160 A111.front chk 0 1599 := Part.step q37 r38 (by decide +kernel)
theorem q39 : Part 160 A111.front chk 0 1600 := Part.step q38 r39 (by decide +kernel)
theorem q40 : Part 160 A111.front chk 0 1604 := Part.step q39 r40 (by decide +kernel)
theorem q41 : Part 160 A111.front chk 0 1611 := Part.step q40 r41 (by decide +kernel)
theorem q42 : Part 160 A111.front chk 0 1612 := Part.step q41 r42 (by decide +kernel)
theorem q43 : Part 160 A111.front chk 0 1616 := Part.step q42 r43 (by decide +kernel)
theorem q44 : Part 160 A111.front chk 0 1617 := Part.step q43 r44 (by decide +kernel)
theorem q45 : Part 160 A111.front chk 0 1618 := Part.step q44 r45 (by decide +kernel)
theorem q46 : Part 160 A111.front chk 0 1619 := Part.step q45 r46 (by decide +kernel)
theorem up3 : Part 160 A111.front chk 0 1621 := Part.step q46 r47 (by decide +kernel)
end Karp.K11
