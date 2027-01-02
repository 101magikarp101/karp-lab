import RunsA3
/-! Completions of prefixes for width 11. Each part imports the previous one, so that they build one at a time. -/
set_option maxRecDepth 1000000
set_option Elab.async false
namespace Karp.K11
theorem r48 : runT 160 A111.front chk A111.t48 1621 = true := by decide +kernel
theorem r49 : runT 160 A111.front chk A111.t49 1622 = true := by decide +kernel
theorem r50 : runT 160 A111.front chk A111.t50 1627 = true := by decide +kernel
theorem r51 : runT 160 A111.front chk A111.t51 1628 = true := by decide +kernel
theorem r52 : runT 160 A111.front chk A111.t52 1633 = true := by decide +kernel
theorem r53 : runT 160 A111.front chk A111.t53 1636 = true := by decide +kernel
theorem r54 : runT 160 A111.front chk A111.t54 1645 = true := by decide +kernel
theorem r55 : runT 160 A111.front chk A111.t55 1646 = true := by decide +kernel
theorem r56 : runT 160 A111.front chk A111.t56 1647 = true := by decide +kernel
theorem r57 : runT 160 A111.front chk A111.t57 1670 = true := by decide +kernel
theorem r58 : runT 160 A111.front chk A111.t58 1682 = true := by decide +kernel
theorem r59 : runT 160 A111.front chk A111.t59 1684 = true := by decide +kernel
theorem q48 : Part 160 A111.front chk 0 1622 := Part.step up3 r48 (by decide +kernel)
theorem q49 : Part 160 A111.front chk 0 1627 := Part.step q48 r49 (by decide +kernel)
theorem q50 : Part 160 A111.front chk 0 1628 := Part.step q49 r50 (by decide +kernel)
theorem q51 : Part 160 A111.front chk 0 1633 := Part.step q50 r51 (by decide +kernel)
theorem q52 : Part 160 A111.front chk 0 1636 := Part.step q51 r52 (by decide +kernel)
theorem q53 : Part 160 A111.front chk 0 1645 := Part.step q52 r53 (by decide +kernel)
theorem q54 : Part 160 A111.front chk 0 1646 := Part.step q53 r54 (by decide +kernel)
theorem q55 : Part 160 A111.front chk 0 1647 := Part.step q54 r55 (by decide +kernel)
theorem q56 : Part 160 A111.front chk 0 1670 := Part.step q55 r56 (by decide +kernel)
theorem q57 : Part 160 A111.front chk 0 1682 := Part.step q56 r57 (by decide +kernel)
theorem q58 : Part 160 A111.front chk 0 1684 := Part.step q57 r58 (by decide +kernel)
theorem up4 : Part 160 A111.front chk 0 1702 := Part.step q58 r59 (by decide +kernel)
end Karp.K11
