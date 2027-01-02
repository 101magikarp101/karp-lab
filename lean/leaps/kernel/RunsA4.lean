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
end Karp.K11
