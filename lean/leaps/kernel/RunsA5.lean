import RunsA4
/-! Completions of prefixes for width 11. Each part imports the previous one, so that they build one at a time. -/
set_option maxRecDepth 1000000
set_option Elab.async false
namespace Karp.K11
theorem r60 : runT 160 A111.front chk A111.t60 1702 = true := by decide +kernel
theorem r61 : runT 160 A111.front chk A111.t61 1723 = true := by decide +kernel
theorem r62 : runT 160 A111.front chk A111.t62 1724 = true := by decide +kernel
theorem r63 : runT 160 A111.front chk A111.t63 1759 = true := by decide +kernel
theorem r64 : runT 160 A111.front chk A111.t64 1766 = true := by decide +kernel
theorem r65 : runT 160 A111.front chk A111.t65 1767 = true := by decide +kernel
theorem r66 : runT 160 A111.front chk A111.t66 1772 = true := by decide +kernel
theorem r67 : runT 160 A111.front chk A111.t67 1789 = true := by decide +kernel
theorem r68 : runT 160 A111.front chk A111.t68 1849 = true := by decide +kernel
theorem r69 : runT 160 A111.front chk A111.t69 1851 = true := by decide +kernel
theorem r70 : runT 160 A111.front chk A111.t70 1852 = true := by decide +kernel
theorem r71 : runT 160 A111.front chk A111.t71 1853 = true := by decide +kernel
theorem q60 : Part 160 A111.front chk 0 1723 := Part.step up4 r60 (by decide +kernel)
theorem q61 : Part 160 A111.front chk 0 1724 := Part.step q60 r61 (by decide +kernel)
theorem q62 : Part 160 A111.front chk 0 1759 := Part.step q61 r62 (by decide +kernel)
theorem q63 : Part 160 A111.front chk 0 1766 := Part.step q62 r63 (by decide +kernel)
theorem q64 : Part 160 A111.front chk 0 1767 := Part.step q63 r64 (by decide +kernel)
theorem q65 : Part 160 A111.front chk 0 1772 := Part.step q64 r65 (by decide +kernel)
theorem q66 : Part 160 A111.front chk 0 1789 := Part.step q65 r66 (by decide +kernel)
theorem q67 : Part 160 A111.front chk 0 1849 := Part.step q66 r67 (by decide +kernel)
theorem q68 : Part 160 A111.front chk 0 1851 := Part.step q67 r68 (by decide +kernel)
theorem q69 : Part 160 A111.front chk 0 1852 := Part.step q68 r69 (by decide +kernel)
theorem q70 : Part 160 A111.front chk 0 1853 := Part.step q69 r70 (by decide +kernel)
theorem up5 : Part 160 A111.front chk 0 1855 := Part.step q70 r71 (by decide +kernel)
end Karp.K11
