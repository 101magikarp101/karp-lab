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
end Karp.K11
