import RunsA7
/-! Completions of prefixes for width 11. Each part imports the previous one, so that they build one at a time. -/
set_option maxRecDepth 1000000
set_option Elab.async false
namespace Karp.K11
theorem s64_0 : allC go A111.g64_0 = true := by decide +kernel
theorem s64_1 : allC go A111.g64_1 = true := by decide +kernel
theorem r64 : runT 160 A111.front (six (skipG go A111.g64)) A111.t64 1682 = true := by decide +kernel
theorem r65 : runT 160 A111.front (six go) A111.t65 1683 = true := by decide +kernel
theorem r66 : runT 160 A111.front (six go) A111.t66 1701 = true := by decide +kernel
theorem s67_0 : allC go A111.g67_0 = true := by decide +kernel
theorem s67_1 : allC go A111.g67_1 = true := by decide +kernel
theorem r67 : runT 160 A111.front (six (skipG go A111.g67)) A111.t67 1723 = true := by decide +kernel
theorem r68 : runT 160 A111.front (six go) A111.t68 1724 = true := by decide +kernel
theorem r69 : runT 160 A111.front (six go) A111.t69 1759 = true := by decide +kernel
theorem s70_0 : allC go A111.g70_0 = true := by decide +kernel
theorem s70_1 : allC go A111.g70_1 = true := by decide +kernel
theorem r70 : runT 160 A111.front (six (skipG go A111.g70)) A111.t70 1766 = true := by decide +kernel
theorem r71 : runT 160 A111.front (six go) A111.t71 1767 = true := by decide +kernel
theorem r72 : runT 160 A111.front (six go) A111.t72 1772 = true := by decide +kernel
theorem r73 : runT 160 A111.front (six go) A111.t73 1785 = true := by decide +kernel
theorem up64 : Part 160 A111.front (Fine six go) 0 1683 := Part.split up63 A111.g64 (allC.cons s64_0 (allC.cons s64_1 allC.nil)) r64 (by decide +kernel)
theorem up65 : Part 160 A111.front (Fine six go) 0 1701 := Part.step up64 r65 (by decide +kernel)
theorem up66 : Part 160 A111.front (Fine six go) 0 1723 := Part.step up65 r66 (by decide +kernel)
theorem up67 : Part 160 A111.front (Fine six go) 0 1724 := Part.split up66 A111.g67 (allC.cons s67_0 (allC.cons s67_1 allC.nil)) r67 (by decide +kernel)
theorem up68 : Part 160 A111.front (Fine six go) 0 1759 := Part.step up67 r68 (by decide +kernel)
theorem up69 : Part 160 A111.front (Fine six go) 0 1766 := Part.step up68 r69 (by decide +kernel)
theorem up70 : Part 160 A111.front (Fine six go) 0 1767 := Part.split up69 A111.g70 (allC.cons s70_0 (allC.cons s70_1 allC.nil)) r70 (by decide +kernel)
theorem up71 : Part 160 A111.front (Fine six go) 0 1772 := Part.step up70 r71 (by decide +kernel)
theorem up72 : Part 160 A111.front (Fine six go) 0 1785 := Part.step up71 r72 (by decide +kernel)
theorem up73 : Part 160 A111.front (Fine six go) 0 1836 := Part.step up72 r73 (by decide +kernel)
end Karp.K11
