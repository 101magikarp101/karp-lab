import RunsA8
/-! Completions of prefixes for width 11. Each part imports the previous one, so that they build one at a time. -/
set_option maxRecDepth 1000000
set_option Elab.async false
namespace Karp.K11
theorem r74 : runT 160 A111.front (six go) A111.t74 1836 = true := by decide +kernel
theorem s75_0 : allC go A111.g75_0 = true := by decide +kernel
theorem s75_1 : allC go A111.g75_1 = true := by decide +kernel
theorem s75_2 : allC go A111.g75_2 = true := by decide +kernel
theorem s75_3 : allC go A111.g75_3 = true := by decide +kernel
theorem r75 : runT 160 A111.front (six (skipG go A111.g75)) A111.t75 1851 = true := by decide +kernel
theorem s76_0 : allC go A111.g76_0 = true := by decide +kernel
theorem s76_1 : allC go A111.g76_1 = true := by decide +kernel
theorem s76_2 : allC go A111.g76_2 = true := by decide +kernel
theorem r76 : runT 160 A111.front (six (skipG go A111.g76)) A111.t76 1852 = true := by decide +kernel
theorem r77 : runT 160 A111.front (six go) A111.t77 1853 = true := by decide +kernel
theorem s78_0 : allC go A111.g78_0 = true := by decide +kernel
theorem s78_1 : allC go A111.g78_1 = true := by decide +kernel
theorem r78 : runT 160 A111.front (six (skipG go A111.g78)) A111.t78 1855 = true := by decide +kernel
theorem r79 : runT 160 A111.front (six go) A111.t79 1856 = true := by decide +kernel
theorem r80 : runT 160 A111.front (six go) A111.t80 1858 = true := by decide +kernel
theorem up74 : Part 160 A111.front (Fine six go) 0 1851 := Part.step up73 r74 (by decide +kernel)
theorem up75 : Part 160 A111.front (Fine six go) 0 1852 := Part.split up74 A111.g75 (allC.cons s75_0 (allC.cons s75_1 (allC.cons s75_2 (allC.cons s75_3 allC.nil)))) r75 (by decide +kernel)
theorem up76 : Part 160 A111.front (Fine six go) 0 1853 := Part.split up75 A111.g76 (allC.cons s76_0 (allC.cons s76_1 (allC.cons s76_2 allC.nil))) r76 (by decide +kernel)
theorem up77 : Part 160 A111.front (Fine six go) 0 1855 := Part.step up76 r77 (by decide +kernel)
theorem up78 : Part 160 A111.front (Fine six go) 0 1856 := Part.split up77 A111.g78 (allC.cons s78_0 (allC.cons s78_1 allC.nil)) r78 (by decide +kernel)
theorem up79 : Part 160 A111.front (Fine six go) 0 1858 := Part.step up78 r79 (by decide +kernel)
theorem up80 : Part 160 A111.front (Fine six go) 0 1861 := Part.step up79 r80 (by decide +kernel)
end Karp.K11
