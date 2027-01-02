import RunsA5
/-! Completions of prefixes for width 11. Each part imports the previous one, so that they build one at a time. -/
set_option maxRecDepth 1000000
set_option Elab.async false
namespace Karp.K11
theorem s47_0 : allC go A111.g47_0 = true := by decide +kernel
theorem s47_1 : allC go A111.g47_1 = true := by decide +kernel
theorem r47 : runT 160 A111.front (six (skipG go A111.g47)) A111.t47 1611 = true := by decide +kernel
theorem r48 : runT 160 A111.front (six go) A111.t48 1612 = true := by decide +kernel
theorem s49_0 : allC go A111.g49_0 = true := by decide +kernel
theorem s49_1 : allC go A111.g49_1 = true := by decide +kernel
theorem r49 : runT 160 A111.front (six (skipG go A111.g49)) A111.t49 1616 = true := by decide +kernel
theorem r50 : runT 160 A111.front (six go) A111.t50 1617 = true := by decide +kernel
theorem s51_0 : allC go A111.g51_0 = true := by decide +kernel
theorem s51_1 : allC go A111.g51_1 = true := by decide +kernel
theorem r51 : runT 160 A111.front (six (skipG go A111.g51)) A111.t51 1618 = true := by decide +kernel
theorem r52 : runT 160 A111.front (six go) A111.t52 1619 = true := by decide +kernel
theorem s53_0 : allC go A111.g53_0 = true := by decide +kernel
theorem s53_1 : allC go A111.g53_1 = true := by decide +kernel
theorem s53_2 : allC go A111.g53_2 = true := by decide +kernel
theorem r53 : runT 160 A111.front (six (skipG go A111.g53)) A111.t53 1621 = true := by decide +kernel
theorem up47 : Part 160 A111.front (Fine six go) 0 1612 := Part.split up46 A111.g47 (allC.cons s47_0 (allC.cons s47_1 allC.nil)) r47 (by decide +kernel)
theorem up48 : Part 160 A111.front (Fine six go) 0 1616 := Part.step up47 r48 (by decide +kernel)
theorem up49 : Part 160 A111.front (Fine six go) 0 1617 := Part.split up48 A111.g49 (allC.cons s49_0 (allC.cons s49_1 allC.nil)) r49 (by decide +kernel)
theorem up50 : Part 160 A111.front (Fine six go) 0 1618 := Part.step up49 r50 (by decide +kernel)
theorem up51 : Part 160 A111.front (Fine six go) 0 1619 := Part.split up50 A111.g51 (allC.cons s51_0 (allC.cons s51_1 allC.nil)) r51 (by decide +kernel)
theorem up52 : Part 160 A111.front (Fine six go) 0 1621 := Part.step up51 r52 (by decide +kernel)
theorem up53 : Part 160 A111.front (Fine six go) 0 1622 := Part.split up52 A111.g53 (allC.cons s53_0 (allC.cons s53_1 (allC.cons s53_2 allC.nil))) r53 (by decide +kernel)
end Karp.K11
