import RunsA13
/-! Completions of prefixes for width 11. Each part imports the previous one, so that they build one at a time. -/
set_option maxRecDepth 1000000
set_option Elab.async false
namespace Karp.K11
theorem r120 : runT 160 A111.front (six go) A111.t120 2687 = true := by decide +kernel
theorem r121 : runT 160 A111.front (six go) A111.t121 2715 = true := by decide +kernel
theorem r122 : runT 160 A111.front (six go) A111.t122 2733 = true := by decide +kernel
theorem s123_0 : allC go A111.g123_0 = true := by decide +kernel
theorem s123_1 : allC go A111.g123_1 = true := by decide +kernel
theorem r123 : runT 160 A111.front (six (skipG go A111.g123)) A111.t123 2746 = true := by decide +kernel
theorem r124 : runT 160 A111.front (six go) A111.t124 2747 = true := by decide +kernel
theorem r125 : runT 160 A111.front (six go) A111.t125 2771 = true := by decide +kernel
theorem s126_0 : allC go A111.g126_0 = true := by decide +kernel
theorem s126_1 : allC go A111.g126_1 = true := by decide +kernel
theorem s126_2 : allC go A111.g126_2 = true := by decide +kernel
theorem s126_3 : allC go A111.g126_3 = true := by decide +kernel
theorem s126_4 : allC go A111.g126_4 = true := by decide +kernel
theorem s126_5 : allC go A111.g126_5 = true := by decide +kernel
theorem s126_6 : allC go A111.g126_6 = true := by decide +kernel
theorem s126_7 : allC go A111.g126_7 = true := by decide +kernel
theorem up120 : Part 160 A111.front (Fine six go) 0 2715 := Part.step up119 r120 (by decide +kernel)
theorem up121 : Part 160 A111.front (Fine six go) 0 2733 := Part.step up120 r121 (by decide +kernel)
theorem up122 : Part 160 A111.front (Fine six go) 0 2746 := Part.step up121 r122 (by decide +kernel)
theorem up123 : Part 160 A111.front (Fine six go) 0 2747 := Part.split up122 A111.g123 (allC.cons s123_0 (allC.cons s123_1 allC.nil)) r123 (by decide +kernel)
theorem up124 : Part 160 A111.front (Fine six go) 0 2771 := Part.step up123 r124 (by decide +kernel)
theorem up125 : Part 160 A111.front (Fine six go) 0 2782 := Part.step up124 r125 (by decide +kernel)
end Karp.K11
