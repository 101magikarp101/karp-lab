import RunsA16
/-! Completions of prefixes for width 11. Each part imports the previous one, so that they build one at a time. -/
set_option maxRecDepth 1000000
set_option Elab.async false
namespace Karp.K11
theorem s144_0 : allC go A111.g144_0 = true := by decide +kernel
theorem s144_1 : allC go A111.g144_1 = true := by decide +kernel
theorem r144 : runT 160 A111.front (six (skipG go A111.g144)) A111.t144 3341 = true := by decide +kernel
theorem r145 : runT 160 A111.front (six go) A111.t145 3342 = true := by decide +kernel
theorem r146 : runT 160 A111.front (six go) A111.t146 3475 = true := by decide +kernel
theorem s147_0 : allC go A111.g147_0 = true := by decide +kernel
theorem r147 : runT 160 A111.front (six (skipG go A111.g147)) A111.t147 3478 = true := by decide +kernel
theorem r148 : runT 160 A111.front (six go) A111.t148 3479 = true := by decide +kernel
theorem r149 : runT 160 A111.front (six go) A111.t149 3539 = true := by decide +kernel
theorem s150_0 : allC go A111.g150_0 = true := by decide +kernel
theorem s150_1 : allC go A111.g150_1 = true := by decide +kernel
theorem r150 : runT 160 A111.front (six (skipG go A111.g150)) A111.t150 3544 = true := by decide +kernel
theorem r151 : runT 160 A111.front (six go) A111.t151 3545 = true := by decide +kernel
theorem r152 : runT 160 A111.front (six go) A111.t152 3590 = true := by decide +kernel
theorem s153_0 : allC go A111.g153_0 = true := by decide +kernel
theorem s153_1 : allC go A111.g153_1 = true := by decide +kernel
theorem up144 : Part 160 A111.front (Fine six go) 0 3342 := Part.split up143 A111.g144 (allC.cons s144_0 (allC.cons s144_1 allC.nil)) r144 (by decide +kernel)
theorem up145 : Part 160 A111.front (Fine six go) 0 3475 := Part.step up144 r145 (by decide +kernel)
theorem up146 : Part 160 A111.front (Fine six go) 0 3478 := Part.step up145 r146 (by decide +kernel)
theorem up147 : Part 160 A111.front (Fine six go) 0 3479 := Part.split up146 A111.g147 (allC.cons s147_0 allC.nil) r147 (by decide +kernel)
theorem up148 : Part 160 A111.front (Fine six go) 0 3539 := Part.step up147 r148 (by decide +kernel)
theorem up149 : Part 160 A111.front (Fine six go) 0 3544 := Part.step up148 r149 (by decide +kernel)
theorem up150 : Part 160 A111.front (Fine six go) 0 3545 := Part.split up149 A111.g150 (allC.cons s150_0 (allC.cons s150_1 allC.nil)) r150 (by decide +kernel)
theorem up151 : Part 160 A111.front (Fine six go) 0 3590 := Part.step up150 r151 (by decide +kernel)
theorem up152 : Part 160 A111.front (Fine six go) 0 3698 := Part.step up151 r152 (by decide +kernel)
end Karp.K11
