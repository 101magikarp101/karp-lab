import RunsA18
/-! Completions of prefixes for width 11. Each part imports the previous one, so that they build one at a time. -/
set_option maxRecDepth 1000000
set_option Elab.async false
namespace Karp.K11
theorem r165 : runT 160 A111.front (six go) A111.t165 4146 = true := by decide +kernel
theorem r166 : runT 160 A111.front (six go) A111.t166 4180 = true := by decide +kernel
theorem r167 : runT 160 A111.front (six go) A111.t167 4276 = true := by decide +kernel
theorem r168 : runT 160 A111.front (six go) A111.t168 4350 = true := by decide +kernel
theorem s169_0 : allC go A111.g169_0 = true := by decide +kernel
theorem s169_1 : allC go A111.g169_1 = true := by decide +kernel
theorem s169_2 : allC go A111.g169_2 = true := by decide +kernel
theorem r169 : runT 160 A111.front (six (skipG go A111.g169)) A111.t169 4354 = true := by decide +kernel
theorem r170 : runT 160 A111.front (six go) A111.t170 4355 = true := by decide +kernel
theorem r171 : runT 160 A111.front (six go) A111.t171 4397 = true := by decide +kernel
theorem r172 : runT 160 A111.front (six go) A111.t172 4428 = true := by decide +kernel
theorem r173 : runT 160 A111.front (six go) A111.t173 4465 = true := by decide +kernel
theorem up165 : Part 160 A111.front (Fine six go) 0 4180 := Part.step up164 r165 (by decide +kernel)
theorem up166 : Part 160 A111.front (Fine six go) 0 4276 := Part.step up165 r166 (by decide +kernel)
theorem up167 : Part 160 A111.front (Fine six go) 0 4350 := Part.step up166 r167 (by decide +kernel)
theorem up168 : Part 160 A111.front (Fine six go) 0 4354 := Part.step up167 r168 (by decide +kernel)
theorem up169 : Part 160 A111.front (Fine six go) 0 4355 := Part.split up168 A111.g169 (allC.cons s169_0 (allC.cons s169_1 (allC.cons s169_2 allC.nil))) r169 (by decide +kernel)
theorem up170 : Part 160 A111.front (Fine six go) 0 4397 := Part.step up169 r170 (by decide +kernel)
theorem up171 : Part 160 A111.front (Fine six go) 0 4428 := Part.step up170 r171 (by decide +kernel)
theorem up172 : Part 160 A111.front (Fine six go) 0 4465 := Part.step up171 r172 (by decide +kernel)
theorem up173 : Part 160 A111.front (Fine six go) 0 4537 := Part.step up172 r173 (by decide +kernel)
end Karp.K11
