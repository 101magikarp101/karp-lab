import SixFacts
import Six111
/-! Completions of prefixes for width 11. Each part imports the previous one, so that they build one at a time. -/
set_option maxRecDepth 1000000
set_option Elab.async false
namespace Karp.K11
theorem r0 : runT 160 A111.front (six go) A111.t0 0 = true := by decide +kernel
theorem s1_0 : allC go A111.g1_0 = true := by decide +kernel
theorem s1_1 : allC go A111.g1_1 = true := by decide +kernel
theorem s1_2 : allC go A111.g1_2 = true := by decide +kernel
theorem r1 : runT 160 A111.front (six (skipG go A111.g1)) A111.t1 65 = true := by decide +kernel
theorem s2_0 : allC go A111.g2_0 = true := by decide +kernel
theorem s2_1 : allC go A111.g2_1 = true := by decide +kernel
theorem s2_2 : allC go A111.g2_2 = true := by decide +kernel
theorem r2 : runT 160 A111.front (six (skipG go A111.g2)) A111.t2 66 = true := by decide +kernel
theorem r3 : runT 160 A111.front (six go) A111.t3 67 = true := by decide +kernel
theorem r4 : runT 160 A111.front (six go) A111.t4 320 = true := by decide +kernel
theorem r5 : runT 160 A111.front (six go) A111.t5 321 = true := by decide +kernel
theorem r6 : runT 160 A111.front (six go) A111.t6 322 = true := by decide +kernel
theorem r7 : runT 160 A111.front (six go) A111.t7 329 = true := by decide +kernel
theorem s8_0 : allC go A111.g8_0 = true := by decide +kernel
theorem s8_1 : allC go A111.g8_1 = true := by decide +kernel
theorem up0 : Part 160 A111.front (Fine six go) 0 65 := Part.step Part.nil r0 (by decide +kernel)
theorem up1 : Part 160 A111.front (Fine six go) 0 66 := Part.split up0 A111.g1 (allC.cons s1_0 (allC.cons s1_1 (allC.cons s1_2 allC.nil))) r1 (by decide +kernel)
theorem up2 : Part 160 A111.front (Fine six go) 0 67 := Part.split up1 A111.g2 (allC.cons s2_0 (allC.cons s2_1 (allC.cons s2_2 allC.nil))) r2 (by decide +kernel)
theorem up3 : Part 160 A111.front (Fine six go) 0 320 := Part.step up2 r3 (by decide +kernel)
theorem up4 : Part 160 A111.front (Fine six go) 0 321 := Part.step up3 r4 (by decide +kernel)
theorem up5 : Part 160 A111.front (Fine six go) 0 322 := Part.step up4 r5 (by decide +kernel)
theorem up6 : Part 160 A111.front (Fine six go) 0 329 := Part.step up5 r6 (by decide +kernel)
theorem up7 : Part 160 A111.front (Fine six go) 0 333 := Part.step up6 r7 (by decide +kernel)
end Karp.K11
