import RunsA0
/-! Completions of prefixes for width 11. Each part imports the previous one, so that they build one at a time. -/
set_option maxRecDepth 1000000
set_option Elab.async false
namespace Karp.K11
theorem s8_2 : allC go A111.g8_2 = true := by decide +kernel
theorem r8 : runT 160 A111.front (six (skipG go A111.g8)) A111.t8 333 = true := by decide +kernel
theorem r9 : runT 160 A111.front (six go) A111.t9 334 = true := by decide +kernel
theorem s10_0 : allC go A111.g10_0 = true := by decide +kernel
theorem s10_1 : allC go A111.g10_1 = true := by decide +kernel
theorem s10_2 : allC go A111.g10_2 = true := by decide +kernel
theorem s10_3 : allC go A111.g10_3 = true := by decide +kernel
theorem s10_4 : allC go A111.g10_4 = true := by decide +kernel
theorem s10_5 : allC go A111.g10_5 = true := by decide +kernel
theorem s10_6 : allC go A111.g10_6 = true := by decide +kernel
theorem s10_7 : allC go A111.g10_7 = true := by decide +kernel
theorem s10_8 : allC go A111.g10_8 = true := by decide +kernel
theorem s10_9 : allC go A111.g10_9 = true := by decide +kernel
theorem s10_10 : allC go A111.g10_10 = true := by decide +kernel
theorem r10 : runT 160 A111.front (six (skipG go A111.g10)) A111.t10 379 = true := by decide +kernel
theorem s11_0 : allC go A111.g11_0 = true := by decide +kernel
theorem up8 : Part 160 A111.front (Fine six go) 0 334 := Part.split up7 A111.g8 (allC.cons s8_0 (allC.cons s8_1 (allC.cons s8_2 allC.nil))) r8 (by decide +kernel)
theorem up9 : Part 160 A111.front (Fine six go) 0 379 := Part.step up8 r9 (by decide +kernel)
theorem up10 : Part 160 A111.front (Fine six go) 0 380 := Part.split up9 A111.g10 (allC.cons s10_0 (allC.cons s10_1 (allC.cons s10_2 (allC.cons s10_3 (allC.cons s10_4 (allC.cons s10_5 (allC.cons s10_6 (allC.cons s10_7 (allC.cons s10_8 (allC.cons s10_9 (allC.cons s10_10 allC.nil))))))))))) r10 (by decide +kernel)
end Karp.K11
