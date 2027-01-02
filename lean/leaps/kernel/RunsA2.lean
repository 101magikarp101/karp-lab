import RunsA1
/-! Completions of prefixes for width 11. Each part imports the previous one, so that they build one at a time. -/
set_option maxRecDepth 1000000
set_option Elab.async false
namespace Karp.K11
theorem s11_1 : allC go A111.g11_1 = true := by decide +kernel
theorem s11_2 : allC go A111.g11_2 = true := by decide +kernel
theorem s11_3 : allC go A111.g11_3 = true := by decide +kernel
theorem s11_4 : allC go A111.g11_4 = true := by decide +kernel
theorem s11_5 : allC go A111.g11_5 = true := by decide +kernel
theorem s11_6 : allC go A111.g11_6 = true := by decide +kernel
theorem s11_7 : allC go A111.g11_7 = true := by decide +kernel
theorem s11_8 : allC go A111.g11_8 = true := by decide +kernel
theorem r11 : runT 160 A111.front (six (skipG go A111.g11)) A111.t11 380 = true := by decide +kernel
theorem r12 : runT 160 A111.front (six go) A111.t12 381 = true := by decide +kernel
theorem s13_0 : allC go A111.g13_0 = true := by decide +kernel
theorem s13_1 : allC go A111.g13_1 = true := by decide +kernel
theorem s13_2 : allC go A111.g13_2 = true := by decide +kernel
theorem s13_3 : allC go A111.g13_3 = true := by decide +kernel
theorem s13_4 : allC go A111.g13_4 = true := by decide +kernel
theorem r13 : runT 160 A111.front (six (skipG go A111.g13)) A111.t13 382 = true := by decide +kernel
theorem up11 : Part 160 A111.front (Fine six go) 0 381 := Part.split up10 A111.g11 (allC.cons s11_0 (allC.cons s11_1 (allC.cons s11_2 (allC.cons s11_3 (allC.cons s11_4 (allC.cons s11_5 (allC.cons s11_6 (allC.cons s11_7 (allC.cons s11_8 allC.nil))))))))) r11 (by decide +kernel)
theorem up12 : Part 160 A111.front (Fine six go) 0 382 := Part.step up11 r12 (by decide +kernel)
theorem up13 : Part 160 A111.front (Fine six go) 0 383 := Part.split up12 A111.g13 (allC.cons s13_0 (allC.cons s13_1 (allC.cons s13_2 (allC.cons s13_3 (allC.cons s13_4 allC.nil))))) r13 (by decide +kernel)
end Karp.K11
