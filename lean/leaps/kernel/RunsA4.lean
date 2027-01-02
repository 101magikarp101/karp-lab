import RunsA3
/-! Completions of prefixes for width 11. Each part imports the previous one, so that they build one at a time. -/
set_option maxRecDepth 1000000
set_option Elab.async false
namespace Karp.K11
theorem r28 : runT 160 A111.front (six go) A111.t28 631 = true := by decide +kernel
theorem s29_0 : allC go A111.g29_0 = true := by decide +kernel
theorem s29_1 : allC go A111.g29_1 = true := by decide +kernel
theorem r29 : runT 160 A111.front (six (skipG go A111.g29)) A111.t29 638 = true := by decide +kernel
theorem r30 : runT 160 A111.front (six go) A111.t30 639 = true := by decide +kernel
theorem r31 : runT 160 A111.front (six go) A111.t31 658 = true := by decide +kernel
theorem r32 : runT 160 A111.front (six go) A111.t32 831 = true := by decide +kernel
theorem r33 : runT 160 A111.front (six go) A111.t33 942 = true := by decide +kernel
theorem s34_0 : allC go A111.g34_0 = true := by decide +kernel
theorem s34_1 : allC go A111.g34_1 = true := by decide +kernel
theorem r34 : runT 160 A111.front (six (skipG go A111.g34)) A111.t34 1026 = true := by decide +kernel
theorem r35 : runT 160 A111.front (six go) A111.t35 1027 = true := by decide +kernel
theorem s36_0 : allC go A111.g36_0 = true := by decide +kernel
theorem s36_1 : allC go A111.g36_1 = true := by decide +kernel
theorem r36 : runT 160 A111.front (six (skipG go A111.g36)) A111.t36 1035 = true := by decide +kernel
theorem r37 : runT 160 A111.front (six go) A111.t37 1036 = true := by decide +kernel
theorem up28 : Part 160 A111.front (Fine six go) 0 638 := Part.step up27 r28 (by decide +kernel)
theorem up29 : Part 160 A111.front (Fine six go) 0 639 := Part.split up28 A111.g29 (allC.cons s29_0 (allC.cons s29_1 allC.nil)) r29 (by decide +kernel)
theorem up30 : Part 160 A111.front (Fine six go) 0 658 := Part.step up29 r30 (by decide +kernel)
theorem up31 : Part 160 A111.front (Fine six go) 0 831 := Part.step up30 r31 (by decide +kernel)
theorem up32 : Part 160 A111.front (Fine six go) 0 942 := Part.step up31 r32 (by decide +kernel)
theorem up33 : Part 160 A111.front (Fine six go) 0 1026 := Part.step up32 r33 (by decide +kernel)
theorem up34 : Part 160 A111.front (Fine six go) 0 1027 := Part.split up33 A111.g34 (allC.cons s34_0 (allC.cons s34_1 allC.nil)) r34 (by decide +kernel)
theorem up35 : Part 160 A111.front (Fine six go) 0 1035 := Part.step up34 r35 (by decide +kernel)
theorem up36 : Part 160 A111.front (Fine six go) 0 1036 := Part.split up35 A111.g36 (allC.cons s36_0 (allC.cons s36_1 allC.nil)) r36 (by decide +kernel)
theorem up37 : Part 160 A111.front (Fine six go) 0 1308 := Part.step up36 r37 (by decide +kernel)
end Karp.K11
