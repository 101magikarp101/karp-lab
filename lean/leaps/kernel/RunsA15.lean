import RunsA14
/-! Completions of prefixes for width 11. Each part imports the previous one, so that they build one at a time. -/
set_option maxRecDepth 1000000
set_option Elab.async false
namespace Karp.K11
theorem s126_8 : allC go A111.g126_8 = true := by decide +kernel
theorem s126_9 : allC go A111.g126_9 = true := by decide +kernel
theorem s126_10 : allC go A111.g126_10 = true := by decide +kernel
theorem s126_11 : allC go A111.g126_11 = true := by decide +kernel
theorem s126_12 : allC go A111.g126_12 = true := by decide +kernel
theorem s126_13 : allC go A111.g126_13 = true := by decide +kernel
theorem r126 : runT 160 A111.front (six (skipG go A111.g126)) A111.t126 2782 = true := by decide +kernel
theorem s127_0 : allC go A111.g127_0 = true := by decide +kernel
theorem s127_1 : allC go A111.g127_1 = true := by decide +kernel
theorem s127_2 : allC go A111.g127_2 = true := by decide +kernel
theorem s127_3 : allC go A111.g127_3 = true := by decide +kernel
theorem r127 : runT 160 A111.front (six (skipG go A111.g127)) A111.t127 2783 = true := by decide +kernel
theorem r128 : runT 160 A111.front (six go) A111.t128 2784 = true := by decide +kernel
theorem r129 : runT 160 A111.front (six go) A111.t129 2786 = true := by decide +kernel
theorem s130_0 : allC go A111.g130_0 = true := by decide +kernel
theorem s130_1 : allC go A111.g130_1 = true := by decide +kernel
theorem up126 : Part 160 A111.front (Fine six go) 0 2783 := Part.split up125 A111.g126 (allC.cons s126_0 (allC.cons s126_1 (allC.cons s126_2 (allC.cons s126_3 (allC.cons s126_4 (allC.cons s126_5 (allC.cons s126_6 (allC.cons s126_7 (allC.cons s126_8 (allC.cons s126_9 (allC.cons s126_10 (allC.cons s126_11 (allC.cons s126_12 (allC.cons s126_13 allC.nil)))))))))))))) r126 (by decide +kernel)
theorem up127 : Part 160 A111.front (Fine six go) 0 2784 := Part.split up126 A111.g127 (allC.cons s127_0 (allC.cons s127_1 (allC.cons s127_2 (allC.cons s127_3 allC.nil)))) r127 (by decide +kernel)
theorem up128 : Part 160 A111.front (Fine six go) 0 2786 := Part.step up127 r128 (by decide +kernel)
theorem up129 : Part 160 A111.front (Fine six go) 0 2791 := Part.step up128 r129 (by decide +kernel)
end Karp.K11
