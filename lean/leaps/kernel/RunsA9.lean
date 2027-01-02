import RunsA8
/-! Completions of prefixes for width 11. Each part imports the previous one, so that they build one at a time. -/
set_option maxRecDepth 1000000
set_option Elab.async false
namespace Karp.K11
theorem r108 : runT 160 A111.front chk A111.t108 2615 = true := by decide +kernel
theorem r109 : runT 160 A111.front chk A111.t109 2636 = true := by decide +kernel
theorem r110 : runT 160 A111.front chk A111.t110 2696 = true := by decide +kernel
theorem r111 : runT 160 A111.front chk A111.t111 2731 = true := by decide +kernel
theorem r112 : runT 160 A111.front chk A111.t112 2746 = true := by decide +kernel
theorem r113 : runT 160 A111.front chk A111.t113 2747 = true := by decide +kernel
theorem r114 : runT 160 A111.front chk A111.t114 2782 = true := by decide +kernel
theorem r115 : runT 160 A111.front chk A111.t115 2783 = true := by decide +kernel
theorem r116 : runT 160 A111.front chk A111.t116 2784 = true := by decide +kernel
theorem r117 : runT 160 A111.front chk A111.t117 2789 = true := by decide +kernel
theorem r118 : runT 160 A111.front chk A111.t118 2791 = true := by decide +kernel
theorem r119 : runT 160 A111.front chk A111.t119 2792 = true := by decide +kernel
theorem q108 : Part 160 A111.front chk 0 2636 := Part.step up8 r108 (by decide +kernel)
theorem q109 : Part 160 A111.front chk 0 2696 := Part.step q108 r109 (by decide +kernel)
theorem q110 : Part 160 A111.front chk 0 2731 := Part.step q109 r110 (by decide +kernel)
theorem q111 : Part 160 A111.front chk 0 2746 := Part.step q110 r111 (by decide +kernel)
theorem q112 : Part 160 A111.front chk 0 2747 := Part.step q111 r112 (by decide +kernel)
theorem q113 : Part 160 A111.front chk 0 2782 := Part.step q112 r113 (by decide +kernel)
theorem q114 : Part 160 A111.front chk 0 2783 := Part.step q113 r114 (by decide +kernel)
theorem q115 : Part 160 A111.front chk 0 2784 := Part.step q114 r115 (by decide +kernel)
theorem q116 : Part 160 A111.front chk 0 2789 := Part.step q115 r116 (by decide +kernel)
theorem q117 : Part 160 A111.front chk 0 2791 := Part.step q116 r117 (by decide +kernel)
theorem q118 : Part 160 A111.front chk 0 2792 := Part.step q117 r118 (by decide +kernel)
theorem up9 : Part 160 A111.front chk 0 2810 := Part.step q118 r119 (by decide +kernel)
end Karp.K11
