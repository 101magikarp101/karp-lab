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
end Karp.K11
