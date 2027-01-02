import RunsA9
/-! Completions of prefixes for width 11. Each part imports the previous one, so that they build one at a time. -/
set_option maxRecDepth 1000000
set_option Elab.async false
namespace Karp.K11
theorem r120 : runT 160 A111.front chk A111.t120 2810 = true := by decide +kernel
theorem r121 : runT 160 A111.front chk A111.t121 2832 = true := by decide +kernel
theorem r122 : runT 160 A111.front chk A111.t122 2941 = true := by decide +kernel
theorem r123 : runT 160 A111.front chk A111.t123 3000 = true := by decide +kernel
theorem r124 : runT 160 A111.front chk A111.t124 3081 = true := by decide +kernel
theorem r125 : runT 160 A111.front chk A111.t125 3165 = true := by decide +kernel
theorem r126 : runT 160 A111.front chk A111.t126 3222 = true := by decide +kernel
theorem r127 : runT 160 A111.front chk A111.t127 3231 = true := by decide +kernel
theorem r128 : runT 160 A111.front chk A111.t128 3232 = true := by decide +kernel
theorem r129 : runT 160 A111.front chk A111.t129 3315 = true := by decide +kernel
theorem r130 : runT 160 A111.front chk A111.t130 3341 = true := by decide +kernel
theorem r131 : runT 160 A111.front chk A111.t131 3342 = true := by decide +kernel
end Karp.K11
