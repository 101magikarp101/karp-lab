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
theorem q120 : Part 160 A111.front chk 0 2832 := Part.step up9 r120 (by decide +kernel)
theorem q121 : Part 160 A111.front chk 0 2941 := Part.step q120 r121 (by decide +kernel)
theorem q122 : Part 160 A111.front chk 0 3000 := Part.step q121 r122 (by decide +kernel)
theorem q123 : Part 160 A111.front chk 0 3081 := Part.step q122 r123 (by decide +kernel)
theorem q124 : Part 160 A111.front chk 0 3165 := Part.step q123 r124 (by decide +kernel)
theorem q125 : Part 160 A111.front chk 0 3222 := Part.step q124 r125 (by decide +kernel)
theorem q126 : Part 160 A111.front chk 0 3231 := Part.step q125 r126 (by decide +kernel)
theorem q127 : Part 160 A111.front chk 0 3232 := Part.step q126 r127 (by decide +kernel)
theorem q128 : Part 160 A111.front chk 0 3315 := Part.step q127 r128 (by decide +kernel)
theorem q129 : Part 160 A111.front chk 0 3341 := Part.step q128 r129 (by decide +kernel)
theorem q130 : Part 160 A111.front chk 0 3342 := Part.step q129 r130 (by decide +kernel)
theorem up10 : Part 160 A111.front chk 0 3477 := Part.step q130 r131 (by decide +kernel)
end Karp.K11
