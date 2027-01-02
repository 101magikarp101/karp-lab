import SixFacts
import Six111
/-! Completions of prefixes for width 11. Each part imports the previous one, so that they build one at a time. -/
set_option maxRecDepth 1000000
set_option Elab.async false
namespace Karp.K11
theorem r0 : runT 160 A111.front chk A111.t0 0 = true := by decide +kernel
theorem r1 : runT 160 A111.front chk A111.t1 65 = true := by decide +kernel
theorem r2 : runT 160 A111.front chk A111.t2 66 = true := by decide +kernel
theorem r3 : runT 160 A111.front chk A111.t3 67 = true := by decide +kernel
theorem r4 : runT 160 A111.front chk A111.t4 320 = true := by decide +kernel
theorem r5 : runT 160 A111.front chk A111.t5 321 = true := by decide +kernel
theorem r6 : runT 160 A111.front chk A111.t6 323 = true := by decide +kernel
theorem r7 : runT 160 A111.front chk A111.t7 333 = true := by decide +kernel
theorem r8 : runT 160 A111.front chk A111.t8 334 = true := by decide +kernel
theorem r9 : runT 160 A111.front chk A111.t9 379 = true := by decide +kernel
theorem r10 : runT 160 A111.front chk A111.t10 380 = true := by decide +kernel
theorem r11 : runT 160 A111.front chk A111.t11 381 = true := by decide +kernel
theorem q0 : Part 160 A111.front chk 0 65 := Part.step Part.nil r0 (by decide +kernel)
theorem q1 : Part 160 A111.front chk 0 66 := Part.step q0 r1 (by decide +kernel)
theorem q2 : Part 160 A111.front chk 0 67 := Part.step q1 r2 (by decide +kernel)
theorem q3 : Part 160 A111.front chk 0 320 := Part.step q2 r3 (by decide +kernel)
theorem q4 : Part 160 A111.front chk 0 321 := Part.step q3 r4 (by decide +kernel)
theorem q5 : Part 160 A111.front chk 0 323 := Part.step q4 r5 (by decide +kernel)
theorem q6 : Part 160 A111.front chk 0 333 := Part.step q5 r6 (by decide +kernel)
theorem q7 : Part 160 A111.front chk 0 334 := Part.step q6 r7 (by decide +kernel)
theorem q8 : Part 160 A111.front chk 0 379 := Part.step q7 r8 (by decide +kernel)
theorem q9 : Part 160 A111.front chk 0 380 := Part.step q8 r9 (by decide +kernel)
theorem q10 : Part 160 A111.front chk 0 381 := Part.step q9 r10 (by decide +kernel)
theorem up0 : Part 160 A111.front chk 0 382 := Part.step q10 r11 (by decide +kernel)
end Karp.K11
