import RunsA0
/-! Completions of prefixes for width 11. Each part imports the previous one, so that they build one at a time. -/
set_option maxRecDepth 1000000
set_option Elab.async false
namespace Karp.K11
theorem r12 : runT 160 A111.front chk A111.t12 382 = true := by decide +kernel
theorem r13 : runT 160 A111.front chk A111.t13 383 = true := by decide +kernel
theorem r14 : runT 160 A111.front chk A111.t14 385 = true := by decide +kernel
theorem r15 : runT 160 A111.front chk A111.t15 387 = true := by decide +kernel
theorem r16 : runT 160 A111.front chk A111.t16 389 = true := by decide +kernel
theorem r17 : runT 160 A111.front chk A111.t17 394 = true := by decide +kernel
theorem r18 : runT 160 A111.front chk A111.t18 395 = true := by decide +kernel
theorem r19 : runT 160 A111.front chk A111.t19 410 = true := by decide +kernel
theorem r20 : runT 160 A111.front chk A111.t20 440 = true := by decide +kernel
theorem r21 : runT 160 A111.front chk A111.t21 455 = true := by decide +kernel
theorem r22 : runT 160 A111.front chk A111.t22 486 = true := by decide +kernel
theorem r23 : runT 160 A111.front chk A111.t23 570 = true := by decide +kernel
theorem q12 : Part 160 A111.front chk 0 383 := Part.step up0 r12 (by decide +kernel)
theorem q13 : Part 160 A111.front chk 0 385 := Part.step q12 r13 (by decide +kernel)
theorem q14 : Part 160 A111.front chk 0 387 := Part.step q13 r14 (by decide +kernel)
theorem q15 : Part 160 A111.front chk 0 389 := Part.step q14 r15 (by decide +kernel)
theorem q16 : Part 160 A111.front chk 0 394 := Part.step q15 r16 (by decide +kernel)
theorem q17 : Part 160 A111.front chk 0 395 := Part.step q16 r17 (by decide +kernel)
theorem q18 : Part 160 A111.front chk 0 410 := Part.step q17 r18 (by decide +kernel)
theorem q19 : Part 160 A111.front chk 0 440 := Part.step q18 r19 (by decide +kernel)
theorem q20 : Part 160 A111.front chk 0 455 := Part.step q19 r20 (by decide +kernel)
theorem q21 : Part 160 A111.front chk 0 486 := Part.step q20 r21 (by decide +kernel)
theorem q22 : Part 160 A111.front chk 0 570 := Part.step q21 r22 (by decide +kernel)
theorem up1 : Part 160 A111.front chk 0 604 := Part.step q22 r23 (by decide +kernel)
end Karp.K11
