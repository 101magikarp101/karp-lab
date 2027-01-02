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
end Karp.K11
