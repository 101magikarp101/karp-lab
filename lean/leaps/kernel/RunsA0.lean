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
end Karp.K11
