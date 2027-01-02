import RunsA1
/-! Completions of prefixes for width 11. Each part imports the previous one, so that they build one at a time. -/
set_option maxRecDepth 1000000
set_option Elab.async false
namespace Karp.K11
theorem r24 : runT 160 A111.front chk A111.t24 604 = true := by decide +kernel
theorem r25 : runT 160 A111.front chk A111.t25 622 = true := by decide +kernel
theorem r26 : runT 160 A111.front chk A111.t26 638 = true := by decide +kernel
theorem r27 : runT 160 A111.front chk A111.t27 642 = true := by decide +kernel
theorem r28 : runT 160 A111.front chk A111.t28 696 = true := by decide +kernel
theorem r29 : runT 160 A111.front chk A111.t29 867 = true := by decide +kernel
theorem r30 : runT 160 A111.front chk A111.t30 1021 = true := by decide +kernel
theorem r31 : runT 160 A111.front chk A111.t31 1026 = true := by decide +kernel
theorem r32 : runT 160 A111.front chk A111.t32 1035 = true := by decide +kernel
theorem r33 : runT 160 A111.front chk A111.t33 1036 = true := by decide +kernel
theorem r34 : runT 160 A111.front chk A111.t34 1341 = true := by decide +kernel
theorem r35 : runT 160 A111.front chk A111.t35 1569 = true := by decide +kernel
theorem q24 : Part 160 A111.front chk 0 622 := Part.step up1 r24 (by decide +kernel)
theorem q25 : Part 160 A111.front chk 0 638 := Part.step q24 r25 (by decide +kernel)
theorem q26 : Part 160 A111.front chk 0 642 := Part.step q25 r26 (by decide +kernel)
theorem q27 : Part 160 A111.front chk 0 696 := Part.step q26 r27 (by decide +kernel)
theorem q28 : Part 160 A111.front chk 0 867 := Part.step q27 r28 (by decide +kernel)
theorem q29 : Part 160 A111.front chk 0 1021 := Part.step q28 r29 (by decide +kernel)
theorem q30 : Part 160 A111.front chk 0 1026 := Part.step q29 r30 (by decide +kernel)
theorem q31 : Part 160 A111.front chk 0 1035 := Part.step q30 r31 (by decide +kernel)
theorem q32 : Part 160 A111.front chk 0 1036 := Part.step q31 r32 (by decide +kernel)
theorem q33 : Part 160 A111.front chk 0 1341 := Part.step q32 r33 (by decide +kernel)
theorem q34 : Part 160 A111.front chk 0 1569 := Part.step q33 r34 (by decide +kernel)
theorem up2 : Part 160 A111.front chk 0 1588 := Part.step q34 r35 (by decide +kernel)
end Karp.K11
