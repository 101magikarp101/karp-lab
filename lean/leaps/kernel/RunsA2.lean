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
end Karp.K11
