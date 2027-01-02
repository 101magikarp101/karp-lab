import RunsA11
/-! Completions of prefixes for width 11. Each part imports the previous one, so that they build one at a time. -/
set_option maxRecDepth 1000000
set_option Elab.async false
namespace Karp.K11
theorem r144 : runT 160 A111.front chk A111.t144 3750 = true := by decide +kernel
theorem r145 : runT 160 A111.front chk A111.t145 3776 = true := by decide +kernel
theorem r146 : runT 160 A111.front chk A111.t146 3887 = true := by decide +kernel
theorem r147 : runT 160 A111.front chk A111.t147 3959 = true := by decide +kernel
theorem r148 : runT 160 A111.front chk A111.t148 4079 = true := by decide +kernel
theorem r149 : runT 160 A111.front chk A111.t149 4169 = true := by decide +kernel
theorem r150 : runT 160 A111.front chk A111.t150 4246 = true := by decide +kernel
theorem r151 : runT 160 A111.front chk A111.t151 4337 = true := by decide +kernel
theorem r152 : runT 160 A111.front chk A111.t152 4354 = true := by decide +kernel
theorem r153 : runT 160 A111.front chk A111.t153 4355 = true := by decide +kernel
theorem r154 : runT 160 A111.front chk A111.t154 4406 = true := by decide +kernel
theorem r155 : runT 160 A111.front chk A111.t155 4428 = true := by decide +kernel
theorem q144 : Part 160 A111.front chk 0 3776 := Part.step up11 r144 (by decide +kernel)
theorem q145 : Part 160 A111.front chk 0 3887 := Part.step q144 r145 (by decide +kernel)
theorem q146 : Part 160 A111.front chk 0 3959 := Part.step q145 r146 (by decide +kernel)
theorem q147 : Part 160 A111.front chk 0 4079 := Part.step q146 r147 (by decide +kernel)
theorem q148 : Part 160 A111.front chk 0 4169 := Part.step q147 r148 (by decide +kernel)
theorem q149 : Part 160 A111.front chk 0 4246 := Part.step q148 r149 (by decide +kernel)
theorem q150 : Part 160 A111.front chk 0 4337 := Part.step q149 r150 (by decide +kernel)
theorem q151 : Part 160 A111.front chk 0 4354 := Part.step q150 r151 (by decide +kernel)
theorem q152 : Part 160 A111.front chk 0 4355 := Part.step q151 r152 (by decide +kernel)
theorem q153 : Part 160 A111.front chk 0 4406 := Part.step q152 r153 (by decide +kernel)
theorem q154 : Part 160 A111.front chk 0 4428 := Part.step q153 r154 (by decide +kernel)
theorem up12 : Part 160 A111.front chk 0 4514 := Part.step q154 r155 (by decide +kernel)
end Karp.K11
