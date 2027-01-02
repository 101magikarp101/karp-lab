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
end Karp.K11
