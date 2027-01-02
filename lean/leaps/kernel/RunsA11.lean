import RunsA10
/-! Completions of prefixes for width 11. Each part imports the previous one, so that they build one at a time. -/
set_option maxRecDepth 1000000
set_option Elab.async false
namespace Karp.K11
theorem r132 : runT 160 A111.front chk A111.t132 3477 = true := by decide +kernel
theorem r133 : runT 160 A111.front chk A111.t133 3485 = true := by decide +kernel
theorem r134 : runT 160 A111.front chk A111.t134 3539 = true := by decide +kernel
theorem r135 : runT 160 A111.front chk A111.t135 3544 = true := by decide +kernel
theorem r136 : runT 160 A111.front chk A111.t136 3545 = true := by decide +kernel
theorem r137 : runT 160 A111.front chk A111.t137 3603 = true := by decide +kernel
theorem r138 : runT 160 A111.front chk A111.t138 3698 = true := by decide +kernel
theorem r139 : runT 160 A111.front chk A111.t139 3699 = true := by decide +kernel
theorem r140 : runT 160 A111.front chk A111.t140 3703 = true := by decide +kernel
theorem r141 : runT 160 A111.front chk A111.t141 3704 = true := by decide +kernel
theorem r142 : runT 160 A111.front chk A111.t142 3732 = true := by decide +kernel
theorem r143 : runT 160 A111.front chk A111.t143 3736 = true := by decide +kernel
end Karp.K11
