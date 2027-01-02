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
theorem q132 : Part 160 A111.front chk 0 3485 := Part.step up10 r132 (by decide +kernel)
theorem q133 : Part 160 A111.front chk 0 3539 := Part.step q132 r133 (by decide +kernel)
theorem q134 : Part 160 A111.front chk 0 3544 := Part.step q133 r134 (by decide +kernel)
theorem q135 : Part 160 A111.front chk 0 3545 := Part.step q134 r135 (by decide +kernel)
theorem q136 : Part 160 A111.front chk 0 3603 := Part.step q135 r136 (by decide +kernel)
theorem q137 : Part 160 A111.front chk 0 3698 := Part.step q136 r137 (by decide +kernel)
theorem q138 : Part 160 A111.front chk 0 3699 := Part.step q137 r138 (by decide +kernel)
theorem q139 : Part 160 A111.front chk 0 3703 := Part.step q138 r139 (by decide +kernel)
theorem q140 : Part 160 A111.front chk 0 3704 := Part.step q139 r140 (by decide +kernel)
theorem q141 : Part 160 A111.front chk 0 3732 := Part.step q140 r141 (by decide +kernel)
theorem q142 : Part 160 A111.front chk 0 3736 := Part.step q141 r142 (by decide +kernel)
theorem up11 : Part 160 A111.front chk 0 3750 := Part.step q142 r143 (by decide +kernel)
end Karp.K11
