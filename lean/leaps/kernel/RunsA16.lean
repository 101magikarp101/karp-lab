import RunsA15
/-! Completions of prefixes for width 11. Each part imports the previous one, so that they build one at a time. -/
set_option maxRecDepth 1000000
set_option Elab.async false
namespace Karp.K11
theorem r130 : runT 160 A111.front (six (skipG go A111.L130 157 A111.T130 A111.P130)) A111.t130 2791 = true := by decide +kernel
theorem r131 : runT 160 A111.front (six go) A111.t131 2792 = true := by decide +kernel
theorem r132 : runT 160 A111.front (six go) A111.t132 2810 = true := by decide +kernel
theorem r133 : runT 160 A111.front (six go) A111.t133 2824 = true := by decide +kernel
theorem r134 : runT 160 A111.front (six go) A111.t134 2890 = true := by decide +kernel
theorem r135 : runT 160 A111.front (six go) A111.t135 2963 = true := by decide +kernel
theorem r136 : runT 160 A111.front (six go) A111.t136 3028 = true := by decide +kernel
theorem r137 : runT 160 A111.front (six go) A111.t137 3079 = true := by decide +kernel
theorem r138 : runT 160 A111.front (six go) A111.t138 3127 = true := by decide +kernel
theorem r139 : runT 160 A111.front (six go) A111.t139 3212 = true := by decide +kernel
theorem r140 : runT 160 A111.front (six go) A111.t140 3230 = true := by decide +kernel
theorem s141_1 : upto (fun i => go (fld 160 A111.L141 i)) 58 0 = true := by decide +kernel
theorem s141_2 : upto (fun i => go (fld 160 A111.L141 i)) 38 58 = true := by decide +kernel
theorem r141 : runT 160 A111.front (six (skipG go A111.L141 96 A111.T141 A111.P141)) A111.t141 3231 = true := by decide +kernel
theorem r142 : runT 160 A111.front (six go) A111.t142 3232 = true := by decide +kernel
theorem r143 : runT 160 A111.front (six go) A111.t143 3303 = true := by decide +kernel
theorem up130 : Part 160 A111.front (Fine six go) 0 2792 := Part.split up129 ((Goes.nil.step s130_1).step s130_2) r130 (by decide +kernel)
theorem up131 : Part 160 A111.front (Fine six go) 0 2810 := Part.step up130 r131 (by decide +kernel)
theorem up132 : Part 160 A111.front (Fine six go) 0 2824 := Part.step up131 r132 (by decide +kernel)
theorem up133 : Part 160 A111.front (Fine six go) 0 2890 := Part.step up132 r133 (by decide +kernel)
theorem up134 : Part 160 A111.front (Fine six go) 0 2963 := Part.step up133 r134 (by decide +kernel)
theorem up135 : Part 160 A111.front (Fine six go) 0 3028 := Part.step up134 r135 (by decide +kernel)
theorem up136 : Part 160 A111.front (Fine six go) 0 3079 := Part.step up135 r136 (by decide +kernel)
theorem up137 : Part 160 A111.front (Fine six go) 0 3127 := Part.step up136 r137 (by decide +kernel)
theorem up138 : Part 160 A111.front (Fine six go) 0 3212 := Part.step up137 r138 (by decide +kernel)
theorem up139 : Part 160 A111.front (Fine six go) 0 3230 := Part.step up138 r139 (by decide +kernel)
theorem up140 : Part 160 A111.front (Fine six go) 0 3231 := Part.step up139 r140 (by decide +kernel)
theorem up141 : Part 160 A111.front (Fine six go) 0 3232 := Part.split up140 ((Goes.nil.step s141_1).step s141_2) r141 (by decide +kernel)
theorem up142 : Part 160 A111.front (Fine six go) 0 3303 := Part.step up141 r142 (by decide +kernel)
theorem up143 : Part 160 A111.front (Fine six go) 0 3341 := Part.step up142 r143 (by decide +kernel)
end Karp.K11
