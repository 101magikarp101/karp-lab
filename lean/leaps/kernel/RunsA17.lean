import RunsA16
/-! Completions of prefixes for width 11. Each part imports the previous one, so that they build one at a time. -/
set_option maxRecDepth 1000000
set_option Elab.async false
namespace Karp.K11
theorem r139 : runT 160 A111.front (six go) A111.t139 2616 = true := by decide +kernel
theorem r140 : runT 160 A111.front (six go) A111.t140 2625 = true := by decide +kernel
theorem r141 : runT 160 A111.front (six go) A111.t141 2658 = true := by decide +kernel
theorem r142 : runT 160 A111.front (six go) A111.t142 2706 = true := by decide +kernel
theorem r143 : runT 160 A111.front (six go) A111.t143 2717 = true := by decide +kernel
theorem s144_1 : upto (fun i => go (fld 160 A111.L144 i)) 23 0 = true := by decide +kernel
theorem s144_2 : upto (fun i => go (fld 160 A111.L144 i)) 55 23 = true := by decide +kernel
theorem r144 : runT 160 A111.front (six (skipG go A111.L144 78 A111.T144 A111.P144)) A111.t144 2746 = true := by decide +kernel
theorem r145 : runT 160 A111.front (six go) A111.t145 2747 = true := by decide +kernel
theorem r146 : runT 160 A111.front (six go) A111.t146 2760 = true := by decide +kernel
theorem s147_1 : upto (fun i => go (fld 160 A111.L147 i)) 36 0 = true := by decide +kernel
theorem s147_2 : upto (fun i => go (fld 160 A111.L147 i)) 23 36 = true := by decide +kernel
theorem s147_3 : upto (fun i => go (fld 160 A111.L147 i)) 48 59 = true := by decide +kernel
theorem s147_4 : upto (fun i => go (fld 160 A111.L147 i)) 30 107 = true := by decide +kernel
theorem s147_5 : upto (fun i => go (fld 160 A111.L147 i)) 46 137 = true := by decide +kernel
theorem s147_6 : upto (fun i => go (fld 160 A111.L147 i)) 30 183 = true := by decide +kernel
theorem up139 : Part 160 A111.front (Fine six go) 0 2625 := Part.step up138 r139 (by decide +kernel)
theorem up140 : Part 160 A111.front (Fine six go) 0 2658 := Part.step up139 r140 (by decide +kernel)
theorem up141 : Part 160 A111.front (Fine six go) 0 2706 := Part.step up140 r141 (by decide +kernel)
theorem up142 : Part 160 A111.front (Fine six go) 0 2717 := Part.step up141 r142 (by decide +kernel)
theorem up143 : Part 160 A111.front (Fine six go) 0 2746 := Part.step up142 r143 (by decide +kernel)
theorem up144 : Part 160 A111.front (Fine six go) 0 2747 := Part.split up143 ((Goes.nil.step s144_1).step s144_2) r144 (by decide +kernel)
theorem up145 : Part 160 A111.front (Fine six go) 0 2760 := Part.step up144 r145 (by decide +kernel)
theorem up146 : Part 160 A111.front (Fine six go) 0 2782 := Part.step up145 r146 (by decide +kernel)
end Karp.K11
