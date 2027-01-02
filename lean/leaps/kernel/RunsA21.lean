import RunsA20
/-! Completions of prefixes for width 11. Each part imports the previous one, so that they build one at a time. -/
set_option maxRecDepth 1000000
set_option Elab.async false
namespace Karp.K11
theorem r169 : runT 160 A111.front (six (skipG go A111.L169 66 A111.T169 A111.P169)) A111.t169 3478 = true := by decide +kernel
theorem r170 : runT 160 A111.front (six go) A111.t170 3479 = true := by decide +kernel
theorem r171 : runT 160 A111.front (six go) A111.t171 3539 = true := by decide +kernel
theorem s172_1 : upto (fun i => go (fld 160 A111.L172 i)) 20 0 = true := by decide +kernel
theorem s172_2 : upto (fun i => go (fld 160 A111.L172 i)) 28 20 = true := by decide +kernel
theorem r172 : runT 160 A111.front (six (skipG go A111.L172 48 A111.T172 A111.P172)) A111.t172 3544 = true := by decide +kernel
theorem r173 : runT 160 A111.front (six go) A111.t173 3545 = true := by decide +kernel
theorem r174 : runT 160 A111.front (six go) A111.t174 3553 = true := by decide +kernel
theorem r175 : runT 160 A111.front (six go) A111.t175 3660 = true := by decide +kernel
theorem s176_1 : upto (fun i => go (fld 160 A111.L176 i)) 19 0 = true := by decide +kernel
theorem s176_2 : upto (fun i => go (fld 160 A111.L176 i)) 23 19 = true := by decide +kernel
theorem s176_3 : upto (fun i => go (fld 160 A111.L176 i)) 44 42 = true := by decide +kernel
theorem s176_4 : upto (fun i => go (fld 160 A111.L176 i)) 24 86 = true := by decide +kernel
theorem s176_5 : upto (fun i => go (fld 160 A111.L176 i)) 6 110 = true := by decide +kernel
theorem r176 : runT 160 A111.front (six (skipG go A111.L176 116 A111.T176 A111.P176)) A111.t176 3698 = true := by decide +kernel
theorem r177 : runT 160 A111.front (six go) A111.t177 3699 = true := by decide +kernel
theorem up169 : Part 160 A111.front (Fine six go) 0 3479 := Part.split up168 ((Goes.nil.step s169_1).step s169_2) r169 (by decide +kernel)
theorem up170 : Part 160 A111.front (Fine six go) 0 3539 := Part.step up169 r170 (by decide +kernel)
theorem up171 : Part 160 A111.front (Fine six go) 0 3544 := Part.step up170 r171 (by decide +kernel)
theorem up172 : Part 160 A111.front (Fine six go) 0 3545 := Part.split up171 ((Goes.nil.step s172_1).step s172_2) r172 (by decide +kernel)
theorem up173 : Part 160 A111.front (Fine six go) 0 3553 := Part.step up172 r173 (by decide +kernel)
theorem up174 : Part 160 A111.front (Fine six go) 0 3660 := Part.step up173 r174 (by decide +kernel)
theorem up175 : Part 160 A111.front (Fine six go) 0 3698 := Part.step up174 r175 (by decide +kernel)
theorem up176 : Part 160 A111.front (Fine six go) 0 3699 := Part.split up175 (((((Goes.nil.step s176_1).step s176_2).step s176_3).step s176_4).step s176_5) r176 (by decide +kernel)
theorem up177 : Part 160 A111.front (Fine six go) 0 3703 := Part.step up176 r177 (by decide +kernel)
end Karp.K11
