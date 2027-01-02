import RunsA21
/-! Completions of prefixes for width 11. Each part imports the previous one, so that they build one at a time. -/
set_option maxRecDepth 1000000
set_option Elab.async false
namespace Karp.K11
theorem s178_1 : upto (fun i => go (fld 160 A111.L178 i)) 25 0 = true := by decide +kernel
theorem s178_2 : upto (fun i => go (fld 160 A111.L178 i)) 42 25 = true := by decide +kernel
theorem r178 : runT 160 A111.front (six (skipG go A111.L178 67 A111.T178 A111.P178)) A111.t178 3703 = true := by decide +kernel
theorem r179 : runT 160 A111.front (six go) A111.t179 3704 = true := by decide +kernel
theorem s180_1 : upto (fun i => go (fld 160 A111.L180 i)) 34 0 = true := by decide +kernel
theorem s180_2 : upto (fun i => go (fld 160 A111.L180 i)) 9 34 = true := by decide +kernel
theorem r180 : runT 160 A111.front (six (skipG go A111.L180 43 A111.T180 A111.P180)) A111.t180 3732 = true := by decide +kernel
theorem r181 : runT 160 A111.front (six go) A111.t181 3733 = true := by decide +kernel
theorem r182 : runT 160 A111.front (six go) A111.t182 3736 = true := by decide +kernel
theorem r183 : runT 160 A111.front (six go) A111.t183 3737 = true := by decide +kernel
theorem r184 : runT 160 A111.front (six go) A111.t184 3753 = true := by decide +kernel
theorem r185 : runT 160 A111.front (six go) A111.t185 3763 = true := by decide +kernel
theorem r186 : runT 160 A111.front (six go) A111.t186 3776 = true := by decide +kernel
theorem r187 : runT 160 A111.front (six go) A111.t187 3818 = true := by decide +kernel
theorem r188 : runT 160 A111.front (six go) A111.t188 3900 = true := by decide +kernel
theorem r189 : runT 160 A111.front (six go) A111.t189 3937 = true := by decide +kernel
theorem up178 : Part 160 A111.front (Fine six go) 0 3704 := Part.split up177 ((Goes.nil.step s178_1).step s178_2) r178 (by decide +kernel)
theorem up179 : Part 160 A111.front (Fine six go) 0 3732 := Part.step up178 r179 (by decide +kernel)
theorem up180 : Part 160 A111.front (Fine six go) 0 3733 := Part.split up179 ((Goes.nil.step s180_1).step s180_2) r180 (by decide +kernel)
theorem up181 : Part 160 A111.front (Fine six go) 0 3736 := Part.step up180 r181 (by decide +kernel)
theorem up182 : Part 160 A111.front (Fine six go) 0 3737 := Part.step up181 r182 (by decide +kernel)
theorem up183 : Part 160 A111.front (Fine six go) 0 3753 := Part.step up182 r183 (by decide +kernel)
theorem up184 : Part 160 A111.front (Fine six go) 0 3763 := Part.step up183 r184 (by decide +kernel)
theorem up185 : Part 160 A111.front (Fine six go) 0 3776 := Part.step up184 r185 (by decide +kernel)
theorem up186 : Part 160 A111.front (Fine six go) 0 3818 := Part.step up185 r186 (by decide +kernel)
theorem up187 : Part 160 A111.front (Fine six go) 0 3900 := Part.step up186 r187 (by decide +kernel)
theorem up188 : Part 160 A111.front (Fine six go) 0 3937 := Part.step up187 r188 (by decide +kernel)
theorem up189 : Part 160 A111.front (Fine six go) 0 4028 := Part.step up188 r189 (by decide +kernel)
end Karp.K11
