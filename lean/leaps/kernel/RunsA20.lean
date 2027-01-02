import RunsA19
/-! Completions of prefixes for width 11. Each part imports the previous one, so that they build one at a time. -/
set_option maxRecDepth 1000000
set_option Elab.async false
namespace Karp.K11
theorem r159 : runT 160 A111.front (six go) A111.t159 3079 = true := by decide +kernel
theorem r160 : runT 160 A111.front (six go) A111.t160 3123 = true := by decide +kernel
theorem r161 : runT 160 A111.front (six go) A111.t161 3186 = true := by decide +kernel
theorem r162 : runT 160 A111.front (six go) A111.t162 3222 = true := by decide +kernel
theorem s163_1 : upto (fun i => go (fld 160 A111.L163 i)) 56 0 = true := by decide +kernel
theorem s163_2 : upto (fun i => go (fld 160 A111.L163 i)) 40 56 = true := by decide +kernel
theorem r163 : runT 160 A111.front (six (skipG go A111.L163 96 A111.T163 A111.P163)) A111.t163 3231 = true := by decide +kernel
theorem r164 : runT 160 A111.front (six go) A111.t164 3232 = true := by decide +kernel
theorem r165 : runT 160 A111.front (six go) A111.t165 3303 = true := by decide +kernel
theorem s166_1 : upto (fun i => go (fld 160 A111.L166 i)) 35 0 = true := by decide +kernel
theorem s166_2 : upto (fun i => go (fld 160 A111.L166 i)) 45 35 = true := by decide +kernel
theorem r166 : runT 160 A111.front (six (skipG go A111.L166 80 A111.T166 A111.P166)) A111.t166 3341 = true := by decide +kernel
theorem r167 : runT 160 A111.front (six go) A111.t167 3342 = true := by decide +kernel
theorem r168 : runT 160 A111.front (six go) A111.t168 3475 = true := by decide +kernel
theorem s169_1 : upto (fun i => go (fld 160 A111.L169 i)) 40 0 = true := by decide +kernel
theorem s169_2 : upto (fun i => go (fld 160 A111.L169 i)) 26 40 = true := by decide +kernel
theorem up159 : Part 160 A111.front (Fine six go) 0 3123 := Part.step up158 r159 (by decide +kernel)
theorem up160 : Part 160 A111.front (Fine six go) 0 3186 := Part.step up159 r160 (by decide +kernel)
theorem up161 : Part 160 A111.front (Fine six go) 0 3222 := Part.step up160 r161 (by decide +kernel)
theorem up162 : Part 160 A111.front (Fine six go) 0 3231 := Part.step up161 r162 (by decide +kernel)
theorem up163 : Part 160 A111.front (Fine six go) 0 3232 := Part.split up162 ((Goes.nil.step s163_1).step s163_2) r163 (by decide +kernel)
theorem up164 : Part 160 A111.front (Fine six go) 0 3303 := Part.step up163 r164 (by decide +kernel)
theorem up165 : Part 160 A111.front (Fine six go) 0 3341 := Part.step up164 r165 (by decide +kernel)
theorem up166 : Part 160 A111.front (Fine six go) 0 3342 := Part.split up165 ((Goes.nil.step s166_1).step s166_2) r166 (by decide +kernel)
theorem up167 : Part 160 A111.front (Fine six go) 0 3475 := Part.step up166 r167 (by decide +kernel)
theorem up168 : Part 160 A111.front (Fine six go) 0 3478 := Part.step up167 r168 (by decide +kernel)
end Karp.K11
