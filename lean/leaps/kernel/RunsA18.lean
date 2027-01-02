import RunsA17
/-! Completions of prefixes for width 11. Each part imports the previous one, so that they build one at a time. -/
set_option maxRecDepth 1000000
set_option Elab.async false
namespace Karp.K11
theorem s153_3 : upto (fun i => go (fld 160 A111.L153 i)) 43 67 = true := by decide +kernel
theorem s153_4 : upto (fun i => go (fld 160 A111.L153 i)) 6 110 = true := by decide +kernel
theorem r153 : runT 160 A111.front (six (skipG go A111.L153 116 A111.T153 A111.P153)) A111.t153 3698 = true := by decide +kernel
theorem r154 : runT 160 A111.front (six go) A111.t154 3699 = true := by decide +kernel
theorem s155_1 : upto (fun i => go (fld 160 A111.L155 i)) 55 0 = true := by decide +kernel
theorem s155_2 : upto (fun i => go (fld 160 A111.L155 i)) 12 55 = true := by decide +kernel
theorem r155 : runT 160 A111.front (six (skipG go A111.L155 67 A111.T155 A111.P155)) A111.t155 3703 = true := by decide +kernel
theorem r156 : runT 160 A111.front (six go) A111.t156 3704 = true := by decide +kernel
theorem r157 : runT 160 A111.front (six go) A111.t157 3732 = true := by decide +kernel
theorem r158 : runT 160 A111.front (six go) A111.t158 3736 = true := by decide +kernel
theorem r159 : runT 160 A111.front (six go) A111.t159 3737 = true := by decide +kernel
theorem r160 : runT 160 A111.front (six go) A111.t160 3763 = true := by decide +kernel
theorem r161 : runT 160 A111.front (six go) A111.t161 3780 = true := by decide +kernel
theorem r162 : runT 160 A111.front (six go) A111.t162 3900 = true := by decide +kernel
theorem r163 : runT 160 A111.front (six go) A111.t163 3966 = true := by decide +kernel
theorem r164 : runT 160 A111.front (six go) A111.t164 4066 = true := by decide +kernel
theorem up153 : Part 160 A111.front (Fine six go) 0 3699 := Part.split up152 ((((Goes.nil.step s153_1).step s153_2).step s153_3).step s153_4) r153 (by decide +kernel)
theorem up154 : Part 160 A111.front (Fine six go) 0 3703 := Part.step up153 r154 (by decide +kernel)
theorem up155 : Part 160 A111.front (Fine six go) 0 3704 := Part.split up154 ((Goes.nil.step s155_1).step s155_2) r155 (by decide +kernel)
theorem up156 : Part 160 A111.front (Fine six go) 0 3732 := Part.step up155 r156 (by decide +kernel)
theorem up157 : Part 160 A111.front (Fine six go) 0 3736 := Part.step up156 r157 (by decide +kernel)
theorem up158 : Part 160 A111.front (Fine six go) 0 3737 := Part.step up157 r158 (by decide +kernel)
theorem up159 : Part 160 A111.front (Fine six go) 0 3763 := Part.step up158 r159 (by decide +kernel)
theorem up160 : Part 160 A111.front (Fine six go) 0 3780 := Part.step up159 r160 (by decide +kernel)
theorem up161 : Part 160 A111.front (Fine six go) 0 3900 := Part.step up160 r161 (by decide +kernel)
theorem up162 : Part 160 A111.front (Fine six go) 0 3966 := Part.step up161 r162 (by decide +kernel)
theorem up163 : Part 160 A111.front (Fine six go) 0 4066 := Part.step up162 r163 (by decide +kernel)
theorem up164 : Part 160 A111.front (Fine six go) 0 4146 := Part.step up163 r164 (by decide +kernel)
end Karp.K11
