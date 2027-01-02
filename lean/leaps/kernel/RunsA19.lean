import RunsA18
/-! Completions of prefixes for width 11. Each part imports the previous one, so that they build one at a time. -/
set_option maxRecDepth 1000000
set_option Elab.async false
namespace Karp.K11
theorem s148_3 : upto (fun i => go (fld 160 A111.L148 i)) 5 4 = true := by decide +kernel
theorem s148_4 : upto (fun i => go (fld 160 A111.L148 i)) 3 9 = true := by decide +kernel
theorem s148_5 : upto (fun i => go (fld 160 A111.L148 i)) 1 12 = true := by decide +kernel
theorem r148 : runT 160 A111.front (six (skipG go A111.L148 13 A111.T148 A111.P148)) A111.t148 2783 = true := by decide +kernel
theorem r149 : runT 160 A111.front (six go) A111.t149 2784 = true := by decide +kernel
theorem r150 : runT 160 A111.front (six go) A111.t150 2786 = true := by decide +kernel
theorem s151_1 : upto (fun i => go (fld 160 A111.L151 i)) 84 0 = true := by decide +kernel
theorem s151_2 : upto (fun i => go (fld 160 A111.L151 i)) 73 84 = true := by decide +kernel
theorem r151 : runT 160 A111.front (six (skipG go A111.L151 157 A111.T151 A111.P151)) A111.t151 2791 = true := by decide +kernel
theorem r152 : runT 160 A111.front (six go) A111.t152 2792 = true := by decide +kernel
theorem r153 : runT 160 A111.front (six go) A111.t153 2809 = true := by decide +kernel
theorem r154 : runT 160 A111.front (six go) A111.t154 2824 = true := by decide +kernel
theorem r155 : runT 160 A111.front (six go) A111.t155 2857 = true := by decide +kernel
theorem r156 : runT 160 A111.front (six go) A111.t156 2941 = true := by decide +kernel
theorem r157 : runT 160 A111.front (six go) A111.t157 2964 = true := by decide +kernel
theorem r158 : runT 160 A111.front (six go) A111.t158 3030 = true := by decide +kernel
theorem up148 : Part 160 A111.front (Fine six go) 0 2784 := Part.split up147 (((((Goes.nil.step s148_1).step s148_2).step s148_3).step s148_4).step s148_5) r148 (by decide +kernel)
theorem up149 : Part 160 A111.front (Fine six go) 0 2786 := Part.step up148 r149 (by decide +kernel)
theorem up150 : Part 160 A111.front (Fine six go) 0 2791 := Part.step up149 r150 (by decide +kernel)
theorem up151 : Part 160 A111.front (Fine six go) 0 2792 := Part.split up150 ((Goes.nil.step s151_1).step s151_2) r151 (by decide +kernel)
theorem up152 : Part 160 A111.front (Fine six go) 0 2809 := Part.step up151 r152 (by decide +kernel)
theorem up153 : Part 160 A111.front (Fine six go) 0 2824 := Part.step up152 r153 (by decide +kernel)
theorem up154 : Part 160 A111.front (Fine six go) 0 2857 := Part.step up153 r154 (by decide +kernel)
theorem up155 : Part 160 A111.front (Fine six go) 0 2941 := Part.step up154 r155 (by decide +kernel)
theorem up156 : Part 160 A111.front (Fine six go) 0 2964 := Part.step up155 r156 (by decide +kernel)
theorem up157 : Part 160 A111.front (Fine six go) 0 3030 := Part.step up156 r157 (by decide +kernel)
theorem up158 : Part 160 A111.front (Fine six go) 0 3079 := Part.step up157 r158 (by decide +kernel)
end Karp.K11
