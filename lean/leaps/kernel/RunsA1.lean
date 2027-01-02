import RunsA0
/-! Completions of prefixes for width 11. Each part imports the previous one, so that they build one at a time. -/
set_option maxRecDepth 1000000
set_option Elab.async false
namespace Karp.K11
theorem s8_3 : upto (fun i => go (fld 160 A111.L8 i)) 24 102 = true := by decide +kernel
theorem r8 : runT 160 A111.front (six (skipG go A111.L8 126 A111.T8 A111.P8)) A111.t8 333 = true := by decide +kernel
theorem r9 : runT 160 A111.front (six go) A111.t9 334 = true := by decide +kernel
theorem s10_1 : upto (fun i => go (fld 160 A111.L10 i)) 67 0 = true := by decide +kernel
theorem s10_2 : upto (fun i => go (fld 160 A111.L10 i)) 47 67 = true := by decide +kernel
theorem s10_3 : upto (fun i => go (fld 160 A111.L10 i)) 52 114 = true := by decide +kernel
theorem s10_4 : upto (fun i => go (fld 160 A111.L10 i)) 43 166 = true := by decide +kernel
theorem s10_5 : upto (fun i => go (fld 160 A111.L10 i)) 33 209 = true := by decide +kernel
theorem s10_6 : upto (fun i => go (fld 160 A111.L10 i)) 44 242 = true := by decide +kernel
theorem s10_7 : upto (fun i => go (fld 160 A111.L10 i)) 54 286 = true := by decide +kernel
theorem s10_8 : upto (fun i => go (fld 160 A111.L10 i)) 68 340 = true := by decide +kernel
theorem s10_9 : upto (fun i => go (fld 160 A111.L10 i)) 73 408 = true := by decide +kernel
theorem s10_10 : upto (fun i => go (fld 160 A111.L10 i)) 50 481 = true := by decide +kernel
theorem s10_11 : upto (fun i => go (fld 160 A111.L10 i)) 83 531 = true := by decide +kernel
theorem r10 : runT 160 A111.front (six (skipG go A111.L10 614 A111.T10 A111.P10)) A111.t10 379 = true := by decide +kernel
theorem s11_1 : upto (fun i => go (fld 160 A111.L11 i)) 3 0 = true := by decide +kernel
theorem up8 : Part 160 A111.front (Fine six go) 0 334 := Part.split up7 (((Goes.nil.step s8_1).step s8_2).step s8_3) r8 (by decide +kernel)
theorem up9 : Part 160 A111.front (Fine six go) 0 379 := Part.step up8 r9 (by decide +kernel)
theorem up10 : Part 160 A111.front (Fine six go) 0 380 := Part.split up9 (((((((((((Goes.nil.step s10_1).step s10_2).step s10_3).step s10_4).step s10_5).step s10_6).step s10_7).step s10_8).step s10_9).step s10_10).step s10_11) r10 (by decide +kernel)
end Karp.K11
