import RunsA0
/-! Completions of prefixes for width 11. Each part imports the previous one, so that they build one at a time. -/
set_option maxRecDepth 1000000
set_option Elab.async false
namespace Karp.K11
theorem r8 : runT 160 A111.front (six go) A111.t8 330 = true := by decide +kernel
theorem s9_1 : upto (fun i => go (fld 160 A111.L9 i)) 29 0 = true := by decide +kernel
theorem s9_2 : upto (fun i => go (fld 160 A111.L9 i)) 50 29 = true := by decide +kernel
theorem s9_3 : upto (fun i => go (fld 160 A111.L9 i)) 47 79 = true := by decide +kernel
theorem r9 : runT 160 A111.front (six (skipG go A111.L9 126 A111.T9 A111.P9)) A111.t9 333 = true := by decide +kernel
theorem r10 : runT 160 A111.front (six go) A111.t10 334 = true := by decide +kernel
theorem s11_1 : upto (fun i => go (fld 160 A111.L11 i)) 54 0 = true := by decide +kernel
theorem s11_2 : upto (fun i => go (fld 160 A111.L11 i)) 30 54 = true := by decide +kernel
theorem s11_3 : upto (fun i => go (fld 160 A111.L11 i)) 46 84 = true := by decide +kernel
theorem s11_4 : upto (fun i => go (fld 160 A111.L11 i)) 36 130 = true := by decide +kernel
theorem s11_5 : upto (fun i => go (fld 160 A111.L11 i)) 29 166 = true := by decide +kernel
theorem s11_6 : upto (fun i => go (fld 160 A111.L11 i)) 29 195 = true := by decide +kernel
theorem s11_7 : upto (fun i => go (fld 160 A111.L11 i)) 31 224 = true := by decide +kernel
theorem s11_8 : upto (fun i => go (fld 160 A111.L11 i)) 41 255 = true := by decide +kernel
theorem s11_9 : upto (fun i => go (fld 160 A111.L11 i)) 31 296 = true := by decide +kernel
theorem s11_10 : upto (fun i => go (fld 160 A111.L11 i)) 52 327 = true := by decide +kernel
theorem up8 : Part 160 A111.front (Fine six go) 0 333 := Part.step up7 r8 (by decide +kernel)
theorem up9 : Part 160 A111.front (Fine six go) 0 334 := Part.split up8 (((Goes.nil.step s9_1).step s9_2).step s9_3) r9 (by decide +kernel)
theorem up10 : Part 160 A111.front (Fine six go) 0 379 := Part.step up9 r10 (by decide +kernel)
end Karp.K11
