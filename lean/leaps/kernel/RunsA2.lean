import RunsA1
/-! Completions of prefixes for width 11. Each part imports the previous one, so that they build one at a time. -/
set_option maxRecDepth 1000000
set_option Elab.async false
namespace Karp.K11
theorem s11_2 : upto (fun i => go (fld 160 A111.L11 i)) 3 3 = true := by decide +kernel
theorem s11_3 : upto (fun i => go (fld 160 A111.L11 i)) 3 6 = true := by decide +kernel
theorem s11_4 : upto (fun i => go (fld 160 A111.L11 i)) 5 9 = true := by decide +kernel
theorem s11_5 : upto (fun i => go (fld 160 A111.L11 i)) 3 14 = true := by decide +kernel
theorem s11_6 : upto (fun i => go (fld 160 A111.L11 i)) 9 17 = true := by decide +kernel
theorem s11_7 : upto (fun i => go (fld 160 A111.L11 i)) 9 26 = true := by decide +kernel
theorem s11_8 : upto (fun i => go (fld 160 A111.L11 i)) 14 35 = true := by decide +kernel
theorem s11_9 : upto (fun i => go (fld 160 A111.L11 i)) 5 49 = true := by decide +kernel
theorem r11 : runT 160 A111.front (six (skipG go A111.L11 54 A111.T11 A111.P11)) A111.t11 380 = true := by decide +kernel
theorem r12 : runT 160 A111.front (six go) A111.t12 381 = true := by decide +kernel
theorem s13_1 : upto (fun i => go (fld 160 A111.L13 i)) 45 0 = true := by decide +kernel
theorem s13_2 : upto (fun i => go (fld 160 A111.L13 i)) 58 45 = true := by decide +kernel
theorem s13_3 : upto (fun i => go (fld 160 A111.L13 i)) 44 103 = true := by decide +kernel
theorem s13_4 : upto (fun i => go (fld 160 A111.L13 i)) 35 147 = true := by decide +kernel
theorem s13_5 : upto (fun i => go (fld 160 A111.L13 i)) 74 182 = true := by decide +kernel
theorem r13 : runT 160 A111.front (six (skipG go A111.L13 256 A111.T13 A111.P13)) A111.t13 382 = true := by decide +kernel
theorem up11 : Part 160 A111.front (Fine six go) 0 381 := Part.split up10 (((((((((Goes.nil.step s11_1).step s11_2).step s11_3).step s11_4).step s11_5).step s11_6).step s11_7).step s11_8).step s11_9) r11 (by decide +kernel)
theorem up12 : Part 160 A111.front (Fine six go) 0 382 := Part.step up11 r12 (by decide +kernel)
theorem up13 : Part 160 A111.front (Fine six go) 0 383 := Part.split up12 (((((Goes.nil.step s13_1).step s13_2).step s13_3).step s13_4).step s13_5) r13 (by decide +kernel)
end Karp.K11
