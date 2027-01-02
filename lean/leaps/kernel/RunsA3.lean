import RunsA2
/-! Completions of prefixes for width 11. Each part imports the previous one, so that they build one at a time. -/
set_option maxRecDepth 1000000
set_option Elab.async false
namespace Karp.K11
theorem s12_11 : upto (fun i => go (fld 160 A111.L12 i)) 6 28 = true := by decide +kernel
theorem s12_12 : upto (fun i => go (fld 160 A111.L12 i)) 2 34 = true := by decide +kernel
theorem s12_13 : upto (fun i => go (fld 160 A111.L12 i)) 13 36 = true := by decide +kernel
theorem s12_14 : upto (fun i => go (fld 160 A111.L12 i)) 3 49 = true := by decide +kernel
theorem s12_15 : upto (fun i => go (fld 160 A111.L12 i)) 2 52 = true := by decide +kernel
theorem r12 : runT 160 A111.front (six (skipG go A111.L12 54 A111.T12 A111.P12)) A111.t12 380 = true := by decide +kernel
theorem r13 : runT 160 A111.front (six go) A111.t13 381 = true := by decide +kernel
theorem s14_1 : upto (fun i => go (fld 160 A111.L14 i)) 35 0 = true := by decide +kernel
theorem s14_2 : upto (fun i => go (fld 160 A111.L14 i)) 41 35 = true := by decide +kernel
theorem s14_3 : upto (fun i => go (fld 160 A111.L14 i)) 42 76 = true := by decide +kernel
theorem s14_4 : upto (fun i => go (fld 160 A111.L14 i)) 29 118 = true := by decide +kernel
theorem s14_5 : upto (fun i => go (fld 160 A111.L14 i)) 33 147 = true := by decide +kernel
theorem s14_6 : upto (fun i => go (fld 160 A111.L14 i)) 39 180 = true := by decide +kernel
theorem s14_7 : upto (fun i => go (fld 160 A111.L14 i)) 37 219 = true := by decide +kernel
theorem r14 : runT 160 A111.front (six (skipG go A111.L14 256 A111.T14 A111.P14)) A111.t14 382 = true := by decide +kernel
theorem r15 : runT 160 A111.front (six go) A111.t15 383 = true := by decide +kernel
theorem up12 : Part 160 A111.front (Fine six go) 0 381 := Part.split up11 (((((((((((((((Goes.nil.step s12_1).step s12_2).step s12_3).step s12_4).step s12_5).step s12_6).step s12_7).step s12_8).step s12_9).step s12_10).step s12_11).step s12_12).step s12_13).step s12_14).step s12_15) r12 (by decide +kernel)
theorem up13 : Part 160 A111.front (Fine six go) 0 382 := Part.step up12 r13 (by decide +kernel)
theorem up14 : Part 160 A111.front (Fine six go) 0 383 := Part.split up13 (((((((Goes.nil.step s14_1).step s14_2).step s14_3).step s14_4).step s14_5).step s14_6).step s14_7) r14 (by decide +kernel)
theorem up15 : Part 160 A111.front (Fine six go) 0 385 := Part.step up14 r15 (by decide +kernel)
end Karp.K11
