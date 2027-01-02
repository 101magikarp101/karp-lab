import RunsA1
/-! Completions of prefixes for width 11. Each part imports the previous one, so that they build one at a time. -/
set_option maxRecDepth 1000000
set_option Elab.async false
namespace Karp.K11
theorem s11_11 : upto (fun i => go (fld 160 A111.L11 i)) 40 379 = true := by decide +kernel
theorem s11_12 : upto (fun i => go (fld 160 A111.L11 i)) 73 419 = true := by decide +kernel
theorem s11_13 : upto (fun i => go (fld 160 A111.L11 i)) 39 492 = true := by decide +kernel
theorem s11_14 : upto (fun i => go (fld 160 A111.L11 i)) 50 531 = true := by decide +kernel
theorem s11_15 : upto (fun i => go (fld 160 A111.L11 i)) 33 581 = true := by decide +kernel
theorem r11 : runT 160 A111.front (six (skipG go A111.L11 614 A111.T11 A111.P11)) A111.t11 379 = true := by decide +kernel
theorem s12_1 : upto (fun i => go (fld 160 A111.L12 i)) 2 0 = true := by decide +kernel
theorem s12_2 : upto (fun i => go (fld 160 A111.L12 i)) 3 2 = true := by decide +kernel
theorem s12_3 : upto (fun i => go (fld 160 A111.L12 i)) 1 5 = true := by decide +kernel
theorem s12_4 : upto (fun i => go (fld 160 A111.L12 i)) 1 6 = true := by decide +kernel
theorem s12_5 : upto (fun i => go (fld 160 A111.L12 i)) 2 7 = true := by decide +kernel
theorem s12_6 : upto (fun i => go (fld 160 A111.L12 i)) 5 9 = true := by decide +kernel
theorem s12_7 : upto (fun i => go (fld 160 A111.L12 i)) 1 14 = true := by decide +kernel
theorem s12_8 : upto (fun i => go (fld 160 A111.L12 i)) 4 15 = true := by decide +kernel
theorem s12_9 : upto (fun i => go (fld 160 A111.L12 i)) 5 19 = true := by decide +kernel
theorem s12_10 : upto (fun i => go (fld 160 A111.L12 i)) 4 24 = true := by decide +kernel
theorem up11 : Part 160 A111.front (Fine six go) 0 380 := Part.split up10 (((((((((((((((Goes.nil.step s11_1).step s11_2).step s11_3).step s11_4).step s11_5).step s11_6).step s11_7).step s11_8).step s11_9).step s11_10).step s11_11).step s11_12).step s11_13).step s11_14).step s11_15) r11 (by decide +kernel)
end Karp.K11
