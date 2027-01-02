import RunsA17
/-! Completions of prefixes for width 11. Each part imports the previous one, so that they build one at a time. -/
set_option maxRecDepth 1000000
set_option Elab.async false
namespace Karp.K11
theorem s147_7 : upto (fun i => go (fld 160 A111.L147 i)) 42 213 = true := by decide +kernel
theorem s147_8 : upto (fun i => go (fld 160 A111.L147 i)) 48 255 = true := by decide +kernel
theorem s147_9 : upto (fun i => go (fld 160 A111.L147 i)) 36 303 = true := by decide +kernel
theorem s147_10 : upto (fun i => go (fld 160 A111.L147 i)) 29 339 = true := by decide +kernel
theorem s147_11 : upto (fun i => go (fld 160 A111.L147 i)) 48 368 = true := by decide +kernel
theorem s147_12 : upto (fun i => go (fld 160 A111.L147 i)) 51 416 = true := by decide +kernel
theorem s147_13 : upto (fun i => go (fld 160 A111.L147 i)) 39 467 = true := by decide +kernel
theorem s147_14 : upto (fun i => go (fld 160 A111.L147 i)) 63 506 = true := by decide +kernel
theorem s147_15 : upto (fun i => go (fld 160 A111.L147 i)) 50 569 = true := by decide +kernel
theorem s147_16 : upto (fun i => go (fld 160 A111.L147 i)) 56 619 = true := by decide +kernel
theorem s147_17 : upto (fun i => go (fld 160 A111.L147 i)) 71 675 = true := by decide +kernel
theorem s147_18 : upto (fun i => go (fld 160 A111.L147 i)) 52 746 = true := by decide +kernel
theorem s147_19 : upto (fun i => go (fld 160 A111.L147 i)) 4 798 = true := by decide +kernel
theorem r147 : runT 160 A111.front (six (skipG go A111.L147 802 A111.T147 A111.P147)) A111.t147 2782 = true := by decide +kernel
theorem s148_1 : upto (fun i => go (fld 160 A111.L148 i)) 2 0 = true := by decide +kernel
theorem s148_2 : upto (fun i => go (fld 160 A111.L148 i)) 2 2 = true := by decide +kernel
theorem up147 : Part 160 A111.front (Fine six go) 0 2783 := Part.split up146 (((((((((((((((((((Goes.nil.step s147_1).step s147_2).step s147_3).step s147_4).step s147_5).step s147_6).step s147_7).step s147_8).step s147_9).step s147_10).step s147_11).step s147_12).step s147_13).step s147_14).step s147_15).step s147_16).step s147_17).step s147_18).step s147_19) r147 (by decide +kernel)
end Karp.K11
