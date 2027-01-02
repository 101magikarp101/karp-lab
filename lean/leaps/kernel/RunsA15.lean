import RunsA14
/-! Completions of prefixes for width 11. Each part imports the previous one, so that they build one at a time. -/
set_option maxRecDepth 1000000
set_option Elab.async false
namespace Karp.K11
theorem s126_9 : upto (fun i => go (fld 160 A111.L126 i)) 81 411 = true := by decide +kernel
theorem s126_10 : upto (fun i => go (fld 160 A111.L126 i)) 56 492 = true := by decide +kernel
theorem s126_11 : upto (fun i => go (fld 160 A111.L126 i)) 75 548 = true := by decide +kernel
theorem s126_12 : upto (fun i => go (fld 160 A111.L126 i)) 101 623 = true := by decide +kernel
theorem s126_13 : upto (fun i => go (fld 160 A111.L126 i)) 73 724 = true := by decide +kernel
theorem s126_14 : upto (fun i => go (fld 160 A111.L126 i)) 5 797 = true := by decide +kernel
theorem r126 : runT 160 A111.front (six (skipG go A111.L126 802 A111.T126 A111.P126)) A111.t126 2782 = true := by decide +kernel
theorem s127_1 : upto (fun i => go (fld 160 A111.L127 i)) 2 0 = true := by decide +kernel
theorem s127_2 : upto (fun i => go (fld 160 A111.L127 i)) 6 2 = true := by decide +kernel
theorem s127_3 : upto (fun i => go (fld 160 A111.L127 i)) 4 8 = true := by decide +kernel
theorem s127_4 : upto (fun i => go (fld 160 A111.L127 i)) 1 12 = true := by decide +kernel
theorem r127 : runT 160 A111.front (six (skipG go A111.L127 13 A111.T127 A111.P127)) A111.t127 2783 = true := by decide +kernel
theorem r128 : runT 160 A111.front (six go) A111.t128 2784 = true := by decide +kernel
theorem r129 : runT 160 A111.front (six go) A111.t129 2786 = true := by decide +kernel
theorem s130_1 : upto (fun i => go (fld 160 A111.L130 i)) 86 0 = true := by decide +kernel
theorem s130_2 : upto (fun i => go (fld 160 A111.L130 i)) 71 86 = true := by decide +kernel
theorem up126 : Part 160 A111.front (Fine six go) 0 2783 := Part.split up125 ((((((((((((((Goes.nil.step s126_1).step s126_2).step s126_3).step s126_4).step s126_5).step s126_6).step s126_7).step s126_8).step s126_9).step s126_10).step s126_11).step s126_12).step s126_13).step s126_14) r126 (by decide +kernel)
theorem up127 : Part 160 A111.front (Fine six go) 0 2784 := Part.split up126 ((((Goes.nil.step s127_1).step s127_2).step s127_3).step s127_4) r127 (by decide +kernel)
theorem up128 : Part 160 A111.front (Fine six go) 0 2786 := Part.step up127 r128 (by decide +kernel)
theorem up129 : Part 160 A111.front (Fine six go) 0 2791 := Part.step up128 r129 (by decide +kernel)
end Karp.K11
