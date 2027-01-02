import RunsA6
/-! Completions of prefixes for width 11. Each part imports the previous one, so that they build one at a time. -/
set_option maxRecDepth 1000000
set_option Elab.async false
namespace Karp.K11
theorem s51_1 : upto (fun i => go (fld 160 A111.L51 i)) 22 0 = true := by decide +kernel
theorem s51_2 : upto (fun i => go (fld 160 A111.L51 i)) 45 22 = true := by decide +kernel
theorem s51_3 : upto (fun i => go (fld 160 A111.L51 i)) 58 67 = true := by decide +kernel
theorem s51_4 : upto (fun i => go (fld 160 A111.L51 i)) 40 125 = true := by decide +kernel
theorem s51_5 : upto (fun i => go (fld 160 A111.L51 i)) 46 165 = true := by decide +kernel
theorem r51 : runT 160 A111.front (six (skipG go A111.L51 211 A111.T51 A111.P51)) A111.t51 1599 = true := by decide +kernel
theorem r52 : runT 160 A111.front (six go) A111.t52 1600 = true := by decide +kernel
theorem r53 : runT 160 A111.front (six go) A111.t53 1602 = true := by decide +kernel
theorem r54 : runT 160 A111.front (six go) A111.t54 1604 = true := by decide +kernel
theorem r55 : runT 160 A111.front (six go) A111.t55 1605 = true := by decide +kernel
theorem s56_1 : upto (fun i => go (fld 160 A111.L56 i)) 28 0 = true := by decide +kernel
theorem s56_2 : upto (fun i => go (fld 160 A111.L56 i)) 67 28 = true := by decide +kernel
theorem r56 : runT 160 A111.front (six (skipG go A111.L56 95 A111.T56 A111.P56)) A111.t56 1611 = true := by decide +kernel
theorem r57 : runT 160 A111.front (six go) A111.t57 1612 = true := by decide +kernel
theorem r58 : runT 160 A111.front (six go) A111.t58 1614 = true := by decide +kernel
theorem s59_1 : upto (fun i => go (fld 160 A111.L59 i)) 48 0 = true := by decide +kernel
theorem up51 : Part 160 A111.front (Fine six go) 0 1600 := Part.split up50 (((((Goes.nil.step s51_1).step s51_2).step s51_3).step s51_4).step s51_5) r51 (by decide +kernel)
theorem up52 : Part 160 A111.front (Fine six go) 0 1602 := Part.step up51 r52 (by decide +kernel)
theorem up53 : Part 160 A111.front (Fine six go) 0 1604 := Part.step up52 r53 (by decide +kernel)
theorem up54 : Part 160 A111.front (Fine six go) 0 1605 := Part.step up53 r54 (by decide +kernel)
theorem up55 : Part 160 A111.front (Fine six go) 0 1611 := Part.step up54 r55 (by decide +kernel)
theorem up56 : Part 160 A111.front (Fine six go) 0 1612 := Part.split up55 ((Goes.nil.step s56_1).step s56_2) r56 (by decide +kernel)
theorem up57 : Part 160 A111.front (Fine six go) 0 1614 := Part.step up56 r57 (by decide +kernel)
theorem up58 : Part 160 A111.front (Fine six go) 0 1616 := Part.step up57 r58 (by decide +kernel)
end Karp.K11
