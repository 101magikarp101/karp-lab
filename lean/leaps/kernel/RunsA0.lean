import SixFacts
import Six111
/-! Completions of prefixes for width 11. Each part imports the previous one, so that they build one at a time. -/
set_option maxRecDepth 1000000
set_option Elab.async false
namespace Karp.K11
theorem r0 : runT 160 A111.front (six go) A111.t0 0 = true := by decide +kernel
theorem s1_1 : upto (fun i => go (fld 160 A111.L1 i)) 69 0 = true := by decide +kernel
theorem s1_2 : upto (fun i => go (fld 160 A111.L1 i)) 46 69 = true := by decide +kernel
theorem s1_3 : upto (fun i => go (fld 160 A111.L1 i)) 53 115 = true := by decide +kernel
theorem r1 : runT 160 A111.front (six (skipG go A111.L1 168 A111.T1 A111.P1)) A111.t1 65 = true := by decide +kernel
theorem s2_1 : upto (fun i => go (fld 160 A111.L2 i)) 1 0 = true := by decide +kernel
theorem s2_2 : upto (fun i => go (fld 160 A111.L2 i)) 1 1 = true := by decide +kernel
theorem s2_3 : upto (fun i => go (fld 160 A111.L2 i)) 2 2 = true := by decide +kernel
theorem s2_4 : upto (fun i => go (fld 160 A111.L2 i)) 2 4 = true := by decide +kernel
theorem s2_5 : upto (fun i => go (fld 160 A111.L2 i)) 5 6 = true := by decide +kernel
theorem r2 : runT 160 A111.front (six (skipG go A111.L2 11 A111.T2 A111.P2)) A111.t2 66 = true := by decide +kernel
theorem r3 : runT 160 A111.front (six go) A111.t3 67 = true := by decide +kernel
theorem r4 : runT 160 A111.front (six go) A111.t4 258 = true := by decide +kernel
theorem r5 : runT 160 A111.front (six go) A111.t5 321 = true := by decide +kernel
theorem r6 : runT 160 A111.front (six go) A111.t6 322 = true := by decide +kernel
theorem r7 : runT 160 A111.front (six go) A111.t7 325 = true := by decide +kernel
theorem up0 : Part 160 A111.front (Fine six go) 0 65 := Part.step Part.nil r0 (by decide +kernel)
theorem up1 : Part 160 A111.front (Fine six go) 0 66 := Part.split up0 (((Goes.nil.step s1_1).step s1_2).step s1_3) r1 (by decide +kernel)
theorem up2 : Part 160 A111.front (Fine six go) 0 67 := Part.split up1 (((((Goes.nil.step s2_1).step s2_2).step s2_3).step s2_4).step s2_5) r2 (by decide +kernel)
theorem up3 : Part 160 A111.front (Fine six go) 0 258 := Part.step up2 r3 (by decide +kernel)
theorem up4 : Part 160 A111.front (Fine six go) 0 321 := Part.step up3 r4 (by decide +kernel)
theorem up5 : Part 160 A111.front (Fine six go) 0 322 := Part.step up4 r5 (by decide +kernel)
theorem up6 : Part 160 A111.front (Fine six go) 0 325 := Part.step up5 r6 (by decide +kernel)
theorem up7 : Part 160 A111.front (Fine six go) 0 330 := Part.step up6 r7 (by decide +kernel)
end Karp.K11
