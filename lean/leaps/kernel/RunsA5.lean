import RunsA4
/-! Completions of prefixes for width 11. Each part imports the previous one, so that they build one at a time. -/
set_option maxRecDepth 1000000
set_option Elab.async false
namespace Karp.K11
theorem r38 : runT 160 A111.front (six go) A111.t38 1308 = true := by decide +kernel
theorem r39 : runT 160 A111.front (six go) A111.t39 1558 = true := by decide +kernel
theorem r40 : runT 160 A111.front (six go) A111.t40 1572 = true := by decide +kernel
theorem r41 : runT 160 A111.front (six go) A111.t41 1591 = true := by decide +kernel
theorem s42_1 : upto (fun i => go (fld 160 A111.L42 i)) 38 0 = true := by decide +kernel
theorem s42_2 : upto (fun i => go (fld 160 A111.L42 i)) 48 38 = true := by decide +kernel
theorem s42_3 : upto (fun i => go (fld 160 A111.L42 i)) 27 86 = true := by decide +kernel
theorem r42 : runT 160 A111.front (six (skipG go A111.L42 113 A111.T42 A111.P42)) A111.t42 1592 = true := by decide +kernel
theorem r43 : runT 160 A111.front (six go) A111.t43 1593 = true := by decide +kernel
theorem s44_1 : upto (fun i => go (fld 160 A111.L44 i)) 32 0 = true := by decide +kernel
theorem s44_2 : upto (fun i => go (fld 160 A111.L44 i)) 65 32 = true := by decide +kernel
theorem s44_3 : upto (fun i => go (fld 160 A111.L44 i)) 67 97 = true := by decide +kernel
theorem s44_4 : upto (fun i => go (fld 160 A111.L44 i)) 47 164 = true := by decide +kernel
theorem r44 : runT 160 A111.front (six (skipG go A111.L44 211 A111.T44 A111.P44)) A111.t44 1599 = true := by decide +kernel
theorem r45 : runT 160 A111.front (six go) A111.t45 1600 = true := by decide +kernel
theorem r46 : runT 160 A111.front (six go) A111.t46 1604 = true := by decide +kernel
theorem up38 : Part 160 A111.front (Fine six go) 0 1558 := Part.step up37 r38 (by decide +kernel)
theorem up39 : Part 160 A111.front (Fine six go) 0 1572 := Part.step up38 r39 (by decide +kernel)
theorem up40 : Part 160 A111.front (Fine six go) 0 1591 := Part.step up39 r40 (by decide +kernel)
theorem up41 : Part 160 A111.front (Fine six go) 0 1592 := Part.step up40 r41 (by decide +kernel)
theorem up42 : Part 160 A111.front (Fine six go) 0 1593 := Part.split up41 (((Goes.nil.step s42_1).step s42_2).step s42_3) r42 (by decide +kernel)
theorem up43 : Part 160 A111.front (Fine six go) 0 1599 := Part.step up42 r43 (by decide +kernel)
theorem up44 : Part 160 A111.front (Fine six go) 0 1600 := Part.split up43 ((((Goes.nil.step s44_1).step s44_2).step s44_3).step s44_4) r44 (by decide +kernel)
theorem up45 : Part 160 A111.front (Fine six go) 0 1604 := Part.step up44 r45 (by decide +kernel)
theorem up46 : Part 160 A111.front (Fine six go) 0 1611 := Part.step up45 r46 (by decide +kernel)
end Karp.K11
