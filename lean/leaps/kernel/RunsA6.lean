import RunsA5
/-! Completions of prefixes for width 11. Each part imports the previous one, so that they build one at a time. -/
set_option maxRecDepth 1000000
set_option Elab.async false
namespace Karp.K11
theorem r40 : runT 160 A111.front (six (skipG go A111.L40 106 A111.T40 A111.P40)) A111.t40 1026 = true := by decide +kernel
theorem r41 : runT 160 A111.front (six go) A111.t41 1027 = true := by decide +kernel
theorem s42_1 : upto (fun i => go (fld 160 A111.L42 i)) 44 0 = true := by decide +kernel
theorem s42_2 : upto (fun i => go (fld 160 A111.L42 i)) 52 44 = true := by decide +kernel
theorem r42 : runT 160 A111.front (six (skipG go A111.L42 96 A111.T42 A111.P42)) A111.t42 1035 = true := by decide +kernel
theorem r43 : runT 160 A111.front (six go) A111.t43 1036 = true := by decide +kernel
theorem r44 : runT 160 A111.front (six go) A111.t44 1242 = true := by decide +kernel
theorem r45 : runT 160 A111.front (six go) A111.t45 1557 = true := by decide +kernel
theorem r46 : runT 160 A111.front (six go) A111.t46 1570 = true := by decide +kernel
theorem r47 : runT 160 A111.front (six go) A111.t47 1574 = true := by decide +kernel
theorem r48 : runT 160 A111.front (six go) A111.t48 1591 = true := by decide +kernel
theorem s49_1 : upto (fun i => go (fld 160 A111.L49 i)) 24 0 = true := by decide +kernel
theorem s49_2 : upto (fun i => go (fld 160 A111.L49 i)) 36 24 = true := by decide +kernel
theorem s49_3 : upto (fun i => go (fld 160 A111.L49 i)) 53 60 = true := by decide +kernel
theorem r49 : runT 160 A111.front (six (skipG go A111.L49 113 A111.T49 A111.P49)) A111.t49 1592 = true := by decide +kernel
theorem r50 : runT 160 A111.front (six go) A111.t50 1593 = true := by decide +kernel
theorem up40 : Part 160 A111.front (Fine six go) 0 1027 := Part.split up39 ((Goes.nil.step s40_1).step s40_2) r40 (by decide +kernel)
theorem up41 : Part 160 A111.front (Fine six go) 0 1035 := Part.step up40 r41 (by decide +kernel)
theorem up42 : Part 160 A111.front (Fine six go) 0 1036 := Part.split up41 ((Goes.nil.step s42_1).step s42_2) r42 (by decide +kernel)
theorem up43 : Part 160 A111.front (Fine six go) 0 1242 := Part.step up42 r43 (by decide +kernel)
theorem up44 : Part 160 A111.front (Fine six go) 0 1557 := Part.step up43 r44 (by decide +kernel)
theorem up45 : Part 160 A111.front (Fine six go) 0 1570 := Part.step up44 r45 (by decide +kernel)
theorem up46 : Part 160 A111.front (Fine six go) 0 1574 := Part.step up45 r46 (by decide +kernel)
theorem up47 : Part 160 A111.front (Fine six go) 0 1591 := Part.step up46 r47 (by decide +kernel)
theorem up48 : Part 160 A111.front (Fine six go) 0 1592 := Part.step up47 r48 (by decide +kernel)
theorem up49 : Part 160 A111.front (Fine six go) 0 1593 := Part.split up48 (((Goes.nil.step s49_1).step s49_2).step s49_3) r49 (by decide +kernel)
theorem up50 : Part 160 A111.front (Fine six go) 0 1599 := Part.step up49 r50 (by decide +kernel)
end Karp.K11
