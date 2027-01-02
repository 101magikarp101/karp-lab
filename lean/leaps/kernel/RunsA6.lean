import RunsA5
/-! Completions of prefixes for width 11. Each part imports the previous one, so that they build one at a time. -/
set_option maxRecDepth 1000000
set_option Elab.async false
namespace Karp.K11
theorem s47_1 : upto (fun i => go (fld 160 A111.L47 i)) 53 0 = true := by decide +kernel
theorem s47_2 : upto (fun i => go (fld 160 A111.L47 i)) 42 53 = true := by decide +kernel
theorem r47 : runT 160 A111.front (six (skipG go A111.L47 95 A111.T47 A111.P47)) A111.t47 1611 = true := by decide +kernel
theorem r48 : runT 160 A111.front (six go) A111.t48 1612 = true := by decide +kernel
theorem s49_1 : upto (fun i => go (fld 160 A111.L49 i)) 61 0 = true := by decide +kernel
theorem s49_2 : upto (fun i => go (fld 160 A111.L49 i)) 44 61 = true := by decide +kernel
theorem r49 : runT 160 A111.front (six (skipG go A111.L49 105 A111.T49 A111.P49)) A111.t49 1616 = true := by decide +kernel
theorem r50 : runT 160 A111.front (six go) A111.t50 1617 = true := by decide +kernel
theorem s51_1 : upto (fun i => go (fld 160 A111.L51 i)) 57 0 = true := by decide +kernel
theorem s51_2 : upto (fun i => go (fld 160 A111.L51 i)) 78 57 = true := by decide +kernel
theorem r51 : runT 160 A111.front (six (skipG go A111.L51 135 A111.T51 A111.P51)) A111.t51 1618 = true := by decide +kernel
theorem r52 : runT 160 A111.front (six go) A111.t52 1619 = true := by decide +kernel
theorem s53_1 : upto (fun i => go (fld 160 A111.L53 i)) 36 0 = true := by decide +kernel
theorem s53_2 : upto (fun i => go (fld 160 A111.L53 i)) 69 36 = true := by decide +kernel
theorem s53_3 : upto (fun i => go (fld 160 A111.L53 i)) 49 105 = true := by decide +kernel
theorem r53 : runT 160 A111.front (six (skipG go A111.L53 154 A111.T53 A111.P53)) A111.t53 1621 = true := by decide +kernel
theorem up47 : Part 160 A111.front (Fine six go) 0 1612 := Part.split up46 ((Goes.nil.step s47_1).step s47_2) r47 (by decide +kernel)
theorem up48 : Part 160 A111.front (Fine six go) 0 1616 := Part.step up47 r48 (by decide +kernel)
theorem up49 : Part 160 A111.front (Fine six go) 0 1617 := Part.split up48 ((Goes.nil.step s49_1).step s49_2) r49 (by decide +kernel)
theorem up50 : Part 160 A111.front (Fine six go) 0 1618 := Part.step up49 r50 (by decide +kernel)
theorem up51 : Part 160 A111.front (Fine six go) 0 1619 := Part.split up50 ((Goes.nil.step s51_1).step s51_2) r51 (by decide +kernel)
theorem up52 : Part 160 A111.front (Fine six go) 0 1621 := Part.step up51 r52 (by decide +kernel)
theorem up53 : Part 160 A111.front (Fine six go) 0 1622 := Part.split up52 (((Goes.nil.step s53_1).step s53_2).step s53_3) r53 (by decide +kernel)
end Karp.K11
