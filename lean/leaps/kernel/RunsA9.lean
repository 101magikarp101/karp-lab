import RunsA8
/-! Completions of prefixes for width 11. Each part imports the previous one, so that they build one at a time. -/
set_option maxRecDepth 1000000
set_option Elab.async false
namespace Karp.K11
theorem r65 : runT 160 A111.front (six (skipG go A111.L65 63 A111.T65 A111.P65)) A111.t65 1627 = true := by decide +kernel
theorem r66 : runT 160 A111.front (six go) A111.t66 1628 = true := by decide +kernel
theorem r67 : runT 160 A111.front (six go) A111.t67 1632 = true := by decide +kernel
theorem s68_1 : upto (fun i => go (fld 160 A111.L68 i)) 26 0 = true := by decide +kernel
theorem s68_2 : upto (fun i => go (fld 160 A111.L68 i)) 38 26 = true := by decide +kernel
theorem r68 : runT 160 A111.front (six (skipG go A111.L68 64 A111.T68 A111.P68)) A111.t68 1633 = true := by decide +kernel
theorem r69 : runT 160 A111.front (six go) A111.t69 1634 = true := by decide +kernel
theorem r70 : runT 160 A111.front (six go) A111.t70 1642 = true := by decide +kernel
theorem r71 : runT 160 A111.front (six go) A111.t71 1645 = true := by decide +kernel
theorem s72_1 : upto (fun i => go (fld 160 A111.L72 i)) 40 0 = true := by decide +kernel
theorem s72_2 : upto (fun i => go (fld 160 A111.L72 i)) 50 40 = true := by decide +kernel
theorem s72_3 : upto (fun i => go (fld 160 A111.L72 i)) 54 90 = true := by decide +kernel
theorem r72 : runT 160 A111.front (six (skipG go A111.L72 144 A111.T72 A111.P72)) A111.t72 1646 = true := by decide +kernel
theorem r73 : runT 160 A111.front (six go) A111.t73 1647 = true := by decide +kernel
theorem r74 : runT 160 A111.front (six go) A111.t74 1667 = true := by decide +kernel
theorem r75 : runT 160 A111.front (six go) A111.t75 1680 = true := by decide +kernel
theorem up65 : Part 160 A111.front (Fine six go) 0 1628 := Part.split up64 ((Goes.nil.step s65_1).step s65_2) r65 (by decide +kernel)
theorem up66 : Part 160 A111.front (Fine six go) 0 1632 := Part.step up65 r66 (by decide +kernel)
theorem up67 : Part 160 A111.front (Fine six go) 0 1633 := Part.step up66 r67 (by decide +kernel)
theorem up68 : Part 160 A111.front (Fine six go) 0 1634 := Part.split up67 ((Goes.nil.step s68_1).step s68_2) r68 (by decide +kernel)
theorem up69 : Part 160 A111.front (Fine six go) 0 1642 := Part.step up68 r69 (by decide +kernel)
theorem up70 : Part 160 A111.front (Fine six go) 0 1645 := Part.step up69 r70 (by decide +kernel)
theorem up71 : Part 160 A111.front (Fine six go) 0 1646 := Part.step up70 r71 (by decide +kernel)
theorem up72 : Part 160 A111.front (Fine six go) 0 1647 := Part.split up71 (((Goes.nil.step s72_1).step s72_2).step s72_3) r72 (by decide +kernel)
theorem up73 : Part 160 A111.front (Fine six go) 0 1667 := Part.step up72 r73 (by decide +kernel)
theorem up74 : Part 160 A111.front (Fine six go) 0 1680 := Part.step up73 r74 (by decide +kernel)
theorem up75 : Part 160 A111.front (Fine six go) 0 1682 := Part.step up74 r75 (by decide +kernel)
end Karp.K11
