import RunsA7
/-! Completions of prefixes for width 11. Each part imports the previous one, so that they build one at a time. -/
set_option maxRecDepth 1000000
set_option Elab.async false
namespace Karp.K11
theorem s64_1 : upto (fun i => go (fld 160 A111.L64 i)) 34 0 = true := by decide +kernel
theorem s64_2 : upto (fun i => go (fld 160 A111.L64 i)) 13 34 = true := by decide +kernel
theorem r64 : runT 160 A111.front (six (skipG go A111.L64 47 A111.T64 A111.P64)) A111.t64 1682 = true := by decide +kernel
theorem r65 : runT 160 A111.front (six go) A111.t65 1683 = true := by decide +kernel
theorem r66 : runT 160 A111.front (six go) A111.t66 1701 = true := by decide +kernel
theorem s67_1 : upto (fun i => go (fld 160 A111.L67 i)) 57 0 = true := by decide +kernel
theorem s67_2 : upto (fun i => go (fld 160 A111.L67 i)) 58 57 = true := by decide +kernel
theorem r67 : runT 160 A111.front (six (skipG go A111.L67 115 A111.T67 A111.P67)) A111.t67 1723 = true := by decide +kernel
theorem r68 : runT 160 A111.front (six go) A111.t68 1724 = true := by decide +kernel
theorem r69 : runT 160 A111.front (six go) A111.t69 1759 = true := by decide +kernel
theorem s70_1 : upto (fun i => go (fld 160 A111.L70 i)) 61 0 = true := by decide +kernel
theorem s70_2 : upto (fun i => go (fld 160 A111.L70 i)) 14 61 = true := by decide +kernel
theorem r70 : runT 160 A111.front (six (skipG go A111.L70 75 A111.T70 A111.P70)) A111.t70 1766 = true := by decide +kernel
theorem r71 : runT 160 A111.front (six go) A111.t71 1767 = true := by decide +kernel
theorem r72 : runT 160 A111.front (six go) A111.t72 1772 = true := by decide +kernel
theorem r73 : runT 160 A111.front (six go) A111.t73 1785 = true := by decide +kernel
theorem up64 : Part 160 A111.front (Fine six go) 0 1683 := Part.split up63 ((Goes.nil.step s64_1).step s64_2) r64 (by decide +kernel)
theorem up65 : Part 160 A111.front (Fine six go) 0 1701 := Part.step up64 r65 (by decide +kernel)
theorem up66 : Part 160 A111.front (Fine six go) 0 1723 := Part.step up65 r66 (by decide +kernel)
theorem up67 : Part 160 A111.front (Fine six go) 0 1724 := Part.split up66 ((Goes.nil.step s67_1).step s67_2) r67 (by decide +kernel)
theorem up68 : Part 160 A111.front (Fine six go) 0 1759 := Part.step up67 r68 (by decide +kernel)
theorem up69 : Part 160 A111.front (Fine six go) 0 1766 := Part.step up68 r69 (by decide +kernel)
theorem up70 : Part 160 A111.front (Fine six go) 0 1767 := Part.split up69 ((Goes.nil.step s70_1).step s70_2) r70 (by decide +kernel)
theorem up71 : Part 160 A111.front (Fine six go) 0 1772 := Part.step up70 r71 (by decide +kernel)
theorem up72 : Part 160 A111.front (Fine six go) 0 1785 := Part.step up71 r72 (by decide +kernel)
theorem up73 : Part 160 A111.front (Fine six go) 0 1836 := Part.step up72 r73 (by decide +kernel)
end Karp.K11
