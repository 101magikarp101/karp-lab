import RunsA9
/-! Completions of prefixes for width 11. Each part imports the previous one, so that they build one at a time. -/
set_option maxRecDepth 1000000
set_option Elab.async false
namespace Karp.K11
theorem s76_1 : upto (fun i => go (fld 160 A111.L76 i)) 24 0 = true := by decide +kernel
theorem s76_2 : upto (fun i => go (fld 160 A111.L76 i)) 23 24 = true := by decide +kernel
theorem r76 : runT 160 A111.front (six (skipG go A111.L76 47 A111.T76 A111.P76)) A111.t76 1682 = true := by decide +kernel
theorem r77 : runT 160 A111.front (six go) A111.t77 1683 = true := by decide +kernel
theorem r78 : runT 160 A111.front (six go) A111.t78 1696 = true := by decide +kernel
theorem r79 : runT 160 A111.front (six go) A111.t79 1714 = true := by decide +kernel
theorem s80_1 : upto (fun i => go (fld 160 A111.L80 i)) 42 0 = true := by decide +kernel
theorem s80_2 : upto (fun i => go (fld 160 A111.L80 i)) 64 42 = true := by decide +kernel
theorem s80_3 : upto (fun i => go (fld 160 A111.L80 i)) 9 106 = true := by decide +kernel
theorem r80 : runT 160 A111.front (six (skipG go A111.L80 115 A111.T80 A111.P80)) A111.t80 1723 = true := by decide +kernel
theorem r81 : runT 160 A111.front (six go) A111.t81 1724 = true := by decide +kernel
theorem r82 : runT 160 A111.front (six go) A111.t82 1754 = true := by decide +kernel
theorem r83 : runT 160 A111.front (six go) A111.t83 1763 = true := by decide +kernel
theorem s84_1 : upto (fun i => go (fld 160 A111.L84 i)) 33 0 = true := by decide +kernel
theorem s84_2 : upto (fun i => go (fld 160 A111.L84 i)) 42 33 = true := by decide +kernel
theorem r84 : runT 160 A111.front (six (skipG go A111.L84 75 A111.T84 A111.P84)) A111.t84 1766 = true := by decide +kernel
theorem up76 : Part 160 A111.front (Fine six go) 0 1683 := Part.split up75 ((Goes.nil.step s76_1).step s76_2) r76 (by decide +kernel)
theorem up77 : Part 160 A111.front (Fine six go) 0 1696 := Part.step up76 r77 (by decide +kernel)
theorem up78 : Part 160 A111.front (Fine six go) 0 1714 := Part.step up77 r78 (by decide +kernel)
theorem up79 : Part 160 A111.front (Fine six go) 0 1723 := Part.step up78 r79 (by decide +kernel)
theorem up80 : Part 160 A111.front (Fine six go) 0 1724 := Part.split up79 (((Goes.nil.step s80_1).step s80_2).step s80_3) r80 (by decide +kernel)
theorem up81 : Part 160 A111.front (Fine six go) 0 1754 := Part.step up80 r81 (by decide +kernel)
theorem up82 : Part 160 A111.front (Fine six go) 0 1763 := Part.step up81 r82 (by decide +kernel)
theorem up83 : Part 160 A111.front (Fine six go) 0 1766 := Part.step up82 r83 (by decide +kernel)
theorem up84 : Part 160 A111.front (Fine six go) 0 1767 := Part.split up83 ((Goes.nil.step s84_1).step s84_2) r84 (by decide +kernel)
end Karp.K11
