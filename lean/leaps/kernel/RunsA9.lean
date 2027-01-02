import RunsA8
/-! Completions of prefixes for width 11. Each part imports the previous one, so that they build one at a time. -/
set_option maxRecDepth 1000000
set_option Elab.async false
namespace Karp.K11
theorem r74 : runT 160 A111.front (six go) A111.t74 1836 = true := by decide +kernel
theorem s75_1 : upto (fun i => go (fld 160 A111.L75 i)) 43 0 = true := by decide +kernel
theorem s75_2 : upto (fun i => go (fld 160 A111.L75 i)) 41 43 = true := by decide +kernel
theorem s75_3 : upto (fun i => go (fld 160 A111.L75 i)) 74 84 = true := by decide +kernel
theorem s75_4 : upto (fun i => go (fld 160 A111.L75 i)) 11 158 = true := by decide +kernel
theorem r75 : runT 160 A111.front (six (skipG go A111.L75 169 A111.T75 A111.P75)) A111.t75 1851 = true := by decide +kernel
theorem s76_1 : upto (fun i => go (fld 160 A111.L76 i)) 8 0 = true := by decide +kernel
theorem s76_2 : upto (fun i => go (fld 160 A111.L76 i)) 7 8 = true := by decide +kernel
theorem s76_3 : upto (fun i => go (fld 160 A111.L76 i)) 14 15 = true := by decide +kernel
theorem r76 : runT 160 A111.front (six (skipG go A111.L76 29 A111.T76 A111.P76)) A111.t76 1852 = true := by decide +kernel
theorem r77 : runT 160 A111.front (six go) A111.t77 1853 = true := by decide +kernel
theorem s78_1 : upto (fun i => go (fld 160 A111.L78 i)) 29 0 = true := by decide +kernel
theorem s78_2 : upto (fun i => go (fld 160 A111.L78 i)) 43 29 = true := by decide +kernel
theorem r78 : runT 160 A111.front (six (skipG go A111.L78 72 A111.T78 A111.P78)) A111.t78 1855 = true := by decide +kernel
theorem r79 : runT 160 A111.front (six go) A111.t79 1856 = true := by decide +kernel
theorem r80 : runT 160 A111.front (six go) A111.t80 1858 = true := by decide +kernel
theorem up74 : Part 160 A111.front (Fine six go) 0 1851 := Part.step up73 r74 (by decide +kernel)
theorem up75 : Part 160 A111.front (Fine six go) 0 1852 := Part.split up74 ((((Goes.nil.step s75_1).step s75_2).step s75_3).step s75_4) r75 (by decide +kernel)
theorem up76 : Part 160 A111.front (Fine six go) 0 1853 := Part.split up75 (((Goes.nil.step s76_1).step s76_2).step s76_3) r76 (by decide +kernel)
theorem up77 : Part 160 A111.front (Fine six go) 0 1855 := Part.step up76 r77 (by decide +kernel)
theorem up78 : Part 160 A111.front (Fine six go) 0 1856 := Part.split up77 ((Goes.nil.step s78_1).step s78_2) r78 (by decide +kernel)
theorem up79 : Part 160 A111.front (Fine six go) 0 1858 := Part.step up78 r79 (by decide +kernel)
theorem up80 : Part 160 A111.front (Fine six go) 0 1861 := Part.step up79 r80 (by decide +kernel)
end Karp.K11
