import RunsA13
/-! Completions of prefixes for width 11. Each part imports the previous one, so that they build one at a time. -/
set_option maxRecDepth 1000000
set_option Elab.async false
namespace Karp.K11
theorem s107_2 : upto (fun i => go (fld 160 A111.L107 i)) 47 63 = true := by decide +kernel
theorem r107 : runT 160 A111.front (six (skipG go A111.L107 110 A111.T107 A111.P107)) A111.t107 1908 = true := by decide +kernel
theorem r108 : runT 160 A111.front (six go) A111.t108 1909 = true := by decide +kernel
theorem s109_1 : upto (fun i => go (fld 160 A111.L109 i)) 47 0 = true := by decide +kernel
theorem s109_2 : upto (fun i => go (fld 160 A111.L109 i)) 57 47 = true := by decide +kernel
theorem s109_3 : upto (fun i => go (fld 160 A111.L109 i)) 32 104 = true := by decide +kernel
theorem r109 : runT 160 A111.front (six (skipG go A111.L109 136 A111.T109 A111.P109)) A111.t109 1932 = true := by decide +kernel
theorem r110 : runT 160 A111.front (six go) A111.t110 1933 = true := by decide +kernel
theorem r111 : runT 160 A111.front (six go) A111.t111 1942 = true := by decide +kernel
theorem r112 : runT 160 A111.front (six go) A111.t112 1961 = true := by decide +kernel
theorem s113_1 : upto (fun i => go (fld 160 A111.L113 i)) 35 0 = true := by decide +kernel
theorem s113_2 : upto (fun i => go (fld 160 A111.L113 i)) 31 35 = true := by decide +kernel
theorem s113_3 : upto (fun i => go (fld 160 A111.L113 i)) 26 66 = true := by decide +kernel
theorem s113_4 : upto (fun i => go (fld 160 A111.L113 i)) 29 92 = true := by decide +kernel
theorem s113_5 : upto (fun i => go (fld 160 A111.L113 i)) 47 121 = true := by decide +kernel
theorem s113_6 : upto (fun i => go (fld 160 A111.L113 i)) 17 168 = true := by decide +kernel
theorem up107 : Part 160 A111.front (Fine six go) 0 1909 := Part.split up106 ((Goes.nil.step s107_1).step s107_2) r107 (by decide +kernel)
theorem up108 : Part 160 A111.front (Fine six go) 0 1932 := Part.step up107 r108 (by decide +kernel)
theorem up109 : Part 160 A111.front (Fine six go) 0 1933 := Part.split up108 (((Goes.nil.step s109_1).step s109_2).step s109_3) r109 (by decide +kernel)
theorem up110 : Part 160 A111.front (Fine six go) 0 1942 := Part.step up109 r110 (by decide +kernel)
theorem up111 : Part 160 A111.front (Fine six go) 0 1961 := Part.step up110 r111 (by decide +kernel)
theorem up112 : Part 160 A111.front (Fine six go) 0 1994 := Part.step up111 r112 (by decide +kernel)
end Karp.K11
