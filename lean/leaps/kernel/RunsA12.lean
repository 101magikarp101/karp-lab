import RunsA11
/-! Completions of prefixes for width 11. Each part imports the previous one, so that they build one at a time. -/
set_option maxRecDepth 1000000
set_option Elab.async false
namespace Karp.K11
theorem r92 : runT 160 A111.front (six go) A111.t92 1853 = true := by decide +kernel
theorem s93_1 : upto (fun i => go (fld 160 A111.L93 i)) 27 0 = true := by decide +kernel
theorem s93_2 : upto (fun i => go (fld 160 A111.L93 i)) 26 27 = true := by decide +kernel
theorem s93_3 : upto (fun i => go (fld 160 A111.L93 i)) 19 53 = true := by decide +kernel
theorem r93 : runT 160 A111.front (six (skipG go A111.L93 72 A111.T93 A111.P93)) A111.t93 1855 = true := by decide +kernel
theorem r94 : runT 160 A111.front (six go) A111.t94 1856 = true := by decide +kernel
theorem s95_1 : upto (fun i => go (fld 160 A111.L95 i)) 60 0 = true := by decide +kernel
theorem s95_2 : upto (fun i => go (fld 160 A111.L95 i)) 5 60 = true := by decide +kernel
theorem r95 : runT 160 A111.front (six (skipG go A111.L95 65 A111.T95 A111.P95)) A111.t95 1858 = true := by decide +kernel
theorem r96 : runT 160 A111.front (six go) A111.t96 1859 = true := by decide +kernel
theorem s97_1 : upto (fun i => go (fld 160 A111.L97 i)) 32 0 = true := by decide +kernel
theorem s97_2 : upto (fun i => go (fld 160 A111.L97 i)) 57 32 = true := by decide +kernel
theorem s97_3 : upto (fun i => go (fld 160 A111.L97 i)) 55 89 = true := by decide +kernel
theorem r97 : runT 160 A111.front (six (skipG go A111.L97 144 A111.T97 A111.P97)) A111.t97 1861 = true := by decide +kernel
theorem r98 : runT 160 A111.front (six go) A111.t98 1862 = true := by decide +kernel
theorem s99_1 : upto (fun i => go (fld 160 A111.L99 i)) 33 0 = true := by decide +kernel
theorem up92 : Part 160 A111.front (Fine six go) 0 1855 := Part.step up91 r92 (by decide +kernel)
theorem up93 : Part 160 A111.front (Fine six go) 0 1856 := Part.split up92 (((Goes.nil.step s93_1).step s93_2).step s93_3) r93 (by decide +kernel)
theorem up94 : Part 160 A111.front (Fine six go) 0 1858 := Part.step up93 r94 (by decide +kernel)
theorem up95 : Part 160 A111.front (Fine six go) 0 1859 := Part.split up94 ((Goes.nil.step s95_1).step s95_2) r95 (by decide +kernel)
theorem up96 : Part 160 A111.front (Fine six go) 0 1861 := Part.step up95 r96 (by decide +kernel)
theorem up97 : Part 160 A111.front (Fine six go) 0 1862 := Part.split up96 (((Goes.nil.step s97_1).step s97_2).step s97_3) r97 (by decide +kernel)
theorem up98 : Part 160 A111.front (Fine six go) 0 1876 := Part.step up97 r98 (by decide +kernel)
end Karp.K11
