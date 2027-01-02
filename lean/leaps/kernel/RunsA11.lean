import RunsA10
/-! Completions of prefixes for width 11. Each part imports the previous one, so that they build one at a time. -/
set_option maxRecDepth 1000000
set_option Elab.async false
namespace Karp.K11
theorem r87 : runT 160 A111.front (six go) A111.t87 1892 = true := by decide +kernel
theorem r88 : runT 160 A111.front (six go) A111.t88 1896 = true := by decide +kernel
theorem r89 : runT 160 A111.front (six go) A111.t89 1901 = true := by decide +kernel
theorem r90 : runT 160 A111.front (six go) A111.t90 1907 = true := by decide +kernel
theorem s91_1 : upto (fun i => go (fld 160 A111.L91 i)) 82 0 = true := by decide +kernel
theorem s91_2 : upto (fun i => go (fld 160 A111.L91 i)) 28 82 = true := by decide +kernel
theorem r91 : runT 160 A111.front (six (skipG go A111.L91 110 A111.T91 A111.P91)) A111.t91 1908 = true := by decide +kernel
theorem r92 : runT 160 A111.front (six go) A111.t92 1909 = true := by decide +kernel
theorem s93_1 : upto (fun i => go (fld 160 A111.L93 i)) 66 0 = true := by decide +kernel
theorem s93_2 : upto (fun i => go (fld 160 A111.L93 i)) 70 66 = true := by decide +kernel
theorem r93 : runT 160 A111.front (six (skipG go A111.L93 136 A111.T93 A111.P93)) A111.t93 1932 = true := by decide +kernel
theorem r94 : runT 160 A111.front (six go) A111.t94 1933 = true := by decide +kernel
theorem r95 : runT 160 A111.front (six go) A111.t95 1946 = true := by decide +kernel
theorem r96 : runT 160 A111.front (six go) A111.t96 1979 = true := by decide +kernel
theorem s97_1 : upto (fun i => go (fld 160 A111.L97 i)) 50 0 = true := by decide +kernel
theorem s97_2 : upto (fun i => go (fld 160 A111.L97 i)) 39 50 = true := by decide +kernel
theorem up87 : Part 160 A111.front (Fine six go) 0 1896 := Part.step up86 r87 (by decide +kernel)
theorem up88 : Part 160 A111.front (Fine six go) 0 1901 := Part.step up87 r88 (by decide +kernel)
theorem up89 : Part 160 A111.front (Fine six go) 0 1907 := Part.step up88 r89 (by decide +kernel)
theorem up90 : Part 160 A111.front (Fine six go) 0 1908 := Part.step up89 r90 (by decide +kernel)
theorem up91 : Part 160 A111.front (Fine six go) 0 1909 := Part.split up90 ((Goes.nil.step s91_1).step s91_2) r91 (by decide +kernel)
theorem up92 : Part 160 A111.front (Fine six go) 0 1932 := Part.step up91 r92 (by decide +kernel)
theorem up93 : Part 160 A111.front (Fine six go) 0 1933 := Part.split up92 ((Goes.nil.step s93_1).step s93_2) r93 (by decide +kernel)
theorem up94 : Part 160 A111.front (Fine six go) 0 1946 := Part.step up93 r94 (by decide +kernel)
theorem up95 : Part 160 A111.front (Fine six go) 0 1979 := Part.step up94 r95 (by decide +kernel)
theorem up96 : Part 160 A111.front (Fine six go) 0 1994 := Part.step up95 r96 (by decide +kernel)
end Karp.K11
