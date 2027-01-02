import RunsA14
/-! Completions of prefixes for width 11. Each part imports the previous one, so that they build one at a time. -/
set_option maxRecDepth 1000000
set_option Elab.async false
namespace Karp.K11
theorem r113 : runT 160 A111.front (six (skipG go A111.L113 185 A111.T113 A111.P113)) A111.t113 1994 = true := by decide +kernel
theorem r114 : runT 160 A111.front (six go) A111.t114 1995 = true := by decide +kernel
theorem r115 : runT 160 A111.front (six go) A111.t115 2041 = true := by decide +kernel
theorem r116 : runT 160 A111.front (six go) A111.t116 2051 = true := by decide +kernel
theorem s117_1 : upto (fun i => go (fld 160 A111.L117 i)) 60 0 = true := by decide +kernel
theorem s117_2 : upto (fun i => go (fld 160 A111.L117 i)) 57 60 = true := by decide +kernel
theorem r117 : runT 160 A111.front (six (skipG go A111.L117 117 A111.T117 A111.P117)) A111.t117 2056 = true := by decide +kernel
theorem r118 : runT 160 A111.front (six go) A111.t118 2057 = true := by decide +kernel
theorem r119 : runT 160 A111.front (six go) A111.t119 2069 = true := by decide +kernel
theorem r120 : runT 160 A111.front (six go) A111.t120 2078 = true := by decide +kernel
theorem r121 : runT 160 A111.front (six go) A111.t121 2129 = true := by decide +kernel
theorem r122 : runT 160 A111.front (six go) A111.t122 2159 = true := by decide +kernel
theorem r123 : runT 160 A111.front (six go) A111.t123 2161 = true := by decide +kernel
theorem r124 : runT 160 A111.front (six go) A111.t124 2188 = true := by decide +kernel
theorem r125 : runT 160 A111.front (six go) A111.t125 2225 = true := by decide +kernel
theorem r126 : runT 160 A111.front (six go) A111.t126 2229 = true := by decide +kernel
theorem up113 : Part 160 A111.front (Fine six go) 0 1995 := Part.split up112 ((((((Goes.nil.step s113_1).step s113_2).step s113_3).step s113_4).step s113_5).step s113_6) r113 (by decide +kernel)
theorem up114 : Part 160 A111.front (Fine six go) 0 2041 := Part.step up113 r114 (by decide +kernel)
theorem up115 : Part 160 A111.front (Fine six go) 0 2051 := Part.step up114 r115 (by decide +kernel)
theorem up116 : Part 160 A111.front (Fine six go) 0 2056 := Part.step up115 r116 (by decide +kernel)
theorem up117 : Part 160 A111.front (Fine six go) 0 2057 := Part.split up116 ((Goes.nil.step s117_1).step s117_2) r117 (by decide +kernel)
theorem up118 : Part 160 A111.front (Fine six go) 0 2069 := Part.step up117 r118 (by decide +kernel)
theorem up119 : Part 160 A111.front (Fine six go) 0 2078 := Part.step up118 r119 (by decide +kernel)
theorem up120 : Part 160 A111.front (Fine six go) 0 2129 := Part.step up119 r120 (by decide +kernel)
theorem up121 : Part 160 A111.front (Fine six go) 0 2159 := Part.step up120 r121 (by decide +kernel)
theorem up122 : Part 160 A111.front (Fine six go) 0 2161 := Part.step up121 r122 (by decide +kernel)
theorem up123 : Part 160 A111.front (Fine six go) 0 2188 := Part.step up122 r123 (by decide +kernel)
theorem up124 : Part 160 A111.front (Fine six go) 0 2225 := Part.step up123 r124 (by decide +kernel)
theorem up125 : Part 160 A111.front (Fine six go) 0 2229 := Part.step up124 r125 (by decide +kernel)
theorem up126 : Part 160 A111.front (Fine six go) 0 2237 := Part.step up125 r126 (by decide +kernel)
end Karp.K11
