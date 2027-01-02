import RunsA11
/-! Completions of prefixes for width 11. Each part imports the previous one, so that they build one at a time. -/
set_option maxRecDepth 1000000
set_option Elab.async false
namespace Karp.K11
theorem s97_3 : upto (fun i => go (fld 160 A111.L97 i)) 31 89 = true := by decide +kernel
theorem s97_4 : upto (fun i => go (fld 160 A111.L97 i)) 48 120 = true := by decide +kernel
theorem s97_5 : upto (fun i => go (fld 160 A111.L97 i)) 17 168 = true := by decide +kernel
theorem r97 : runT 160 A111.front (six (skipG go A111.L97 185 A111.T97 A111.P97)) A111.t97 1994 = true := by decide +kernel
theorem r98 : runT 160 A111.front (six go) A111.t98 1995 = true := by decide +kernel
theorem r99 : runT 160 A111.front (six go) A111.t99 2043 = true := by decide +kernel
theorem r100 : runT 160 A111.front (six go) A111.t100 2052 = true := by decide +kernel
theorem s101_1 : upto (fun i => go (fld 160 A111.L101 i)) 79 0 = true := by decide +kernel
theorem s101_2 : upto (fun i => go (fld 160 A111.L101 i)) 38 79 = true := by decide +kernel
theorem r101 : runT 160 A111.front (six (skipG go A111.L101 117 A111.T101 A111.P101)) A111.t101 2056 = true := by decide +kernel
theorem r102 : runT 160 A111.front (six go) A111.t102 2057 = true := by decide +kernel
theorem r103 : runT 160 A111.front (six go) A111.t103 2071 = true := by decide +kernel
theorem r104 : runT 160 A111.front (six go) A111.t104 2122 = true := by decide +kernel
theorem r105 : runT 160 A111.front (six go) A111.t105 2159 = true := by decide +kernel
theorem r106 : runT 160 A111.front (six go) A111.t106 2164 = true := by decide +kernel
theorem r107 : runT 160 A111.front (six go) A111.t107 2225 = true := by decide +kernel
theorem up97 : Part 160 A111.front (Fine six go) 0 1995 := Part.split up96 (((((Goes.nil.step s97_1).step s97_2).step s97_3).step s97_4).step s97_5) r97 (by decide +kernel)
theorem up98 : Part 160 A111.front (Fine six go) 0 2043 := Part.step up97 r98 (by decide +kernel)
theorem up99 : Part 160 A111.front (Fine six go) 0 2052 := Part.step up98 r99 (by decide +kernel)
theorem up100 : Part 160 A111.front (Fine six go) 0 2056 := Part.step up99 r100 (by decide +kernel)
theorem up101 : Part 160 A111.front (Fine six go) 0 2057 := Part.split up100 ((Goes.nil.step s101_1).step s101_2) r101 (by decide +kernel)
theorem up102 : Part 160 A111.front (Fine six go) 0 2071 := Part.step up101 r102 (by decide +kernel)
theorem up103 : Part 160 A111.front (Fine six go) 0 2122 := Part.step up102 r103 (by decide +kernel)
theorem up104 : Part 160 A111.front (Fine six go) 0 2159 := Part.step up103 r104 (by decide +kernel)
theorem up105 : Part 160 A111.front (Fine six go) 0 2164 := Part.step up104 r105 (by decide +kernel)
theorem up106 : Part 160 A111.front (Fine six go) 0 2225 := Part.step up105 r106 (by decide +kernel)
theorem up107 : Part 160 A111.front (Fine six go) 0 2237 := Part.step up106 r107 (by decide +kernel)
end Karp.K11
