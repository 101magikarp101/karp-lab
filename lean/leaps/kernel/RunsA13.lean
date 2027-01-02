import RunsA12
/-! Completions of prefixes for width 11. Each part imports the previous one, so that they build one at a time. -/
set_option maxRecDepth 1000000
set_option Elab.async false
namespace Karp.K11
theorem r108 : runT 160 A111.front (six go) A111.t108 2237 = true := by decide +kernel
theorem r109 : runT 160 A111.front (six go) A111.t109 2261 = true := by decide +kernel
theorem r110 : runT 160 A111.front (six go) A111.t110 2281 = true := by decide +kernel
theorem r111 : runT 160 A111.front (six go) A111.t111 2358 = true := by decide +kernel
theorem s112_1 : upto (fun i => go (fld 160 A111.L112 i)) 47 0 = true := by decide +kernel
theorem s112_2 : upto (fun i => go (fld 160 A111.L112 i)) 6 47 = true := by decide +kernel
theorem r112 : runT 160 A111.front (six (skipG go A111.L112 53 A111.T112 A111.P112)) A111.t112 2427 = true := by decide +kernel
theorem r113 : runT 160 A111.front (six go) A111.t113 2428 = true := by decide +kernel
theorem r114 : runT 160 A111.front (six go) A111.t114 2469 = true := by decide +kernel
theorem r115 : runT 160 A111.front (six go) A111.t115 2544 = true := by decide +kernel
theorem s116_1 : upto (fun i => go (fld 160 A111.L116 i)) 58 0 = true := by decide +kernel
theorem s116_2 : upto (fun i => go (fld 160 A111.L116 i)) 33 58 = true := by decide +kernel
theorem r116 : runT 160 A111.front (six (skipG go A111.L116 91 A111.T116 A111.P116)) A111.t116 2548 = true := by decide +kernel
theorem r117 : runT 160 A111.front (six go) A111.t117 2549 = true := by decide +kernel
theorem r118 : runT 160 A111.front (six go) A111.t118 2612 = true := by decide +kernel
theorem r119 : runT 160 A111.front (six go) A111.t119 2625 = true := by decide +kernel
theorem up108 : Part 160 A111.front (Fine six go) 0 2261 := Part.step up107 r108 (by decide +kernel)
theorem up109 : Part 160 A111.front (Fine six go) 0 2281 := Part.step up108 r109 (by decide +kernel)
theorem up110 : Part 160 A111.front (Fine six go) 0 2358 := Part.step up109 r110 (by decide +kernel)
theorem up111 : Part 160 A111.front (Fine six go) 0 2427 := Part.step up110 r111 (by decide +kernel)
theorem up112 : Part 160 A111.front (Fine six go) 0 2428 := Part.split up111 ((Goes.nil.step s112_1).step s112_2) r112 (by decide +kernel)
theorem up113 : Part 160 A111.front (Fine six go) 0 2469 := Part.step up112 r113 (by decide +kernel)
theorem up114 : Part 160 A111.front (Fine six go) 0 2544 := Part.step up113 r114 (by decide +kernel)
theorem up115 : Part 160 A111.front (Fine six go) 0 2548 := Part.step up114 r115 (by decide +kernel)
theorem up116 : Part 160 A111.front (Fine six go) 0 2549 := Part.split up115 ((Goes.nil.step s116_1).step s116_2) r116 (by decide +kernel)
theorem up117 : Part 160 A111.front (Fine six go) 0 2612 := Part.step up116 r117 (by decide +kernel)
theorem up118 : Part 160 A111.front (Fine six go) 0 2625 := Part.step up117 r118 (by decide +kernel)
theorem up119 : Part 160 A111.front (Fine six go) 0 2687 := Part.step up118 r119 (by decide +kernel)
end Karp.K11
