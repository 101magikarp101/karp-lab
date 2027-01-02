import RunsA15
/-! Completions of prefixes for width 11. Each part imports the previous one, so that they build one at a time. -/
set_option maxRecDepth 1000000
set_option Elab.async false
namespace Karp.K11
theorem r127 : runT 160 A111.front (six go) A111.t127 2237 = true := by decide +kernel
theorem r128 : runT 160 A111.front (six go) A111.t128 2239 = true := by decide +kernel
theorem r129 : runT 160 A111.front (six go) A111.t129 2278 = true := by decide +kernel
theorem r130 : runT 160 A111.front (six go) A111.t130 2292 = true := by decide +kernel
theorem r131 : runT 160 A111.front (six go) A111.t131 2378 = true := by decide +kernel
theorem s132_1 : upto (fun i => go (fld 160 A111.L132 i)) 34 0 = true := by decide +kernel
theorem s132_2 : upto (fun i => go (fld 160 A111.L132 i)) 19 34 = true := by decide +kernel
theorem r132 : runT 160 A111.front (six (skipG go A111.L132 53 A111.T132 A111.P132)) A111.t132 2427 = true := by decide +kernel
theorem r133 : runT 160 A111.front (six go) A111.t133 2428 = true := by decide +kernel
theorem r134 : runT 160 A111.front (six go) A111.t134 2469 = true := by decide +kernel
theorem r135 : runT 160 A111.front (six go) A111.t135 2502 = true := by decide +kernel
theorem s136_1 : upto (fun i => go (fld 160 A111.L136 i)) 39 0 = true := by decide +kernel
theorem s136_2 : upto (fun i => go (fld 160 A111.L136 i)) 52 39 = true := by decide +kernel
theorem r136 : runT 160 A111.front (six (skipG go A111.L136 91 A111.T136 A111.P136)) A111.t136 2548 = true := by decide +kernel
theorem r137 : runT 160 A111.front (six go) A111.t137 2549 = true := by decide +kernel
theorem r138 : runT 160 A111.front (six go) A111.t138 2611 = true := by decide +kernel
theorem up127 : Part 160 A111.front (Fine six go) 0 2239 := Part.step up126 r127 (by decide +kernel)
theorem up128 : Part 160 A111.front (Fine six go) 0 2278 := Part.step up127 r128 (by decide +kernel)
theorem up129 : Part 160 A111.front (Fine six go) 0 2292 := Part.step up128 r129 (by decide +kernel)
theorem up130 : Part 160 A111.front (Fine six go) 0 2378 := Part.step up129 r130 (by decide +kernel)
theorem up131 : Part 160 A111.front (Fine six go) 0 2427 := Part.step up130 r131 (by decide +kernel)
theorem up132 : Part 160 A111.front (Fine six go) 0 2428 := Part.split up131 ((Goes.nil.step s132_1).step s132_2) r132 (by decide +kernel)
theorem up133 : Part 160 A111.front (Fine six go) 0 2469 := Part.step up132 r133 (by decide +kernel)
theorem up134 : Part 160 A111.front (Fine six go) 0 2502 := Part.step up133 r134 (by decide +kernel)
theorem up135 : Part 160 A111.front (Fine six go) 0 2548 := Part.step up134 r135 (by decide +kernel)
theorem up136 : Part 160 A111.front (Fine six go) 0 2549 := Part.split up135 ((Goes.nil.step s136_1).step s136_2) r136 (by decide +kernel)
theorem up137 : Part 160 A111.front (Fine six go) 0 2611 := Part.step up136 r137 (by decide +kernel)
theorem up138 : Part 160 A111.front (Fine six go) 0 2616 := Part.step up137 r138 (by decide +kernel)
end Karp.K11
