import RunsA6
/-! Completions of prefixes for width 11. Each part imports the previous one, so that they build one at a time. -/
set_option maxRecDepth 1000000
set_option Elab.async false
namespace Karp.K11
theorem r54 : runT 160 A111.front (six go) A111.t54 1622 = true := by decide +kernel
theorem s55_1 : upto (fun i => go (fld 160 A111.L55 i)) 26 0 = true := by decide +kernel
theorem s55_2 : upto (fun i => go (fld 160 A111.L55 i)) 37 26 = true := by decide +kernel
theorem r55 : runT 160 A111.front (six (skipG go A111.L55 63 A111.T55 A111.P55)) A111.t55 1627 = true := by decide +kernel
theorem r56 : runT 160 A111.front (six go) A111.t56 1628 = true := by decide +kernel
theorem r57 : runT 160 A111.front (six go) A111.t57 1632 = true := by decide +kernel
theorem s58_1 : upto (fun i => go (fld 160 A111.L58 i)) 60 0 = true := by decide +kernel
theorem s58_2 : upto (fun i => go (fld 160 A111.L58 i)) 4 60 = true := by decide +kernel
theorem r58 : runT 160 A111.front (six (skipG go A111.L58 64 A111.T58 A111.P58)) A111.t58 1633 = true := by decide +kernel
theorem r59 : runT 160 A111.front (six go) A111.t59 1634 = true := by decide +kernel
theorem r60 : runT 160 A111.front (six go) A111.t60 1643 = true := by decide +kernel
theorem s61_1 : upto (fun i => go (fld 160 A111.L61 i)) 55 0 = true := by decide +kernel
theorem s61_2 : upto (fun i => go (fld 160 A111.L61 i)) 89 55 = true := by decide +kernel
theorem r61 : runT 160 A111.front (six (skipG go A111.L61 144 A111.T61 A111.P61)) A111.t61 1646 = true := by decide +kernel
theorem r62 : runT 160 A111.front (six go) A111.t62 1647 = true := by decide +kernel
theorem r63 : runT 160 A111.front (six go) A111.t63 1670 = true := by decide +kernel
theorem up54 : Part 160 A111.front (Fine six go) 0 1627 := Part.step up53 r54 (by decide +kernel)
theorem up55 : Part 160 A111.front (Fine six go) 0 1628 := Part.split up54 ((Goes.nil.step s55_1).step s55_2) r55 (by decide +kernel)
theorem up56 : Part 160 A111.front (Fine six go) 0 1632 := Part.step up55 r56 (by decide +kernel)
theorem up57 : Part 160 A111.front (Fine six go) 0 1633 := Part.step up56 r57 (by decide +kernel)
theorem up58 : Part 160 A111.front (Fine six go) 0 1634 := Part.split up57 ((Goes.nil.step s58_1).step s58_2) r58 (by decide +kernel)
theorem up59 : Part 160 A111.front (Fine six go) 0 1643 := Part.step up58 r59 (by decide +kernel)
theorem up60 : Part 160 A111.front (Fine six go) 0 1646 := Part.step up59 r60 (by decide +kernel)
theorem up61 : Part 160 A111.front (Fine six go) 0 1647 := Part.split up60 ((Goes.nil.step s61_1).step s61_2) r61 (by decide +kernel)
theorem up62 : Part 160 A111.front (Fine six go) 0 1670 := Part.step up61 r62 (by decide +kernel)
theorem up63 : Part 160 A111.front (Fine six go) 0 1682 := Part.step up62 r63 (by decide +kernel)
end Karp.K11
