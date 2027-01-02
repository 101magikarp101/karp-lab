import RunsA6
/-! Completions of prefixes for width 11. Each part imports the previous one, so that they build one at a time. -/
set_option maxRecDepth 1000000
set_option Elab.async false
namespace Karp.K11
theorem r54 : runT 160 A111.front (six go) A111.t54 1622 = true := by decide +kernel
theorem s55_0 : allC go A111.g55_0 = true := by decide +kernel
theorem s55_1 : allC go A111.g55_1 = true := by decide +kernel
theorem r55 : runT 160 A111.front (six (skipG go A111.g55)) A111.t55 1627 = true := by decide +kernel
theorem r56 : runT 160 A111.front (six go) A111.t56 1628 = true := by decide +kernel
theorem r57 : runT 160 A111.front (six go) A111.t57 1632 = true := by decide +kernel
theorem s58_0 : allC go A111.g58_0 = true := by decide +kernel
theorem s58_1 : allC go A111.g58_1 = true := by decide +kernel
theorem r58 : runT 160 A111.front (six (skipG go A111.g58)) A111.t58 1633 = true := by decide +kernel
theorem r59 : runT 160 A111.front (six go) A111.t59 1634 = true := by decide +kernel
theorem r60 : runT 160 A111.front (six go) A111.t60 1643 = true := by decide +kernel
theorem s61_0 : allC go A111.g61_0 = true := by decide +kernel
theorem s61_1 : allC go A111.g61_1 = true := by decide +kernel
theorem r61 : runT 160 A111.front (six (skipG go A111.g61)) A111.t61 1646 = true := by decide +kernel
theorem r62 : runT 160 A111.front (six go) A111.t62 1647 = true := by decide +kernel
theorem r63 : runT 160 A111.front (six go) A111.t63 1670 = true := by decide +kernel
theorem up54 : Part 160 A111.front (Fine six go) 0 1627 := Part.step up53 r54 (by decide +kernel)
theorem up55 : Part 160 A111.front (Fine six go) 0 1628 := Part.split up54 A111.g55 (allC.cons s55_0 (allC.cons s55_1 allC.nil)) r55 (by decide +kernel)
theorem up56 : Part 160 A111.front (Fine six go) 0 1632 := Part.step up55 r56 (by decide +kernel)
theorem up57 : Part 160 A111.front (Fine six go) 0 1633 := Part.step up56 r57 (by decide +kernel)
theorem up58 : Part 160 A111.front (Fine six go) 0 1634 := Part.split up57 A111.g58 (allC.cons s58_0 (allC.cons s58_1 allC.nil)) r58 (by decide +kernel)
theorem up59 : Part 160 A111.front (Fine six go) 0 1643 := Part.step up58 r59 (by decide +kernel)
theorem up60 : Part 160 A111.front (Fine six go) 0 1646 := Part.step up59 r60 (by decide +kernel)
theorem up61 : Part 160 A111.front (Fine six go) 0 1647 := Part.split up60 A111.g61 (allC.cons s61_0 (allC.cons s61_1 allC.nil)) r61 (by decide +kernel)
theorem up62 : Part 160 A111.front (Fine six go) 0 1670 := Part.step up61 r62 (by decide +kernel)
theorem up63 : Part 160 A111.front (Fine six go) 0 1682 := Part.step up62 r63 (by decide +kernel)
end Karp.K11
