import RunsA7
/-! Completions of prefixes for width 11. Each part imports the previous one, so that they build one at a time. -/
set_option maxRecDepth 1000000
set_option Elab.async false
namespace Karp.K11
theorem s59_2 : upto (fun i => go (fld 160 A111.L59 i)) 57 48 = true := by decide +kernel
theorem r59 : runT 160 A111.front (six (skipG go A111.L59 105 A111.T59 A111.P59)) A111.t59 1616 = true := by decide +kernel
theorem r60 : runT 160 A111.front (six go) A111.t60 1617 = true := by decide +kernel
theorem s61_1 : upto (fun i => go (fld 160 A111.L61 i)) 40 0 = true := by decide +kernel
theorem s61_2 : upto (fun i => go (fld 160 A111.L61 i)) 47 40 = true := by decide +kernel
theorem s61_3 : upto (fun i => go (fld 160 A111.L61 i)) 48 87 = true := by decide +kernel
theorem r61 : runT 160 A111.front (six (skipG go A111.L61 135 A111.T61 A111.P61)) A111.t61 1618 = true := by decide +kernel
theorem r62 : runT 160 A111.front (six go) A111.t62 1619 = true := by decide +kernel
theorem s63_1 : upto (fun i => go (fld 160 A111.L63 i)) 32 0 = true := by decide +kernel
theorem s63_2 : upto (fun i => go (fld 160 A111.L63 i)) 44 32 = true := by decide +kernel
theorem s63_3 : upto (fun i => go (fld 160 A111.L63 i)) 55 76 = true := by decide +kernel
theorem s63_4 : upto (fun i => go (fld 160 A111.L63 i)) 23 131 = true := by decide +kernel
theorem r63 : runT 160 A111.front (six (skipG go A111.L63 154 A111.T63 A111.P63)) A111.t63 1621 = true := by decide +kernel
theorem r64 : runT 160 A111.front (six go) A111.t64 1622 = true := by decide +kernel
theorem s65_1 : upto (fun i => go (fld 160 A111.L65 i)) 19 0 = true := by decide +kernel
theorem s65_2 : upto (fun i => go (fld 160 A111.L65 i)) 44 19 = true := by decide +kernel
theorem up59 : Part 160 A111.front (Fine six go) 0 1617 := Part.split up58 ((Goes.nil.step s59_1).step s59_2) r59 (by decide +kernel)
theorem up60 : Part 160 A111.front (Fine six go) 0 1618 := Part.step up59 r60 (by decide +kernel)
theorem up61 : Part 160 A111.front (Fine six go) 0 1619 := Part.split up60 (((Goes.nil.step s61_1).step s61_2).step s61_3) r61 (by decide +kernel)
theorem up62 : Part 160 A111.front (Fine six go) 0 1621 := Part.step up61 r62 (by decide +kernel)
theorem up63 : Part 160 A111.front (Fine six go) 0 1622 := Part.split up62 ((((Goes.nil.step s63_1).step s63_2).step s63_3).step s63_4) r63 (by decide +kernel)
theorem up64 : Part 160 A111.front (Fine six go) 0 1627 := Part.step up63 r64 (by decide +kernel)
end Karp.K11
