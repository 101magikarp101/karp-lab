import RunsA10
/-! Completions of prefixes for width 11. Each part imports the previous one, so that they build one at a time. -/
set_option maxRecDepth 1000000
set_option Elab.async false
namespace Karp.K11
theorem r85 : runT 160 A111.front (six go) A111.t85 1767 = true := by decide +kernel
theorem r86 : runT 160 A111.front (six go) A111.t86 1772 = true := by decide +kernel
theorem r87 : runT 160 A111.front (six go) A111.t87 1773 = true := by decide +kernel
theorem r88 : runT 160 A111.front (six go) A111.t88 1797 = true := by decide +kernel
theorem r89 : runT 160 A111.front (six go) A111.t89 1850 = true := by decide +kernel
theorem s90_1 : upto (fun i => go (fld 160 A111.L90 i)) 35 0 = true := by decide +kernel
theorem s90_2 : upto (fun i => go (fld 160 A111.L90 i)) 29 35 = true := by decide +kernel
theorem s90_3 : upto (fun i => go (fld 160 A111.L90 i)) 41 64 = true := by decide +kernel
theorem s90_4 : upto (fun i => go (fld 160 A111.L90 i)) 64 105 = true := by decide +kernel
theorem r90 : runT 160 A111.front (six (skipG go A111.L90 169 A111.T90 A111.P90)) A111.t90 1851 = true := by decide +kernel
theorem s91_1 : upto (fun i => go (fld 160 A111.L91 i)) 4 0 = true := by decide +kernel
theorem s91_2 : upto (fun i => go (fld 160 A111.L91 i)) 6 4 = true := by decide +kernel
theorem s91_3 : upto (fun i => go (fld 160 A111.L91 i)) 8 10 = true := by decide +kernel
theorem s91_4 : upto (fun i => go (fld 160 A111.L91 i)) 7 18 = true := by decide +kernel
theorem s91_5 : upto (fun i => go (fld 160 A111.L91 i)) 4 25 = true := by decide +kernel
theorem r91 : runT 160 A111.front (six (skipG go A111.L91 29 A111.T91 A111.P91)) A111.t91 1852 = true := by decide +kernel
theorem up85 : Part 160 A111.front (Fine six go) 0 1772 := Part.step up84 r85 (by decide +kernel)
theorem up86 : Part 160 A111.front (Fine six go) 0 1773 := Part.step up85 r86 (by decide +kernel)
theorem up87 : Part 160 A111.front (Fine six go) 0 1797 := Part.step up86 r87 (by decide +kernel)
theorem up88 : Part 160 A111.front (Fine six go) 0 1850 := Part.step up87 r88 (by decide +kernel)
theorem up89 : Part 160 A111.front (Fine six go) 0 1851 := Part.step up88 r89 (by decide +kernel)
theorem up90 : Part 160 A111.front (Fine six go) 0 1852 := Part.split up89 ((((Goes.nil.step s90_1).step s90_2).step s90_3).step s90_4) r90 (by decide +kernel)
theorem up91 : Part 160 A111.front (Fine six go) 0 1853 := Part.split up90 (((((Goes.nil.step s91_1).step s91_2).step s91_3).step s91_4).step s91_5) r91 (by decide +kernel)
end Karp.K11
