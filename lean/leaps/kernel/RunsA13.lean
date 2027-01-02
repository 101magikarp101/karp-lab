import RunsA12
/-! Completions of prefixes for width 11. Each part imports the previous one, so that they build one at a time. -/
set_option maxRecDepth 1000000
set_option Elab.async false
namespace Karp.K11
theorem s99_2 : upto (fun i => go (fld 160 A111.L99 i)) 32 33 = true := by decide +kernel
theorem r99 : runT 160 A111.front (six (skipG go A111.L99 65 A111.T99 A111.P99)) A111.t99 1876 = true := by decide +kernel
theorem r100 : runT 160 A111.front (six go) A111.t100 1877 = true := by decide +kernel
theorem s101_1 : upto (fun i => go (fld 160 A111.L101 i)) 39 0 = true := by decide +kernel
theorem s101_2 : upto (fun i => go (fld 160 A111.L101 i)) 32 39 = true := by decide +kernel
theorem s101_3 : upto (fun i => go (fld 160 A111.L101 i)) 54 71 = true := by decide +kernel
theorem s101_4 : upto (fun i => go (fld 160 A111.L101 i)) 5 125 = true := by decide +kernel
theorem r101 : runT 160 A111.front (six (skipG go A111.L101 130 A111.T101 A111.P101)) A111.t101 1890 = true := by decide +kernel
theorem s102_1 : upto (fun i => go (fld 160 A111.L102 i)) 38 0 = true := by decide +kernel
theorem s102_2 : upto (fun i => go (fld 160 A111.L102 i)) 34 38 = true := by decide +kernel
theorem r102 : runT 160 A111.front (six (skipG go A111.L102 72 A111.T102 A111.P102)) A111.t102 1891 = true := by decide +kernel
theorem r103 : runT 160 A111.front (six go) A111.t103 1892 = true := by decide +kernel
theorem r104 : runT 160 A111.front (six go) A111.t104 1895 = true := by decide +kernel
theorem r105 : runT 160 A111.front (six go) A111.t105 1899 = true := by decide +kernel
theorem r106 : runT 160 A111.front (six go) A111.t106 1906 = true := by decide +kernel
theorem s107_1 : upto (fun i => go (fld 160 A111.L107 i)) 63 0 = true := by decide +kernel
theorem up99 : Part 160 A111.front (Fine six go) 0 1877 := Part.split up98 ((Goes.nil.step s99_1).step s99_2) r99 (by decide +kernel)
theorem up100 : Part 160 A111.front (Fine six go) 0 1890 := Part.step up99 r100 (by decide +kernel)
theorem up101 : Part 160 A111.front (Fine six go) 0 1891 := Part.split up100 ((((Goes.nil.step s101_1).step s101_2).step s101_3).step s101_4) r101 (by decide +kernel)
theorem up102 : Part 160 A111.front (Fine six go) 0 1892 := Part.split up101 ((Goes.nil.step s102_1).step s102_2) r102 (by decide +kernel)
theorem up103 : Part 160 A111.front (Fine six go) 0 1895 := Part.step up102 r103 (by decide +kernel)
theorem up104 : Part 160 A111.front (Fine six go) 0 1899 := Part.step up103 r104 (by decide +kernel)
theorem up105 : Part 160 A111.front (Fine six go) 0 1906 := Part.step up104 r105 (by decide +kernel)
theorem up106 : Part 160 A111.front (Fine six go) 0 1908 := Part.step up105 r106 (by decide +kernel)
end Karp.K11
