import RunsA9
/-! Completions of prefixes for width 11. Each part imports the previous one, so that they build one at a time. -/
set_option maxRecDepth 1000000
set_option Elab.async false
namespace Karp.K11
theorem s81_1 : upto (fun i => go (fld 160 A111.L81 i)) 48 0 = true := by decide +kernel
theorem s81_2 : upto (fun i => go (fld 160 A111.L81 i)) 75 48 = true := by decide +kernel
theorem s81_3 : upto (fun i => go (fld 160 A111.L81 i)) 21 123 = true := by decide +kernel
theorem r81 : runT 160 A111.front (six (skipG go A111.L81 144 A111.T81 A111.P81)) A111.t81 1861 = true := by decide +kernel
theorem r82 : runT 160 A111.front (six go) A111.t82 1862 = true := by decide +kernel
theorem s83_1 : upto (fun i => go (fld 160 A111.L83 i)) 48 0 = true := by decide +kernel
theorem s83_2 : upto (fun i => go (fld 160 A111.L83 i)) 17 48 = true := by decide +kernel
theorem r83 : runT 160 A111.front (six (skipG go A111.L83 65 A111.T83 A111.P83)) A111.t83 1876 = true := by decide +kernel
theorem r84 : runT 160 A111.front (six go) A111.t84 1877 = true := by decide +kernel
theorem s85_1 : upto (fun i => go (fld 160 A111.L85 i)) 52 0 = true := by decide +kernel
theorem s85_2 : upto (fun i => go (fld 160 A111.L85 i)) 56 52 = true := by decide +kernel
theorem s85_3 : upto (fun i => go (fld 160 A111.L85 i)) 22 108 = true := by decide +kernel
theorem r85 : runT 160 A111.front (six (skipG go A111.L85 130 A111.T85 A111.P85)) A111.t85 1890 = true := by decide +kernel
theorem s86_1 : upto (fun i => go (fld 160 A111.L86 i)) 58 0 = true := by decide +kernel
theorem s86_2 : upto (fun i => go (fld 160 A111.L86 i)) 14 58 = true := by decide +kernel
theorem r86 : runT 160 A111.front (six (skipG go A111.L86 72 A111.T86 A111.P86)) A111.t86 1891 = true := by decide +kernel
theorem up81 : Part 160 A111.front (Fine six go) 0 1862 := Part.split up80 (((Goes.nil.step s81_1).step s81_2).step s81_3) r81 (by decide +kernel)
theorem up82 : Part 160 A111.front (Fine six go) 0 1876 := Part.step up81 r82 (by decide +kernel)
theorem up83 : Part 160 A111.front (Fine six go) 0 1877 := Part.split up82 ((Goes.nil.step s83_1).step s83_2) r83 (by decide +kernel)
theorem up84 : Part 160 A111.front (Fine six go) 0 1890 := Part.step up83 r84 (by decide +kernel)
theorem up85 : Part 160 A111.front (Fine six go) 0 1891 := Part.split up84 (((Goes.nil.step s85_1).step s85_2).step s85_3) r85 (by decide +kernel)
theorem up86 : Part 160 A111.front (Fine six go) 0 1892 := Part.split up85 ((Goes.nil.step s86_1).step s86_2) r86 (by decide +kernel)
end Karp.K11
