import RunsA9
/-! Completions of prefixes for width 11. Each part imports the previous one, so that they build one at a time. -/
set_option maxRecDepth 1000000
set_option Elab.async false
namespace Karp.K11
theorem s81_0 : allC go A111.g81_0 = true := by decide +kernel
theorem s81_1 : allC go A111.g81_1 = true := by decide +kernel
theorem s81_2 : allC go A111.g81_2 = true := by decide +kernel
theorem r81 : runT 160 A111.front (six (skipG go A111.g81)) A111.t81 1861 = true := by decide +kernel
theorem r82 : runT 160 A111.front (six go) A111.t82 1862 = true := by decide +kernel
theorem s83_0 : allC go A111.g83_0 = true := by decide +kernel
theorem s83_1 : allC go A111.g83_1 = true := by decide +kernel
theorem r83 : runT 160 A111.front (six (skipG go A111.g83)) A111.t83 1876 = true := by decide +kernel
theorem r84 : runT 160 A111.front (six go) A111.t84 1877 = true := by decide +kernel
theorem s85_0 : allC go A111.g85_0 = true := by decide +kernel
theorem s85_1 : allC go A111.g85_1 = true := by decide +kernel
theorem s85_2 : allC go A111.g85_2 = true := by decide +kernel
theorem r85 : runT 160 A111.front (six (skipG go A111.g85)) A111.t85 1890 = true := by decide +kernel
theorem s86_0 : allC go A111.g86_0 = true := by decide +kernel
theorem s86_1 : allC go A111.g86_1 = true := by decide +kernel
theorem r86 : runT 160 A111.front (six (skipG go A111.g86)) A111.t86 1891 = true := by decide +kernel
theorem up81 : Part 160 A111.front (Fine six go) 0 1862 := Part.split up80 A111.g81 (allC.cons s81_0 (allC.cons s81_1 (allC.cons s81_2 allC.nil))) r81 (by decide +kernel)
theorem up82 : Part 160 A111.front (Fine six go) 0 1876 := Part.step up81 r82 (by decide +kernel)
theorem up83 : Part 160 A111.front (Fine six go) 0 1877 := Part.split up82 A111.g83 (allC.cons s83_0 (allC.cons s83_1 allC.nil)) r83 (by decide +kernel)
theorem up84 : Part 160 A111.front (Fine six go) 0 1890 := Part.step up83 r84 (by decide +kernel)
theorem up85 : Part 160 A111.front (Fine six go) 0 1891 := Part.split up84 A111.g85 (allC.cons s85_0 (allC.cons s85_1 (allC.cons s85_2 allC.nil))) r85 (by decide +kernel)
theorem up86 : Part 160 A111.front (Fine six go) 0 1892 := Part.split up85 A111.g86 (allC.cons s86_0 (allC.cons s86_1 allC.nil)) r86 (by decide +kernel)
end Karp.K11
