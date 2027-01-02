import RunsA5
/-! Completions of prefixes for width 11. Each part imports the previous one, so that they build one at a time. -/
set_option maxRecDepth 1000000
set_option Elab.async false
namespace Karp.K11
theorem r72 : runT 160 A111.front chk A111.t72 1855 = true := by decide +kernel
theorem r73 : runT 160 A111.front chk A111.t73 1856 = true := by decide +kernel
theorem r74 : runT 160 A111.front chk A111.t74 1858 = true := by decide +kernel
theorem r75 : runT 160 A111.front chk A111.t75 1861 = true := by decide +kernel
theorem r76 : runT 160 A111.front chk A111.t76 1862 = true := by decide +kernel
theorem r77 : runT 160 A111.front chk A111.t77 1876 = true := by decide +kernel
theorem r78 : runT 160 A111.front chk A111.t78 1880 = true := by decide +kernel
theorem r79 : runT 160 A111.front chk A111.t79 1890 = true := by decide +kernel
theorem r80 : runT 160 A111.front chk A111.t80 1891 = true := by decide +kernel
theorem r81 : runT 160 A111.front chk A111.t81 1892 = true := by decide +kernel
theorem r82 : runT 160 A111.front chk A111.t82 1897 = true := by decide +kernel
theorem r83 : runT 160 A111.front chk A111.t83 1906 = true := by decide +kernel
theorem q72 : Part 160 A111.front chk 0 1856 := Part.step up5 r72 (by decide +kernel)
theorem q73 : Part 160 A111.front chk 0 1858 := Part.step q72 r73 (by decide +kernel)
theorem q74 : Part 160 A111.front chk 0 1861 := Part.step q73 r74 (by decide +kernel)
theorem q75 : Part 160 A111.front chk 0 1862 := Part.step q74 r75 (by decide +kernel)
theorem q76 : Part 160 A111.front chk 0 1876 := Part.step q75 r76 (by decide +kernel)
theorem q77 : Part 160 A111.front chk 0 1880 := Part.step q76 r77 (by decide +kernel)
theorem q78 : Part 160 A111.front chk 0 1890 := Part.step q77 r78 (by decide +kernel)
theorem q79 : Part 160 A111.front chk 0 1891 := Part.step q78 r79 (by decide +kernel)
theorem q80 : Part 160 A111.front chk 0 1892 := Part.step q79 r80 (by decide +kernel)
theorem q81 : Part 160 A111.front chk 0 1897 := Part.step q80 r81 (by decide +kernel)
theorem q82 : Part 160 A111.front chk 0 1906 := Part.step q81 r82 (by decide +kernel)
theorem up6 : Part 160 A111.front chk 0 1908 := Part.step q82 r83 (by decide +kernel)
end Karp.K11
