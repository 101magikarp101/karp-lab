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
end Karp.K11
