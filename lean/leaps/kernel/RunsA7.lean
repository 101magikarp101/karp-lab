import RunsA6
/-! Completions of prefixes for width 11. Each part imports the previous one, so that they build one at a time. -/
set_option maxRecDepth 1000000
set_option Elab.async false
namespace Karp.K11
theorem r84 : runT 160 A111.front chk A111.t84 1908 = true := by decide +kernel
theorem r85 : runT 160 A111.front chk A111.t85 1909 = true := by decide +kernel
theorem r86 : runT 160 A111.front chk A111.t86 1932 = true := by decide +kernel
theorem r87 : runT 160 A111.front chk A111.t87 1933 = true := by decide +kernel
theorem r88 : runT 160 A111.front chk A111.t88 1959 = true := by decide +kernel
theorem r89 : runT 160 A111.front chk A111.t89 1994 = true := by decide +kernel
theorem r90 : runT 160 A111.front chk A111.t90 1995 = true := by decide +kernel
theorem r91 : runT 160 A111.front chk A111.t91 2043 = true := by decide +kernel
theorem r92 : runT 160 A111.front chk A111.t92 2052 = true := by decide +kernel
theorem r93 : runT 160 A111.front chk A111.t93 2056 = true := by decide +kernel
theorem r94 : runT 160 A111.front chk A111.t94 2061 = true := by decide +kernel
theorem r95 : runT 160 A111.front chk A111.t95 2077 = true := by decide +kernel
end Karp.K11
