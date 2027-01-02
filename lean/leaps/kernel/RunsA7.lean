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
theorem q84 : Part 160 A111.front chk 0 1909 := Part.step up6 r84 (by decide +kernel)
theorem q85 : Part 160 A111.front chk 0 1932 := Part.step q84 r85 (by decide +kernel)
theorem q86 : Part 160 A111.front chk 0 1933 := Part.step q85 r86 (by decide +kernel)
theorem q87 : Part 160 A111.front chk 0 1959 := Part.step q86 r87 (by decide +kernel)
theorem q88 : Part 160 A111.front chk 0 1994 := Part.step q87 r88 (by decide +kernel)
theorem q89 : Part 160 A111.front chk 0 1995 := Part.step q88 r89 (by decide +kernel)
theorem q90 : Part 160 A111.front chk 0 2043 := Part.step q89 r90 (by decide +kernel)
theorem q91 : Part 160 A111.front chk 0 2052 := Part.step q90 r91 (by decide +kernel)
theorem q92 : Part 160 A111.front chk 0 2056 := Part.step q91 r92 (by decide +kernel)
theorem q93 : Part 160 A111.front chk 0 2061 := Part.step q92 r93 (by decide +kernel)
theorem q94 : Part 160 A111.front chk 0 2077 := Part.step q93 r94 (by decide +kernel)
theorem up7 : Part 160 A111.front chk 0 2134 := Part.step q94 r95 (by decide +kernel)
end Karp.K11
