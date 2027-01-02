import RunsA7
/-! Completions of prefixes for width 11. Each part imports the previous one, so that they build one at a time. -/
set_option maxRecDepth 1000000
set_option Elab.async false
namespace Karp.K11
theorem r96 : runT 160 A111.front chk A111.t96 2134 = true := by decide +kernel
theorem r97 : runT 160 A111.front chk A111.t97 2161 = true := by decide +kernel
theorem r98 : runT 160 A111.front chk A111.t98 2225 = true := by decide +kernel
theorem r99 : runT 160 A111.front chk A111.t99 2237 = true := by decide +kernel
theorem r100 : runT 160 A111.front chk A111.t100 2276 = true := by decide +kernel
theorem r101 : runT 160 A111.front chk A111.t101 2292 = true := by decide +kernel
theorem r102 : runT 160 A111.front chk A111.t102 2399 = true := by decide +kernel
theorem r103 : runT 160 A111.front chk A111.t103 2427 = true := by decide +kernel
theorem r104 : runT 160 A111.front chk A111.t104 2436 = true := by decide +kernel
theorem r105 : runT 160 A111.front chk A111.t105 2491 = true := by decide +kernel
theorem r106 : runT 160 A111.front chk A111.t106 2548 = true := by decide +kernel
theorem r107 : runT 160 A111.front chk A111.t107 2549 = true := by decide +kernel
theorem q96 : Part 160 A111.front chk 0 2161 := Part.step up7 r96 (by decide +kernel)
theorem q97 : Part 160 A111.front chk 0 2225 := Part.step q96 r97 (by decide +kernel)
theorem q98 : Part 160 A111.front chk 0 2237 := Part.step q97 r98 (by decide +kernel)
theorem q99 : Part 160 A111.front chk 0 2276 := Part.step q98 r99 (by decide +kernel)
theorem q100 : Part 160 A111.front chk 0 2292 := Part.step q99 r100 (by decide +kernel)
theorem q101 : Part 160 A111.front chk 0 2399 := Part.step q100 r101 (by decide +kernel)
theorem q102 : Part 160 A111.front chk 0 2427 := Part.step q101 r102 (by decide +kernel)
theorem q103 : Part 160 A111.front chk 0 2436 := Part.step q102 r103 (by decide +kernel)
theorem q104 : Part 160 A111.front chk 0 2491 := Part.step q103 r104 (by decide +kernel)
theorem q105 : Part 160 A111.front chk 0 2548 := Part.step q104 r105 (by decide +kernel)
theorem q106 : Part 160 A111.front chk 0 2549 := Part.step q105 r106 (by decide +kernel)
theorem up8 : Part 160 A111.front chk 0 2615 := Part.step q106 r107 (by decide +kernel)
end Karp.K11
