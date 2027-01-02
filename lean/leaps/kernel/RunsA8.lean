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
end Karp.K11
