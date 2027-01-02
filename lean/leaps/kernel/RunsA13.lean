import RunsA12
/-! Completions of prefixes for width 11. Each part imports the previous one, so that they build one at a time. -/
set_option maxRecDepth 1000000
set_option Elab.async false
namespace Karp.K11
theorem r156 : runT 160 A111.front chk A111.t156 4514 = true := by decide +kernel
theorem up13 : Part 160 A111.front chk 0 4537 := Part.step up12 r156 (by decide +kernel)
end Karp.K11
