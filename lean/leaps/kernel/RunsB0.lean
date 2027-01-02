import SixFacts
import Six105
/-! Completions of prefixes for width 10. Each part imports the previous one, so that they build one at a time. -/
set_option maxRecDepth 1000000
set_option Elab.async false
namespace Karp.K10
theorem r0 : runT 160 B105.front chk B105.t0 0 = true := by decide +kernel
theorem r1 : runT 160 B105.front chk B105.t1 36 = true := by decide +kernel
theorem r2 : runT 160 B105.front chk B105.t2 41 = true := by decide +kernel
theorem r3 : runT 160 B105.front chk B105.t3 51 = true := by decide +kernel
theorem r4 : runT 160 B105.front chk B105.t4 53 = true := by decide +kernel
end Karp.K10
