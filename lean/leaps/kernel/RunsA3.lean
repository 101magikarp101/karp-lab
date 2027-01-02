import RunsA2
/-! Completions of prefixes for width 11. Each part imports the previous one, so that they build one at a time. -/
set_option maxRecDepth 1000000
set_option Elab.async false
namespace Karp.K11
theorem r36 : runT 160 A111.front chk A111.t36 1588 = true := by decide +kernel
theorem r37 : runT 160 A111.front chk A111.t37 1592 = true := by decide +kernel
theorem r38 : runT 160 A111.front chk A111.t38 1593 = true := by decide +kernel
theorem r39 : runT 160 A111.front chk A111.t39 1599 = true := by decide +kernel
theorem r40 : runT 160 A111.front chk A111.t40 1600 = true := by decide +kernel
theorem r41 : runT 160 A111.front chk A111.t41 1604 = true := by decide +kernel
theorem r42 : runT 160 A111.front chk A111.t42 1611 = true := by decide +kernel
theorem r43 : runT 160 A111.front chk A111.t43 1612 = true := by decide +kernel
theorem r44 : runT 160 A111.front chk A111.t44 1616 = true := by decide +kernel
theorem r45 : runT 160 A111.front chk A111.t45 1617 = true := by decide +kernel
theorem r46 : runT 160 A111.front chk A111.t46 1618 = true := by decide +kernel
theorem r47 : runT 160 A111.front chk A111.t47 1619 = true := by decide +kernel
end Karp.K11
