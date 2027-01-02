import RunsA3
/-! Completions of prefixes for width 11. Each part imports the previous one, so that they build one at a time. -/
set_option maxRecDepth 1000000
set_option Elab.async false
namespace Karp.K11
theorem r28 : runT 160 A111.front (six go) A111.t28 631 = true := by decide +kernel
theorem s29_1 : upto (fun i => go (fld 160 A111.L29 i)) 38 0 = true := by decide +kernel
theorem s29_2 : upto (fun i => go (fld 160 A111.L29 i)) 30 38 = true := by decide +kernel
theorem r29 : runT 160 A111.front (six (skipG go A111.L29 68 A111.T29 A111.P29)) A111.t29 638 = true := by decide +kernel
theorem r30 : runT 160 A111.front (six go) A111.t30 639 = true := by decide +kernel
theorem r31 : runT 160 A111.front (six go) A111.t31 658 = true := by decide +kernel
theorem r32 : runT 160 A111.front (six go) A111.t32 831 = true := by decide +kernel
theorem r33 : runT 160 A111.front (six go) A111.t33 942 = true := by decide +kernel
theorem s34_1 : upto (fun i => go (fld 160 A111.L34 i)) 83 0 = true := by decide +kernel
theorem s34_2 : upto (fun i => go (fld 160 A111.L34 i)) 23 83 = true := by decide +kernel
theorem r34 : runT 160 A111.front (six (skipG go A111.L34 106 A111.T34 A111.P34)) A111.t34 1026 = true := by decide +kernel
theorem r35 : runT 160 A111.front (six go) A111.t35 1027 = true := by decide +kernel
theorem s36_1 : upto (fun i => go (fld 160 A111.L36 i)) 61 0 = true := by decide +kernel
theorem s36_2 : upto (fun i => go (fld 160 A111.L36 i)) 35 61 = true := by decide +kernel
theorem r36 : runT 160 A111.front (six (skipG go A111.L36 96 A111.T36 A111.P36)) A111.t36 1035 = true := by decide +kernel
theorem r37 : runT 160 A111.front (six go) A111.t37 1036 = true := by decide +kernel
theorem up28 : Part 160 A111.front (Fine six go) 0 638 := Part.step up27 r28 (by decide +kernel)
theorem up29 : Part 160 A111.front (Fine six go) 0 639 := Part.split up28 ((Goes.nil.step s29_1).step s29_2) r29 (by decide +kernel)
theorem up30 : Part 160 A111.front (Fine six go) 0 658 := Part.step up29 r30 (by decide +kernel)
theorem up31 : Part 160 A111.front (Fine six go) 0 831 := Part.step up30 r31 (by decide +kernel)
theorem up32 : Part 160 A111.front (Fine six go) 0 942 := Part.step up31 r32 (by decide +kernel)
theorem up33 : Part 160 A111.front (Fine six go) 0 1026 := Part.step up32 r33 (by decide +kernel)
theorem up34 : Part 160 A111.front (Fine six go) 0 1027 := Part.split up33 ((Goes.nil.step s34_1).step s34_2) r34 (by decide +kernel)
theorem up35 : Part 160 A111.front (Fine six go) 0 1035 := Part.step up34 r35 (by decide +kernel)
theorem up36 : Part 160 A111.front (Fine six go) 0 1036 := Part.split up35 ((Goes.nil.step s36_1).step s36_2) r36 (by decide +kernel)
theorem up37 : Part 160 A111.front (Fine six go) 0 1308 := Part.step up36 r37 (by decide +kernel)
end Karp.K11
