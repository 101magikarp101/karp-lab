import RunsA4
/-! Completions of prefixes for width 11. Each part imports the previous one, so that they build one at a time. -/
set_option maxRecDepth 1000000
set_option Elab.async false
namespace Karp.K11
theorem r28 : runT 160 A111.front (six go) A111.t28 562 = true := by decide +kernel
theorem r29 : runT 160 A111.front (six go) A111.t29 574 = true := by decide +kernel
theorem r30 : runT 160 A111.front (six go) A111.t30 603 = true := by decide +kernel
theorem r31 : runT 160 A111.front (six go) A111.t31 604 = true := by decide +kernel
theorem r32 : runT 160 A111.front (six go) A111.t32 605 = true := by decide +kernel
theorem r33 : runT 160 A111.front (six go) A111.t33 629 = true := by decide +kernel
theorem s34_1 : upto (fun i => go (fld 160 A111.L34 i)) 33 0 = true := by decide +kernel
theorem s34_2 : upto (fun i => go (fld 160 A111.L34 i)) 35 33 = true := by decide +kernel
theorem r34 : runT 160 A111.front (six (skipG go A111.L34 68 A111.T34 A111.P34)) A111.t34 638 = true := by decide +kernel
theorem r35 : runT 160 A111.front (six go) A111.t35 639 = true := by decide +kernel
theorem r36 : runT 160 A111.front (six go) A111.t36 656 = true := by decide +kernel
theorem r37 : runT 160 A111.front (six go) A111.t37 693 = true := by decide +kernel
theorem r38 : runT 160 A111.front (six go) A111.t38 831 = true := by decide +kernel
theorem r39 : runT 160 A111.front (six go) A111.t39 897 = true := by decide +kernel
theorem s40_1 : upto (fun i => go (fld 160 A111.L40 i)) 68 0 = true := by decide +kernel
theorem s40_2 : upto (fun i => go (fld 160 A111.L40 i)) 38 68 = true := by decide +kernel
theorem up28 : Part 160 A111.front (Fine six go) 0 574 := Part.step up27 r28 (by decide +kernel)
theorem up29 : Part 160 A111.front (Fine six go) 0 603 := Part.step up28 r29 (by decide +kernel)
theorem up30 : Part 160 A111.front (Fine six go) 0 604 := Part.step up29 r30 (by decide +kernel)
theorem up31 : Part 160 A111.front (Fine six go) 0 605 := Part.step up30 r31 (by decide +kernel)
theorem up32 : Part 160 A111.front (Fine six go) 0 629 := Part.step up31 r32 (by decide +kernel)
theorem up33 : Part 160 A111.front (Fine six go) 0 638 := Part.step up32 r33 (by decide +kernel)
theorem up34 : Part 160 A111.front (Fine six go) 0 639 := Part.split up33 ((Goes.nil.step s34_1).step s34_2) r34 (by decide +kernel)
theorem up35 : Part 160 A111.front (Fine six go) 0 656 := Part.step up34 r35 (by decide +kernel)
theorem up36 : Part 160 A111.front (Fine six go) 0 693 := Part.step up35 r36 (by decide +kernel)
theorem up37 : Part 160 A111.front (Fine six go) 0 831 := Part.step up36 r37 (by decide +kernel)
theorem up38 : Part 160 A111.front (Fine six go) 0 897 := Part.step up37 r38 (by decide +kernel)
theorem up39 : Part 160 A111.front (Fine six go) 0 1026 := Part.step up38 r39 (by decide +kernel)
end Karp.K11
