import RunsA2
/-! Completions of prefixes for width 11. Each part imports the previous one, so that they build one at a time. -/
set_option maxRecDepth 1000000
set_option Elab.async false
namespace Karp.K11
theorem r14 : runT 160 A111.front (six go) A111.t14 383 = true := by decide +kernel
theorem r15 : runT 160 A111.front (six go) A111.t15 385 = true := by decide +kernel
theorem r16 : runT 160 A111.front (six go) A111.t16 387 = true := by decide +kernel
theorem r17 : runT 160 A111.front (six go) A111.t17 389 = true := by decide +kernel
theorem s18_1 : upto (fun i => go (fld 160 A111.L18 i)) 73 0 = true := by decide +kernel
theorem s18_2 : upto (fun i => go (fld 160 A111.L18 i)) 58 73 = true := by decide +kernel
theorem r18 : runT 160 A111.front (six (skipG go A111.L18 131 A111.T18 A111.P18)) A111.t18 394 = true := by decide +kernel
theorem r19 : runT 160 A111.front (six go) A111.t19 395 = true := by decide +kernel
theorem r20 : runT 160 A111.front (six go) A111.t20 408 = true := by decide +kernel
theorem r21 : runT 160 A111.front (six go) A111.t21 436 = true := by decide +kernel
theorem r22 : runT 160 A111.front (six go) A111.t22 449 = true := by decide +kernel
theorem r23 : runT 160 A111.front (six go) A111.t23 463 = true := by decide +kernel
theorem r24 : runT 160 A111.front (six go) A111.t24 548 = true := by decide +kernel
theorem r25 : runT 160 A111.front (six go) A111.t25 574 = true := by decide +kernel
theorem r26 : runT 160 A111.front (six go) A111.t26 604 = true := by decide +kernel
theorem r27 : runT 160 A111.front (six go) A111.t27 605 = true := by decide +kernel
theorem up14 : Part 160 A111.front (Fine six go) 0 385 := Part.step up13 r14 (by decide +kernel)
theorem up15 : Part 160 A111.front (Fine six go) 0 387 := Part.step up14 r15 (by decide +kernel)
theorem up16 : Part 160 A111.front (Fine six go) 0 389 := Part.step up15 r16 (by decide +kernel)
theorem up17 : Part 160 A111.front (Fine six go) 0 394 := Part.step up16 r17 (by decide +kernel)
theorem up18 : Part 160 A111.front (Fine six go) 0 395 := Part.split up17 ((Goes.nil.step s18_1).step s18_2) r18 (by decide +kernel)
theorem up19 : Part 160 A111.front (Fine six go) 0 408 := Part.step up18 r19 (by decide +kernel)
theorem up20 : Part 160 A111.front (Fine six go) 0 436 := Part.step up19 r20 (by decide +kernel)
theorem up21 : Part 160 A111.front (Fine six go) 0 449 := Part.step up20 r21 (by decide +kernel)
theorem up22 : Part 160 A111.front (Fine six go) 0 463 := Part.step up21 r22 (by decide +kernel)
theorem up23 : Part 160 A111.front (Fine six go) 0 548 := Part.step up22 r23 (by decide +kernel)
theorem up24 : Part 160 A111.front (Fine six go) 0 574 := Part.step up23 r24 (by decide +kernel)
theorem up25 : Part 160 A111.front (Fine six go) 0 604 := Part.step up24 r25 (by decide +kernel)
theorem up26 : Part 160 A111.front (Fine six go) 0 605 := Part.step up25 r26 (by decide +kernel)
theorem up27 : Part 160 A111.front (Fine six go) 0 631 := Part.step up26 r27 (by decide +kernel)
end Karp.K11
