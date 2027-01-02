import RunsA3
/-! Completions of prefixes for width 11. Each part imports the previous one, so that they build one at a time. -/
set_option maxRecDepth 1000000
set_option Elab.async false
namespace Karp.K11
theorem s16_1 : upto (fun i => go (fld 160 A111.L16 i)) 61 0 = true := by decide +kernel
theorem s16_2 : upto (fun i => go (fld 160 A111.L16 i)) 17 61 = true := by decide +kernel
theorem r16 : runT 160 A111.front (six (skipG go A111.L16 78 A111.T16 A111.P16)) A111.t16 385 = true := by decide +kernel
theorem r17 : runT 160 A111.front (six go) A111.t17 386 = true := by decide +kernel
theorem r18 : runT 160 A111.front (six go) A111.t18 389 = true := by decide +kernel
theorem r19 : runT 160 A111.front (six go) A111.t19 390 = true := by decide +kernel
theorem s20_1 : upto (fun i => go (fld 160 A111.L20 i)) 72 0 = true := by decide +kernel
theorem s20_2 : upto (fun i => go (fld 160 A111.L20 i)) 59 72 = true := by decide +kernel
theorem r20 : runT 160 A111.front (six (skipG go A111.L20 131 A111.T20 A111.P20)) A111.t20 394 = true := by decide +kernel
theorem r21 : runT 160 A111.front (six go) A111.t21 395 = true := by decide +kernel
theorem r22 : runT 160 A111.front (six go) A111.t22 405 = true := by decide +kernel
theorem r23 : runT 160 A111.front (six go) A111.t23 416 = true := by decide +kernel
theorem r24 : runT 160 A111.front (six go) A111.t24 440 = true := by decide +kernel
theorem r25 : runT 160 A111.front (six go) A111.t25 449 = true := by decide +kernel
theorem r26 : runT 160 A111.front (six go) A111.t26 457 = true := by decide +kernel
theorem r27 : runT 160 A111.front (six go) A111.t27 467 = true := by decide +kernel
theorem up16 : Part 160 A111.front (Fine six go) 0 386 := Part.split up15 ((Goes.nil.step s16_1).step s16_2) r16 (by decide +kernel)
theorem up17 : Part 160 A111.front (Fine six go) 0 389 := Part.step up16 r17 (by decide +kernel)
theorem up18 : Part 160 A111.front (Fine six go) 0 390 := Part.step up17 r18 (by decide +kernel)
theorem up19 : Part 160 A111.front (Fine six go) 0 394 := Part.step up18 r19 (by decide +kernel)
theorem up20 : Part 160 A111.front (Fine six go) 0 395 := Part.split up19 ((Goes.nil.step s20_1).step s20_2) r20 (by decide +kernel)
theorem up21 : Part 160 A111.front (Fine six go) 0 405 := Part.step up20 r21 (by decide +kernel)
theorem up22 : Part 160 A111.front (Fine six go) 0 416 := Part.step up21 r22 (by decide +kernel)
theorem up23 : Part 160 A111.front (Fine six go) 0 440 := Part.step up22 r23 (by decide +kernel)
theorem up24 : Part 160 A111.front (Fine six go) 0 449 := Part.step up23 r24 (by decide +kernel)
theorem up25 : Part 160 A111.front (Fine six go) 0 457 := Part.step up24 r25 (by decide +kernel)
theorem up26 : Part 160 A111.front (Fine six go) 0 467 := Part.step up25 r26 (by decide +kernel)
theorem up27 : Part 160 A111.front (Fine six go) 0 562 := Part.step up26 r27 (by decide +kernel)
end Karp.K11
