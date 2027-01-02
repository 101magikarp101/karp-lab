import RunsA22
/-! Completions of prefixes for width 11. Each part imports the previous one, so that they build one at a time. -/
set_option maxRecDepth 1000000
set_option Elab.async false
namespace Karp.K11
theorem r190 : runT 160 A111.front (six go) A111.t190 4028 = true := by decide +kernel
theorem r191 : runT 160 A111.front (six go) A111.t191 4142 = true := by decide +kernel
theorem r192 : runT 160 A111.front (six go) A111.t192 4173 = true := by decide +kernel
theorem r193 : runT 160 A111.front (six go) A111.t193 4219 = true := by decide +kernel
theorem r194 : runT 160 A111.front (six go) A111.t194 4306 = true := by decide +kernel
theorem r195 : runT 160 A111.front (six go) A111.t195 4347 = true := by decide +kernel
theorem s196_1 : upto (fun i => go (fld 160 A111.L196 i)) 52 0 = true := by decide +kernel
theorem s196_2 : upto (fun i => go (fld 160 A111.L196 i)) 40 52 = true := by decide +kernel
theorem s196_3 : upto (fun i => go (fld 160 A111.L196 i)) 45 92 = true := by decide +kernel
theorem s196_4 : upto (fun i => go (fld 160 A111.L196 i)) 17 137 = true := by decide +kernel
theorem r196 : runT 160 A111.front (six (skipG go A111.L196 154 A111.T196 A111.P196)) A111.t196 4354 = true := by decide +kernel
theorem r197 : runT 160 A111.front (six go) A111.t197 4355 = true := by decide +kernel
theorem r198 : runT 160 A111.front (six go) A111.t198 4390 = true := by decide +kernel
theorem r199 : runT 160 A111.front (six go) A111.t199 4407 = true := by decide +kernel
theorem r200 : runT 160 A111.front (six go) A111.t200 4428 = true := by decide +kernel
theorem r201 : runT 160 A111.front (six go) A111.t201 4430 = true := by decide +kernel
theorem up190 : Part 160 A111.front (Fine six go) 0 4142 := Part.step up189 r190 (by decide +kernel)
theorem up191 : Part 160 A111.front (Fine six go) 0 4173 := Part.step up190 r191 (by decide +kernel)
theorem up192 : Part 160 A111.front (Fine six go) 0 4219 := Part.step up191 r192 (by decide +kernel)
theorem up193 : Part 160 A111.front (Fine six go) 0 4306 := Part.step up192 r193 (by decide +kernel)
theorem up194 : Part 160 A111.front (Fine six go) 0 4347 := Part.step up193 r194 (by decide +kernel)
theorem up195 : Part 160 A111.front (Fine six go) 0 4354 := Part.step up194 r195 (by decide +kernel)
theorem up196 : Part 160 A111.front (Fine six go) 0 4355 := Part.split up195 ((((Goes.nil.step s196_1).step s196_2).step s196_3).step s196_4) r196 (by decide +kernel)
theorem up197 : Part 160 A111.front (Fine six go) 0 4390 := Part.step up196 r197 (by decide +kernel)
theorem up198 : Part 160 A111.front (Fine six go) 0 4407 := Part.step up197 r198 (by decide +kernel)
theorem up199 : Part 160 A111.front (Fine six go) 0 4428 := Part.step up198 r199 (by decide +kernel)
theorem up200 : Part 160 A111.front (Fine six go) 0 4430 := Part.step up199 r200 (by decide +kernel)
theorem up201 : Part 160 A111.front (Fine six go) 0 4537 := Part.step up200 r201 (by decide +kernel)
end Karp.K11
