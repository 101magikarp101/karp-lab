import RunsA13
/-! Completions of prefixes for width 11. Each part imports the previous one, so that they build one at a time. -/
set_option maxRecDepth 1000000
set_option Elab.async false
namespace Karp.K11
theorem r120 : runT 160 A111.front (six go) A111.t120 2687 = true := by decide +kernel
theorem r121 : runT 160 A111.front (six go) A111.t121 2715 = true := by decide +kernel
theorem r122 : runT 160 A111.front (six go) A111.t122 2733 = true := by decide +kernel
theorem s123_1 : upto (fun i => go (fld 160 A111.L123 i)) 36 0 = true := by decide +kernel
theorem s123_2 : upto (fun i => go (fld 160 A111.L123 i)) 42 36 = true := by decide +kernel
theorem r123 : runT 160 A111.front (six (skipG go A111.L123 78 A111.T123 A111.P123)) A111.t123 2746 = true := by decide +kernel
theorem r124 : runT 160 A111.front (six go) A111.t124 2747 = true := by decide +kernel
theorem r125 : runT 160 A111.front (six go) A111.t125 2771 = true := by decide +kernel
theorem s126_1 : upto (fun i => go (fld 160 A111.L126 i)) 38 0 = true := by decide +kernel
theorem s126_2 : upto (fun i => go (fld 160 A111.L126 i)) 48 38 = true := by decide +kernel
theorem s126_3 : upto (fun i => go (fld 160 A111.L126 i)) 51 86 = true := by decide +kernel
theorem s126_4 : upto (fun i => go (fld 160 A111.L126 i)) 58 137 = true := by decide +kernel
theorem s126_5 : upto (fun i => go (fld 160 A111.L126 i)) 59 195 = true := by decide +kernel
theorem s126_6 : upto (fun i => go (fld 160 A111.L126 i)) 50 254 = true := by decide +kernel
theorem s126_7 : upto (fun i => go (fld 160 A111.L126 i)) 46 304 = true := by decide +kernel
theorem s126_8 : upto (fun i => go (fld 160 A111.L126 i)) 61 350 = true := by decide +kernel
theorem up120 : Part 160 A111.front (Fine six go) 0 2715 := Part.step up119 r120 (by decide +kernel)
theorem up121 : Part 160 A111.front (Fine six go) 0 2733 := Part.step up120 r121 (by decide +kernel)
theorem up122 : Part 160 A111.front (Fine six go) 0 2746 := Part.step up121 r122 (by decide +kernel)
theorem up123 : Part 160 A111.front (Fine six go) 0 2747 := Part.split up122 ((Goes.nil.step s123_1).step s123_2) r123 (by decide +kernel)
theorem up124 : Part 160 A111.front (Fine six go) 0 2771 := Part.step up123 r124 (by decide +kernel)
theorem up125 : Part 160 A111.front (Fine six go) 0 2782 := Part.step up124 r125 (by decide +kernel)
end Karp.K11
