import RectSound

namespace Z18Eq196
open Z18 Z18Eq196.Rect Z18Eq196.RectSearch

theorem noCore_17_9_97 : noCore 9 17 97 9 = true := by native_decide

/-- Discharges width 9 directly from rectangle avoidance, reducing `Large` to widths 10 and 11. -/
theorem width9Bound (M : Square) (free : Free M) (i : I) (c : List I)
    (nd : c.Nodup) (hit : ∀ j ∈ c, M i j = true) (len : c.length = 9) :
    (c.map (deg (tr M))).sum ≤ cap 9 + 9 := by
  obtain ⟨ms, form, mlen, tot⟩ := getForm M free i c nd hit
  rw [len] at form tot
  have lt := noCore_sound (by omega) (by omega) noCore_17_9_97 form mlen
  change (c.map (deg (tr M))).sum ≤ 96 + 9
  omega

end Z18Eq196
