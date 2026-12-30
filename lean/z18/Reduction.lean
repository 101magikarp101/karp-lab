import Width9
import ElevenSound
import Run11
import Run10
namespace Z18Eq196
open Z18 RectSearch

/-- Matrix theorem with the remaining computational goals made explicit. -/
theorem reduce (ten : TenBound) (seven : test11 7 = true)
    (eight : test11 8 = true) (nine : test11 9 = true) :
    (∃ M : Square, RectangleFree M ∧ weight M = 196) ∧
    (∀ M : Square, RectangleFree M → weight M ≤ 196) := by
  have tests : ∀ d, 7 ≤ d → d ≤ 11 → test11 d = true := by
    intro d h l
    have : d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl
    · exact seven
    · exact eight
    · exact nine
    · exact run10
    · exact run11
  apply exactFromLarge
  intro M f w i c nd hit low high
  have : c.length = 9 ∨ c.length = 10 ∨ c.length = 11 := by omega
  rcases this with e|e|e <;> rw [e]
  · exact width9Bound M f i c nd hit e
  · exact ten M f w i c nd hit e
  · exact width11Bound ten tests M f w i c nd hit e
end Z18Eq196
