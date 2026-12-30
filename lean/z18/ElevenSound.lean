import PoolSound
import ProjectedSound
import Pruned
import CanonSound
import ExtendSound
import Eleven
import Bridge

namespace Z18Eq196.RectSearch
open Z18 Rect Bridge

private theorem back (ms : List Nat) (dom : ∀ x ∈ ms, x < 2^11) :
    (ms.map Nat.toUInt32).map UInt32.toNat = ms := by
  induction ms with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at dom
    have hx : x.toUInt32.toNat = x := Nat.mod_eq_of_lt (by omega)
    simp only [List.map_cons,hx,ih dom.2]

private theorem correctTotal (ms : List Nat) (dom : ∀ x ∈ ms, x < 2^11) :
    ((ms.reverse.map Nat.toUInt32).map fun x => (pop32 x).toNat).sum =
      (ms.map (bits 11)).sum := by
  have eq : ((ms.map Nat.toUInt32).map fun x => (pop32 x).toNat) = ms.map (bits 11) := by
    rw [List.map_map]
    exact List.map_congr_left (fun i hi => pop32_bits (by decide) (dom i hi))
  rw [List.map_reverse, List.map_reverse, eq]
  exact permSum (List.reverse_perm _)

private theorem eight (ms : List Nat) (form : Form 11 ms)
    (minCol : ∀ j < 11, 8 ≤ colWeight ms j)
    (a b : List Nat) (split : a ++ b = ms) :
    colFails (a.reverse.map Nat.toUInt32) b.length = false := by
  have dom : ∀ x ∈ a, x < 2^11 := fun x hx =>
    form.domain x (by rw [← split]; simp [hx])
  have eq := back a dom
  unfold colFails
  apply Bool.eq_false_iff.mpr
  intro bad
  obtain ⟨j,hj,hlt⟩ := List.any_eq_true.mp bad
  have h := minCol j (List.mem_range.mp hj)
  unfold colWeight at h
  rw [← split,List.filter_append,List.length_append] at h
  have le := List.length_filter_le (fun m : Nat => m.testBit j) b
  have t := congrArg (fun l : List Nat => (l.filter fun m => m.testBit j).length) eq
  simp only [List.filter_map, List.length_map, Function.comp_def] at t
  simp only [List.map_reverse, List.filter_reverse,List.length_reverse,List.filter_map,List.length_map,Function.comp_def,decide_eq_true_eq] at hlt
  omega

theorem eleven_sound {ms outs : List Nat} (form : Form 11 ms)
    (symmOK : Uncut symmetry ms)
    (len : ms.length = 17) (minCol : ∀ j < 11, 8 ≤ colWeight ms j)
    (nout : outs.length = 7) (ok : Pack.Admissible (Pack.rules ms 11) outs)
    (wt : (outs.map Pack.size).sum + (ms.map (bits 11)).sum + 11 = 197)
    (tests : ∀ d, 7 ≤ d → d ≤ 11 → test11 d = true ∨ canonicalTest d = true ∨ (∃ n, 0 < n ∧ ∀ s < n, shard d s n = true)) :
    (ms.map (bits 11)).sum < 110 := by
  cases ms with
  | nil => simp at len
  | cons x xs =>
    have dom := form.domain x (by simp)
    have ub := bits_le 11 x
    by_cases low : bits 11 x < 7
    · have t := maxBitsSum 11 (bits 11 x) xs (by
        intro y hy
        exact (key_le_unpack dom (form.domain y (by simp [hy]))
          ((List.pairwise_cons.mp form.sorted).1 y hy)).1)
      simp only [List.length_cons] at len
      rw [show xs.length = 16 by omega, Nat.mul_comm] at t
      simp only [List.map_cons, List.sum_cons]
      omega
    suffices no : Uncut (cut11 (bits 11 x)) (x::xs) from by
      rcases tests _ (by omega : 7 ≤ bits 11 x) ub with plain|fast
      · exact extension_sound (by decide) (by decide) plain form len no
      have u : Uncut (pruned (bits 11 x)) (x::xs) := by
        intro a b split
        unfold pruned; rw [no a b split, symmOK a b split]; rfl
      rcases fast with e|e
      · exact extension_sound (by decide) (by decide) e form len u
      · obtain ⟨n,hn,parts⟩ := e
        exact shards_sound hn parts form len u
    intro a b split
    have e := eight _ form minCol a b split
    have l := congrArg List.length split
    rw [List.length_append,len] at l
    unfold cut11
    split
    · rename_i h
      have la : a.length = 1 := by simp at h; omega
      match a with
      | [m] =>
        simp at split
        rw [split.1]
        have p := congrArg Nat.toUInt32 (pop32_bits (k:=11) (by decide) dom)
        simp at p
        simp [p]
      | [] | _::_::_ => simp at la
    · rw [e]
      split
      · rfl
      simp only [Bool.false_eq_true, ↓reduceIte]
      split
      · rename_i hb
        have eb : b = [] := List.eq_nil_of_length_eq_zero (by simpa using hb)
        subst b
        rw [List.append_nil] at split
        subst a
        rw [correctTotal _ form.domain, List.map_reverse (f := Nat.toUInt32), List.reverse_reverse, back _ form.domain]
        apply Bool.eq_false_iff.mpr
        intro passed
        have : (outs.map Pack.size).sum < 186 - ((x::xs).map (bits 11)).sum := by
          split at passed
          · exact Fast10Sound.leaf11_sound _ len _ passed nout ok
          · exact Pack.unordered passed nout ok
        omega
      · rfl

def TenBound := ∀ (M : Square), Free M → weight M = 197 →
  ∀ (i : I) (c : List I), c.Nodup → (∀ j ∈ c, M i j = true) →
    c.length = 10 → (c.map (deg (tr M))).sum ≤ cap 10 + 10

theorem width11Bound (ten : TenBound) (tests : ∀ d, 7 ≤ d → d ≤ 11 → test11 d = true ∨ canonicalTest d = true ∨ (∃ n, 0 < n ∧ ∀ s < n, shard d s n = true))
    (M : Square) (free : Free M) (w : weight M = 197)
    (i : I) (c : List I) (nd : c.Nodup) (hit : ∀ j ∈ c, M i j = true)
    (len : c.length = 11) : (c.map (deg (tr M))).sum ≤ cap 11 + 11 := by
  have prev : ∀ s : List I, s.Nodup → (∀ j ∈ s, M i j = true) →
      s.length + 1 = c.length → (s.map (deg (tr M))).sum ≤ 102 + s.length := by
    intro s ns hs l
    have eq : s.length = 10 := by omega
    rw [eq]
    exact ten M free w i s ns hs eq
  obtain ⟨ms,outs,shape,form,n,k,adm,total,eq,col⟩ := coreAndOutside M free i c nd hit 102 prev
  rw [len] at form k adm total eq col
  change (c.map (deg (tr M))).sum ≤ 109 + 11
  by_cases high : 110 ≤ (ms.map (bits 11)).sum
  · have minCol : ∀ j < 11, 8 ≤ colWeight ms j := by
      intro j hj
      have := col j hj
      omega
    rw [w] at total
    have hs : Uncut symmetry ms := by
      obtain ⟨r,c,_,cl,_,_,_,can,enc⟩ := shape
      rw [len] at cl
      intro u v eqn
      let a := r.take u.length
      let b := r.drop u.length
      have same : a ++ b = r := List.take_append_drop _ _
      have ua : encode M a c = u := by
        unfold a encode
        rw [List.map_take]
        change (encode M r c).take u.length = u
        rw [← enc,← eqn,List.take_left]
      have can2 : Canon M (a++b) c := by rw [same]; exact can
      have cp := canonicalPrefix M a b c can2
      rw [cl] at cp
      have du : ∀ x ∈ u, x < 2^11 := fun x hx => form.domain x (by rw [← eqn]; simp [hx])
      unfold symmetry
      rw [List.map_reverse (f := Nat.toUInt32), List.reverse_reverse, back u du, ← ua]
      rw [cp]
      simp
    have := eleven_sound form hs n minCol k adm total tests
    omega
  omega

end Z18Eq196.RectSearch
