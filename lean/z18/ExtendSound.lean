import RectSound
import Extend

namespace Z18Eq196.RectSearch
open Z18 Z18Eq196 Z18Eq196.Rect

def Uncut (cut : Cut) (rows : List Nat) :=
  ∀ a b : List Nat, a ++ b = rows → cut (a.reverse.map Nat.toUInt32) b.length = false

private theorem extend_sound (cut : Cut) {k : Nat} (hk : k ≤ 12) (maxPop : Nat) :
    ∀ (ms : List Nat) (need hiPop : Nat) (loMask ties : UInt32)
      (pre : List Nat) (prev : List UInt32) (pairs : Array UInt32),
      (∀ m ∈ ms, m < 2 ^ k) →
      (∀ m ∈ ms, bits k m ≤ maxPop) →
      (∀ m ∈ ms, bits k m ≤ hiPop ∧ (bits k m = hiPop → loMask.toNat ≤ m)) →
      ms.Pairwise (fun x y => key k x ≤ key k y) →
      ties.toNat < 2 ^ (k - 1) →
      (∀ j, j + 1 < k → ties.toNat.testBit j = true → cols j ms = true) →
      Safe k (pre ++ ms) →
      (∀ r ∈ prev, ∃ a ∈ pre, a < 2 ^ k ∧ a.toUInt32 = r) →
      (∀ p ∈ pairs.toList, ∃ a b, [a, b].Sublist pre ∧ a < 2 ^ k ∧ (a &&& b).toUInt32 = p) →
      Uncut cut (pre ++ ms) → prev = pre.reverse.map Nat.toUInt32 →
      extend cut (buckets k) maxPop ms.length need hiPop loMask ties prev pairs = true →
      (ms.map (bits k)).sum < need := by
  intro ms
  induction ms with
  | nil =>
    intro need _ _ _ pre _ _ _ _ _ _ _ _ _ _ _ hu eq pass
    have t := hu pre [] rfl
    simp only [List.length_nil, List.map_reverse] at t
    simpa [extend, eq, t] using pass
  | cons m rest ih =>
    intro need hiPop loMask ties pre prev pairs hdom hmax hhi hpw htDom htCols hsafe hprev hpairs hu eq pass
    have hm : m < 2 ^ k := hdom m (by simp)
    have hdm : bits k m ≤ maxPop := hmax m (by simp)
    have hhim := hhi m (by simp)
    have ⟨hfirst, hrestPw⟩ := List.pairwise_cons.mp hpw
    let d := bits k m
    have hleRest : ∀ y ∈ rest, bits k y ≤ d := by
      intro y hy
      exact (key_le_unpack hm (hdom y (by simp [hy])) (hfirst y hy)).1
    have sumBound := maxBitsSum k d rest hleRest
    simp only [List.map_cons, List.sum_cons]
    by_cases small : d * (rest.length + 1) < need
    · rw [Nat.mul_add, Nat.mul_one] at small; omega
    have t := hu pre (m::rest) rfl
    rw [← eq, List.length_cons] at t
    simp only [List.length_cons, extend, t, Bool.false_or] at pass
    have stepD := allDown_true pass d (Nat.le_min.mpr ⟨hhim.1, hdm⟩)
    simp only [small, ↓reduceIte] at stepD
    have stepM := (array_all_iff _ _).mp stepD m.toUInt32 (mem_buckets hk hm rfl)
    have hmt : m.toUInt32.toNat = m := Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega)))
    have hlo : (d == hiPop && m.toUInt32 < loMask) = false := by
      cases e : (d == hiPop) with
      | false => simp
      | true =>
        have eq : d = hiPop := beq_iff_eq.mp e
        have ge := hhim.2 eq
        simp [UInt32.lt_iff_toNat_lt, hmt]; omega
    have ⟨hal, hntDom, hntCols⟩ := aligned32_of_cols hk hm htDom htCols
    have hsf : safeStep pairs m.toUInt32 = true := by
      unfold safeStep
      apply (array_all_iff _ _).mpr
      intro p hp
      obtain ⟨a, b, hab, ha, rfl⟩ := hpairs p hp
      have sub3 : [a, b, m].Sublist (pre ++ m :: rest) := by
        have h1 : [a, b].Sublist pre := hab
        have h2 : [m].Sublist (m :: rest) := List.Sublist.cons₂ m (List.nil_sublist _)
        simpa using h1.append h2
      have h3 := hsafe a b m sub3
      rw [← toUInt32_and, Nat.and_comm m (a &&& b)]
      exact thin32_bits hk (Nat.lt_of_le_of_lt (Nat.le_trans Nat.and_le_left Nat.and_le_left) ha) h3
    simp only [hlo, hal, hsf, Bool.false_eq_true, Bool.not_true, ↓reduceIte] at stepM
    have hsub := ih (need - d) d m.toUInt32 (nextTies ties m.toUInt32)
      (pre ++ [m]) (m.toUInt32 :: prev) (addPairs prev m.toUInt32 pairs)
      (fun y hy => hdom y (by simp [hy]))
      (fun y hy => hmax y (by simp [hy]))
      (fun y hy => by
        have ku := key_le_unpack hm (hdom y (by simp [hy])) (hfirst y hy)
        exact ⟨ku.1, fun eq => by rw [hmt]; exact ku.2 eq⟩)
      hrestPw hntDom hntCols
      (by simpa [List.append_assoc] using hsafe)
      (by
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨m, by simp, hm, rfl⟩
        · obtain ⟨a, ha, halt, rfl⟩ := hprev r hr
          exact ⟨a, by simp [ha], halt, rfl⟩)
      (addPairs_sub prev m.toUInt32 pairs
        (fun p => ∃ a b, [a, b].Sublist (pre ++ [m]) ∧ a < 2 ^ k ∧ (a &&& b).toUInt32 = p)
        (fun p hp => by
          obtain ⟨a, b, hab, ha, rfl⟩ := hpairs p hp
          exact ⟨a, b, hab.trans (List.sublist_append_left pre [m]), ha, rfl⟩)
        (fun r hr => by
          obtain ⟨a, ha, halt, rfl⟩ := hprev r hr
          have sub2 : [a, m].Sublist (pre ++ [m]) := by
            obtain ⟨u, v, rfl⟩ := List.mem_iff_append.mp ha
            have h1 : [a].Sublist (u ++ a :: v) := by
              simp [(List.nil_sublist u).append (List.Sublist.cons₂ a (List.nil_sublist v))]
            simp [h1.append (List.Sublist.refl [m])]
          exact ⟨a, m, sub2, halt, toUInt32_and a m⟩))
      (by simpa [List.append_assoc] using hu) (by simp [eq]) stepM
    omega

theorem extension_sound {cut : Cut} {k rows target : Nat} (hk : 1 ≤ k) (hk12 : k ≤ 12)
    (pass : checkExtension cut k rows target = true)
    {ms : List Nat} (form : Form k ms) (len : ms.length = rows) (hu : Uncut cut ms) :
    (ms.map (bits k)).sum < target := by
  subst rows
  unfold checkExtension at pass

  have hbits : ∀ m ∈ ms, bits k m ≤ k := fun m _ => bits_le k m
  have htDom : (initTies k).toNat < 2 ^ (k - 1) := by
    unfold initTies
    split
    · have : k - 1 = 0 := by omega
      simp [this]
    · have lt2 : (1 <<< (k - 1)) - 1 < 2 ^ (k - 1) := by
        rw [Nat.shiftLeft_eq, Nat.one_mul]
        have : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
        omega
      have lt32 : (1 <<< (k - 1)) - 1 < 2 ^ 32 :=
        Nat.lt_of_lt_of_le lt2 (Nat.pow_le_pow_right (by omega) (by omega))
      simpa [Nat.toUInt32, UInt32.toNat_ofNat, Nat.mod_eq_of_lt lt32] using lt2
  exact extend_sound cut hk12 k ms target k 0 (initTies k) [] [] #[]
    form.domain hbits (fun m hm => ⟨hbits m hm, fun _ => Nat.zero_le m⟩)
    form.sorted htDom (fun j hj _ => form.aligned j hj)
    form.safe (by simp) (by simp) (by simpa using hu) rfl pass

end Z18Eq196.RectSearch
