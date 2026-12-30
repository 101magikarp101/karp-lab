import CanonSound
import Bridge
import RectSound
import Width9
import Certified10

/-!
Soundness proof for the bitset-pool Width-10 verifier `Fast10`.
Every precomputed table (`ctz64`, `fullPool10`, `avoid4Table`, `canonTable`,
`containTable`, `nib10`, `triLo10`, `triHi10`) is verified by `native_decide`.
-/
namespace Z18Eq196.Fast10Sound
open Z18 Z18Eq196 Z18Eq196.Rect Z18Eq196.RectSearch Z18Eq196.Bridge Z18Eq196.Fast10

theorem noCore_16_10_101 : noCore 10 16 101 10 = true := by native_decide
theorem noCore_17_10_106 : noCore 10 17 106 10 = true := by native_decide

@[inline] def word4Bit (w : Word4) (idx : Nat) : Bool :=
  ((w.getWord (idx >>> 6) >>> (idx &&& 63).toUInt64) &&& 1) == 1

theorem ctz64_pow2 (i : Nat) (hi : i < 64) :
    ctz64 ((1 : UInt64) <<< i.toUInt64) = i := by
  have tab : (List.range 64).all (fun k => ctz64 ((1 : UInt64) <<< k.toUInt64) == k) = true := by
    native_decide
  exact beq_iff_eq.mp (List.all_eq_true.mp tab i (List.mem_range.mpr hi))

private theorem lsb_eq_pow2 (bits : UInt64) (hne : bits ≠ 0) :
    ∃ b < 64, ctz64 bits = b ∧
      ((bits >>> b.toUInt64) &&& 1) = 1 ∧
      ∀ j < 64, j ≠ b → (((bits &&& (bits - 1)) >>> j.toUInt64) &&& 1) = ((bits >>> j.toUInt64) &&& 1) := by
  -- Every non-zero UInt64 has a unique lowest set bit b < 64,
  -- `bits &&& (~~~bits + 1) = 1 <<< b`, and `bits &&& (bits - 1)` clears bit b and preserves all other bits.
  have hpos : 0 < bits.toNat := by
    cases h0 : bits.toNat with
    | zero => exact False.elim (hne (UInt64.toNat_inj.mp h0))
    | succ _ => omega
  -- Find lowest set bit in `bits.toNat`
  have hex : ∃ b < 64, bits.toNat.testBit b = true ∧ ∀ k < b, bits.toNat.testBit k = false := by
    have aux : ∀ n : Nat, (∃ k < n, bits.toNat.testBit k = true) →
        ∃ b < n, bits.toNat.testBit b = true ∧ ∀ k < b, bits.toNat.testBit k = false := by
      intro n
      induction n with
      | zero => rintro ⟨k, hk, _⟩; omega
      | succ n ih =>
        intro h
        by_cases hprev : ∃ k < n, bits.toNat.testBit k = true
        · obtain ⟨b, hbn, hb, hmin⟩ := ih hprev
          exact ⟨b, by omega, hb, hmin⟩
        · obtain ⟨k, hkn, hk⟩ := h
          have heq : k = n := by
            by_cases hlt : k < n
            · exact False.elim (hprev ⟨k, hlt, hk⟩)
            · omega
          subst heq
          exact ⟨k, by omega, hk, fun j hj => by
            cases hjv : bits.toNat.testBit j with
            | false => rfl
            | true => exact False.elim (hprev ⟨j, hj, hjv⟩)⟩
    apply aux 64
    apply Classical.byContradiction
    intro hno
    have hzero : bits.toNat = 0 := by
      apply Nat.eq_of_testBit_eq
      intro k
      simp only [Nat.zero_testBit]
      by_cases hk : k < 64
      · cases hv : bits.toNat.testBit k with
        | false => rfl
        | true => exact False.elim (hno ⟨k, hk, hv⟩)
      · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le bits.toNat_lt (Nat.pow_le_pow_right (by omega) (by omega)))
    omega
  obtain ⟨b, hb64, hbit, hmin⟩ := hex
  have hmod0 : bits.toNat % 2 ^ b = 0 := by
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
    by_cases hk : k < b
    · simp [hk, hmin k hk]
    · simp [hk]
  have hdivOdd : (bits.toNat / 2 ^ b) % 2 = 1 := by
    have := (Nat.testBit_eq_decide_div_mod_eq (x := bits.toNat) (i := b)).symm
    rw [hbit] at this
    simpa using this
  have hpowPos : 0 < 2 ^ b := Nat.two_pow_pos b
  have hdecomp : bits.toNat = (2 * (bits.toNat / 2 ^ b / 2) + 1) * 2 ^ b := by
    have h1 := Nat.div_add_mod bits.toNat (2 ^ b)
    have h2 := Nat.div_add_mod (bits.toNat / 2 ^ b) 2
    rw [hmod0, Nat.add_zero] at h1
    rw [hdivOdd] at h2
    calc bits.toNat = 2 ^ b * (bits.toNat / 2 ^ b) := h1.symm
      _ = 2 ^ b * (2 * (bits.toNat / 2 ^ b / 2) + 1) := congrArg (2 ^ b * ·) h2.symm
      _ = (2 * (bits.toNat / 2 ^ b / 2) + 1) * 2 ^ b := Nat.mul_comm _ _
  let q := bits.toNat / 2 ^ b / 2
  have hbitsEq : bits.toNat = (2 * q + 1) * 2 ^ b := hdecomp
  have hsubNat : (bits - 1).toNat = 2 * q * 2 ^ b + (2 ^ b - 1) := by
    have hsub := UInt64.toNat_sub_of_le bits 1 (by rw [UInt64.le_iff_toNat_le]; simp; omega)
    rw [hsub, UInt64.toNat_one, hbitsEq, Nat.add_mul, Nat.one_mul]
    omega
  have handClear : (bits &&& (bits - 1)).toNat = 2 * q * 2 ^ b := by
    rw [UInt64.toNat_and, hbitsEq, hsubNat]
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and]
    by_cases hk : k < b
    · have ht1 : ((2 * q + 1) * 2 ^ b).testBit k = false := by
        rw [← hbitsEq]; exact hmin k hk
      have ht2 : (2 * q * 2 ^ b).testBit k = false := by
        rw [Nat.testBit_mul_two_pow]; simp [show ¬(b ≤ k) by omega]
      rw [ht1, ht2]; rfl
    · have hge : b ≤ k := by omega
      have h1 : ((2 * q + 1) * 2 ^ b).testBit k = (2 * q + 1).testBit (k - b) := by
        rw [Nat.testBit_mul_two_pow]; simp [hge]
      have h2 : (2 * q * 2 ^ b + (2 ^ b - 1)).testBit k = (2 * q).testBit (k - b) := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
        have hdiv1 : (2 * q * 2 ^ b + (2 ^ b - 1)) / 2 ^ k = (2 * q) / 2 ^ (k - b) := by
          have hkSplit : 2 ^ k = 2 ^ b * 2 ^ (k - b) := by rw [← Nat.pow_add, Nat.add_sub_cancel' hge]
          rw [hkSplit, ← Nat.div_div_eq_div_mul]
          have hdivB : (2 * q * 2 ^ b + (2 ^ b - 1)) / 2 ^ b = 2 * q := by
            rw [Nat.mul_comm (2 * q) (2 ^ b), Nat.mul_add_div hpowPos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
          rw [hdivB]
        rw [hdiv1]
      have h3 : (2 * q * 2 ^ b).testBit k = (2 * q).testBit (k - b) := by
        rw [Nat.testBit_mul_two_pow]; simp [hge]
      rw [h1, h2, h3]
      by_cases heq : k = b
      · subst heq; simp [Nat.testBit_zero]
      · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k - b ≠ 0)
        rw [hm, Nat.testBit_succ, Nat.testBit_succ]
        have : (2 * q + 1) / 2 = (2 * q) / 2 := by omega
        rw [this]; cases ((2 * q) / 2).testBit m <;> rfl
  have hlsb : (bits &&& (~~~bits + 1)) = (1 : UInt64) <<< b.toUInt64 := by
    have hnotPlus : (~~~bits + 1).toNat = 2 ^ 64 - bits.toNat := by
      have h1 : (~~~bits).toNat = 2 ^ 64 - 1 - bits.toNat := by
        have hbv : (~~~bits).toBitVec = ~~~bits.toBitVec := UInt64.toBitVec_not
        have hnat := congrArg BitVec.toNat hbv
        simp only [UInt64.toNat_toBitVec, BitVec.toNat_not] at hnat
        exact hnat
      have hlt : bits.toNat < 2 ^ 64 := bits.toNat_lt
      have hadd : (~~~bits + 1).toNat = ((~~~bits).toNat + 1) % 2 ^ 64 := by
        rw [UInt64.toNat_add, UInt64.toNat_one]
      rw [hadd, h1]
      have : 2 ^ 64 - 1 - bits.toNat + 1 = 2 ^ 64 - bits.toNat := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_and, hnotPlus]
    have hbToNat : b.toUInt64.toNat = b := by
      simp [Nat.toUInt64, Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega)]
    have hpowEq : ((1 : UInt64) <<< b.toUInt64).toNat = 2 ^ b := by
      rw [UInt64.toNat_shiftLeft, UInt64.toNat_one, hbToNat,
        Nat.mod_eq_of_lt hb64, Nat.shiftLeft_eq, Nat.one_mul,
        Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) hb64)]
    rw [hpowEq]
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and, Nat.testBit_two_pow]
    by_cases hk : k < b
    · rw [hmin k hk]; simp [show b ≠ k by omega]
    · by_cases heq : k = b
      · rw [heq]
        have h2b : (2 ^ 64 - bits.toNat).testBit b = true := by
          have h64 : 2 ^ 64 = 2 ^ (64 - b) * 2 ^ b := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
          have hdiff : 2 ^ 64 - bits.toNat = (2 ^ (64 - b) - (2 * q + 1)) * 2 ^ b := by
            rw [h64, hbitsEq, Nat.sub_mul]
          rw [hdiff, Nat.testBit_mul_two_pow]
          simp only [Nat.le_refl, decide_true, Nat.sub_self, Bool.true_and, Nat.testBit_zero]
          have hpowEven : 2 ^ (64 - b) % 2 = 0 := by
            obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : 64 - b ≠ 0)
            rw [hm, Nat.pow_succ]; omega
          have hleQ : 2 * q + 1 ≤ 2 ^ (64 - b) := by
            have := bits.toNat_lt
            rw [h64, hbitsEq] at this
            exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_right this)
          have hodd : (2 ^ (64 - b) - (2 * q + 1)) % 2 = 1 := by omega
          exact decide_eq_true hodd
        rw [hbit, h2b]; simp
      · by_cases hk64 : k < 64
        · have hcompl : (2 ^ 64 - bits.toNat).testBit k = !bits.toNat.testBit k := by
            have h64 : 2 ^ 64 = 2 ^ (64 - b) * 2 ^ b := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
            have hdiff : 2 ^ 64 - bits.toNat = (2 ^ (64 - b) - 1 - 2 * q) * 2 ^ b := by
              have : 2 ^ (64 - b) - (2 * q + 1) = 2 ^ (64 - b) - 1 - 2 * q := by omega
              rw [h64, hbitsEq, ← Nat.sub_mul, this]
            rw [hdiff, hbitsEq, Nat.testBit_mul_two_pow, Nat.testBit_mul_two_pow]
            simp only [show b ≤ k by omega, decide_true, Bool.true_and]
            obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k - b ≠ 0)
            rw [hm, Nat.testBit_succ, Nat.testBit_succ]
            have h2p : 2 ^ (64 - b) = 2 * 2 ^ (64 - b - 1) := by
              have hsub1 : (64 - b - 1) + 1 = 64 - b := by omega
              calc 2 ^ (64 - b) = 2 ^ ((64 - b - 1) + 1) := by rw [hsub1]
                _ = 2 ^ (64 - b - 1) * 2 := Nat.pow_succ _ _
                _ = 2 * 2 ^ (64 - b - 1) := Nat.mul_comm _ _
            have hdiv1 : (2 * q + 1) / 2 = q := by omega
            have hdiv2 : (2 ^ (64 - b) - 1 - 2 * q) / 2 = 2 ^ (64 - b - 1) - 1 - q := by
              rw [h2p]; omega
            rw [hdiv1, hdiv2]
            have hqLt : q < 2 ^ (64 - b - 1) := by
              have := bits.toNat_lt
              rw [h64, h2p, hbitsEq] at this
              have : 2 * q + 1 < 2 * 2 ^ (64 - b - 1) := Nat.lt_of_mul_lt_mul_right this
              omega
            have hbv : (~~~(BitVec.ofNat (64 - b - 1) q)).toNat = 2 ^ (64 - b - 1) - 1 - (BitVec.ofNat (64 - b - 1) q).toNat :=
              BitVec.toNat_not
            have hbitEq := congrArg (fun x => x.testBit m) hbv
            simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hqLt] at hbitEq
            rw [← hbitEq]
            have hmLt : m < 64 - b - 1 := by omega
            have hget : (~~~(BitVec.ofNat (64 - b - 1) q)).getLsbD m =
                (decide (m < 64 - b - 1) && !(BitVec.ofNat (64 - b - 1) q).getLsbD m) :=
              BitVec.getLsbD_not
            simp only [hmLt, decide_true, Bool.true_and] at hget
            rw [BitVec.testBit_toNat, hget, BitVec.getLsbD_ofNat]
            simp [hmLt]
          rw [hcompl]
          cases bits.toNat.testBit k <;> simp [show b ≠ k by omega]
        · have hf : bits.toNat.testBit k = false :=
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le bits.toNat_lt (Nat.pow_le_pow_right (by omega) (by omega)))
          simp [hf, show b ≠ k by omega]
  refine ⟨b, hb64, ?_, ?_, ?_⟩
  · unfold ctz64
    rw [hlsb]
    have := ctz64_pow2 b hb64
    unfold ctz64 at this
    have h1 : (((1 : UInt64) <<< b.toUInt64) &&& (~~~((1 : UInt64) <<< b.toUInt64) + 1)) = (1 : UInt64) <<< b.toUInt64 := by
      have tab : (List.range 64).all (fun k =>
        let p : UInt64 := (1 : UInt64) <<< k.toUInt64
        (p &&& (~~~p + 1)) == p) = true := by native_decide
      exact beq_iff_eq.mp (List.all_eq_true.mp tab b (List.mem_range.mpr hb64))
    rwa [h1] at this
  · have hbToNat : b.toUInt64.toNat = b := by
      simp [Nat.toUInt64, Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega)]
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_and, UInt64.toNat_shiftRight, UInt64.toNat_one,
      hbToNat, Nat.mod_eq_of_lt hb64, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
    exact hdivOdd
  · intro j hj hneB
    have hjToNat : j.toUInt64.toNat = j := by
      simp [Nat.toUInt64, Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega)]
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_and, UInt64.toNat_and, UInt64.toNat_shiftRight, UInt64.toNat_shiftRight,
      UInt64.toNat_one, hjToNat, Nat.mod_eq_of_lt hj,
      Nat.and_one_is_mod, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      handClear, hbitsEq]
    have htb : (2 * q * 2 ^ b).testBit j = ((2 * q + 1) * 2 ^ b).testBit j := by
      by_cases hlt : j < b
      · rw [Nat.testBit_mul_two_pow, Nat.testBit_mul_two_pow]; simp [show ¬(b ≤ j) by omega]
      · rw [Nat.testBit_mul_two_pow, Nat.testBit_mul_two_pow]
        simp only [show b ≤ j by omega, decide_true, Bool.true_and]
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j - b ≠ 0)
        rw [hm, Nat.testBit_succ, Nat.testBit_succ]
        have : (2 * q + 1) / 2 = (2 * q) / 2 := by omega
        rw [this]
    simp only [Nat.testBit_eq_decide_div_mod_eq] at htb
    have hmod1 : (2 * q * 2 ^ b / 2 ^ j) % 2 < 2 := Nat.mod_lt _ (by omega)
    have hmod2 : ((2 * q + 1) * 2 ^ b / 2 ^ j) % 2 < 2 := Nat.mod_lt _ (by omega)
    by_cases h1 : (2 * q * 2 ^ b / 2 ^ j) % 2 = 1
    · rw [decide_eq_true h1] at htb
      have h2 : ((2 * q + 1) * 2 ^ b / 2 ^ j) % 2 = 1 := of_decide_eq_true htb.symm
      rw [h1, h2]
    · rw [decide_eq_false h1] at htb
      have h2 : ¬(((2 * q + 1) * 2 ^ b / 2 ^ j) % 2 = 1) := of_decide_eq_false htb.symm
      omega

theorem allBits_true {bits : UInt64} {f : Nat → Bool} (h : allBits bits f = true) :
    ∀ i < 64, ((bits >>> i.toUInt64) &&& 1) = 1 → f i = true := by
  induction hn : bits.toNat using Nat.strongRecOn generalizing bits with
  | ind n ih =>
    intro i hi hbi
    by_cases h0 : bits = 0
    · subst h0; simp at hbi
    · have hne : (bits == 0) = false := beq_false_of_ne h0
      unfold allBits at h
      simp only [hne, Bool.false_eq_true, ↓reduceDIte] at h
      obtain ⟨b, hb64, hctz, _, hrest⟩ := lsb_eq_pow2 bits h0
      rw [hctz] at h
      cases hfb : f b with
      | false => simp [hfb] at h
      | true =>
        simp only [hfb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        by_cases e : i = b
        · subst e; exact hfb
        · have hpos : 0 < bits.toNat := by
            cases h0' : bits.toNat with
            | zero => exact False.elim (h0 (UInt64.toNat_inj.mp h0'))
            | succ _ => omega
          have hsub : (bits - 1).toNat = bits.toNat - 1 :=
            UInt64.toNat_sub_of_le bits 1 (by rw [UInt64.le_iff_toNat_le]; simp; omega)
          have hlt : (bits &&& (bits - 1)).toNat < n := by
            rw [← hn, UInt64.toNat_and, hsub]
            exact Nat.lt_of_le_of_lt Nat.and_le_right (by omega)
          exact ih _ hlt h rfl i hi ((hrest i hi e).trans hbi)

theorem avoid4Table_sound :
    (List.range 1024).all (fun common =>
      (List.range 11).all fun d =>
        let bk := bks10.getD d #[]
        (List.range bk.size).all fun idx =>
          !Fast10.thin32 (bk.getD idx 0 &&& common.toUInt32) ||
          word4Bit (avoid4Table.getD (common * 11 + d) ⟨0,0,0,0⟩) idx) = true := by
  native_decide

theorem canonTable_sound :
    (List.range 512).all (fun ties =>
      (List.range 11).all fun d =>
        let bk := bks10.getD d #[]
        (List.range bk.size).all fun idx =>
          !Fast10.aligned32 ties.toUInt32 (bk.getD idx 0) ||
          word4Bit (canonTable.getD (ties * 11 + d) ⟨0,0,0,0⟩) idx) = true := by
  native_decide

theorem containTable_sound :
    (List.range 1024).all (fun req =>
      (List.range 11).all fun d =>
        let bk := bks10.getD d #[]
        (List.range bk.size).all fun idx =>
          !((bk.getD idx 0 &&& req.toUInt32) == req.toUInt32) ||
          word4Bit (containTable.getD (req * 11 + d) ⟨0,0,0,0⟩) idx) = true := by
  native_decide

theorem fullPool10_sound :
    (List.range 11).all (fun d =>
      let bk := bks10.getD d #[]
      (List.range bk.size).all fun idx =>
        word4Bit (fullPool10.getD d ⟨0,0,0,0⟩) idx) = true := by
  native_decide

-- ============================================================
-- Leaf rejection soundness: collectRows10 + noExcessHigh
-- ============================================================

/-- The 120 column-triples (a, b, c) with 0 ≤ a < b < c < 10 in exact `makeTriTables10` order. -/
def tripleIndices10 : List (Nat × Nat × Nat) :=
  (List.range 10).flatMap fun a =>
    ((List.range 10).filter (· > a)).flatMap fun b =>
      ((List.range 10).filter (· > b)).map fun c => (a, b, c)

@[inline] def triBit (idx : Nat) (m : Nat) : Bool :=
  if idx < 64 then ((triLo10.getD m 0 >>> idx.toUInt64) &&& 1) == 1
  else ((triHi10.getD m 0 >>> (idx - 64).toUInt64) &&& 1) == 1

theorem triTables10_len : tripleIndices10.length = 120 := by native_decide

theorem triTables10_spec :
    (List.range 1024).all (fun m =>
      (List.range 120).all fun idx =>
        let (a, b, c) := tripleIndices10.getD idx (0, 0, 0)
        triBit idx m == (m.testBit a && m.testBit b && m.testBit c)) = true := by
  native_decide

theorem triTables10_hi_zero :
    (List.range 1024).all (fun m =>
      (triHi10.getD m 0 >>> 56) == 0) = true := by
  native_decide

private theorem collectRows10_mono (rows : Array UInt32) (minSz topBit : UInt32)
    (i : Nat) (sz cur : UInt32) (c1l c2l c3l c1h c2h c3h : UInt64) (acc : Array UInt32)
    (x : UInt32) (hx : x ∈ acc.toList) :
    x ∈ (collectRows10 rows minSz topBit i sz cur c1l c2l c3l c1h c2h c3h acc).toList := by
  induction i generalizing sz cur c1l c2l c3l c1h c2h c3h acc with
  | zero =>
    unfold collectRows10
    split
    · rw [Array.toList_push, List.mem_append]; exact Or.inl hx
    · exact hx
  | succ i ih =>
    unfold collectRows10
    split
    · exact hx
    · have h1 : x ∈ (if (c3l &&& triLo10.getD (rows.getD i 0).toNat 0) != 0 ||
          (c3h &&& triHi10.getD (rows.getD i 0).toNat 0) != 0 then acc
        else collectRows10 rows minSz topBit i (sz + 1) (cur ||| ((1 : UInt32) <<< i.toUInt32))
          (c1l ||| triLo10.getD (rows.getD i 0).toNat 0)
          (c2l ||| (c1l &&& triLo10.getD (rows.getD i 0).toNat 0))
          (c3l ||| (c2l &&& triLo10.getD (rows.getD i 0).toNat 0))
          (c1h ||| triHi10.getD (rows.getD i 0).toNat 0)
          (c2h ||| (c1h &&& triHi10.getD (rows.getD i 0).toNat 0))
          (c3h ||| (c2h &&& triHi10.getD (rows.getD i 0).toNat 0)) acc).toList := by
        split
        · exact hx
        · exact ih _ _ _ _ _ _ _ _ _ hx
      split
      · exact h1
      · exact ih _ _ _ _ _ _ _ _ _ h1

private theorem packColumn_cons (r : Nat) (rs : List Nat) (j : Nat) :
    Pack.column (r :: rs) j = 2 * Pack.column rs j + ((r >>> j) &&& 1) := rfl

private theorem col_testBit_lt (rows : List Nat) (j t : Nat) (ht : t < rows.length) :
    (Pack.column rows j).testBit t = (rows[t]'ht).testBit j := by
  induction rows generalizing t with
  | nil => simp at ht
  | cons r rs ih =>
    cases t with
    | zero =>
      rw [packColumn_cons, List.getElem_cons_zero, Nat.testBit_zero]
      have hland : (r >>> j &&& 1) = (r >>> j) % 2 := Nat.and_one_is_mod _
      rw [hland, Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
      have hmod : (r / 2 ^ j) % 2 < 2 := Nat.mod_lt _ (by omega)
      by_cases h1 : (r / 2 ^ j) % 2 = 1 <;> simp [h1] <;> omega
    | succ t =>
      rw [packColumn_cons, List.getElem_cons_succ, Nat.testBit_succ]
      have hland : (r >>> j &&& 1) < 2 := by rw [Nat.and_one_is_mod]; exact Nat.mod_lt _ (by omega)
      have hdiv : (2 * Pack.column rs j + (r >>> j &&& 1)) / 2 = Pack.column rs j := by omega
      rw [hdiv]
      exact ih t (by simp at ht; omega)

private theorem col_testBit_top (rows : List Nat) (j : Nat) :
    (Pack.column rows j).testBit rows.length = true := by
  induction rows with
  | nil => simp [Pack.column]
  | cons r rs ih =>
    rw [packColumn_cons, List.length_cons, Nat.testBit_succ]
    have hland : (r >>> j &&& 1) < 2 := by rw [Nat.and_one_is_mod]; exact Nat.mod_lt _ (by omega)
    have hdiv : (2 * Pack.column rs j + (r >>> j &&& 1)) / 2 = Pack.column rs j := by omega
    rw [hdiv]
    exact ih

private theorem mem_pairs_of_idx (l : List Nat) (x y : Nat) (hxy : x < y) (hy : y < l.length) :
    (l[x]'(by omega) &&& l[y]'hy) ∈ Pack.pairs l := by
  induction l generalizing x y with
  | nil => simp at hy
  | cons u us ih =>
    simp only [Pack.pairs, List.mem_append, List.mem_map]
    cases x with
    | zero =>
      cases y with
      | zero => omega
      | succ y =>
        left
        exact ⟨us[y]'(by simp at hy; omega), List.getElem_mem _, rfl⟩
    | succ x =>
      cases y with
      | zero => omega
      | succ y =>
        right
        exact ih x y (by omega) (by simp at hy; omega)

private theorem mem_triples_of_idx (cs : List Nat) (a b c : Nat)
    (ha : a < b) (hb : b < c) (hc : c < cs.length) :
    (cs[a]'(by omega) &&& (cs[b]'(by omega) &&& cs[c]'hc)) ∈ Pack.triples cs := by
  induction cs generalizing a b c with
  | nil => simp at hc
  | cons u us ih =>
    simp only [Pack.triples, List.mem_append, List.mem_map]
    cases a with
    | zero =>
      cases b with
      | zero => omega
      | succ b =>
        cases c with
        | zero => omega
        | succ c =>
          left
          exact ⟨us[b]'(by simp at hc; omega) &&& us[c]'(by simp at hc; omega),
            mem_pairs_of_idx us b c (by omega) (by simp at hc; omega), rfl⟩
    | succ a =>
      cases b with
      | zero => omega
      | succ b =>
        cases c with
        | zero => omega
        | succ c =>
          right
          exact ih a b c (by omega) (by omega) (by simp at hc; omega)

private theorem filter_len_le_of_imp {α : Type} (l : List α) (p q : α → Bool)
    (h : ∀ x ∈ l, p x = true → q x = true) :
    (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hsub := ih (fun y hy => h y (by simp [hy]))
    cases hp : p x with
    | false => cases hq : q x <;> simp [hp, hq] <;> omega
    | true =>
      have hq := h x (by simp) hp
      simp [hp, hq]; omega

private theorem filter_split_lt (l : List Nat) (k : Nat) (p : Nat → Bool) :
    (l.filter p).length =
      (l.filter fun r => decide (r < k) && p r).length +
      (l.filter fun r => decide (k ≤ r) && p r).length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    by_cases hx : x < k <;> cases hp : p x
    · simp [hx, show ¬(k ≤ x) by omega, hp, ih]
    · simp [hx, show ¬(k ≤ x) by omega, hp, ih]; omega
    · simp [hx, show k ≤ x by omega, hp, ih]
    · simp [hx, show k ≤ x by omega, hp, ih]; omega

private theorem range_filter_lt_len (n k : Nat) (hk : k ≤ n) :
    ((List.range n).filter fun r => decide (r < k)).length = k := by
  have hsplit : List.range n = List.range k ++ (List.range (n - k)).map (· + k) := by
    have aux : ∀ a b : Nat, List.range (a + b) = List.range a ++ (List.range b).map (· + a) := by
      intro a b; induction b with
      | zero => simp
      | succ b ihB =>
        rw [← Nat.add_assoc, List.range_succ, ihB, List.range_succ, List.map_append,
          List.map_singleton, List.append_assoc, Nat.add_comm b a]
    have := aux k (n - k)
    rwa [Nat.add_sub_cancel' hk] at this
  rw [hsplit, List.filter_append,
    List.filter_eq_self.mpr (fun r hr => decide_eq_true (List.mem_range.mp hr)),
    List.filter_eq_nil_iff.mpr (fun r hr => by obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr; simp),
    List.append_nil, List.length_range]

private theorem triple_count_le3 (rowsArr : Array UInt32) (hlen : rowsArr.size = 17)
    (hdom : ∀ i < 17, (rowsArr.getD i 0).toNat < 1024)
    (m : Nat)
    (hvalid : ∀ t ∈ (Pack.rules (rowsArr.toList.map UInt32.toNat) 10).three, Pack.size (m &&& t) ≤ 3)
    (idx : Nat) (hidx : idx < 120) :
    ((List.range 17).filter fun r => m.testBit r && triBit idx (rowsArr.getD r 0).toNat).length +
      (if m.testBit 17 then 1 else 0) ≤ 3 := by
  let rowsNat := rowsArr.toList.map UInt32.toNat
  have hrLen : rowsNat.length = 17 := by simp [rowsNat, hlen]
  have hbounds : (List.range 120).all (fun k =>
      let (a, b, c) := tripleIndices10.getD k (0, 0, 0)
      decide (a < b ∧ b < c ∧ c < 10)) = true := by native_decide
  have hhb := List.all_eq_true.mp hbounds idx (List.mem_range.mpr hidx)
  rcases hEq : tripleIndices10.getD idx (0, 0, 0) with ⟨a, b, c⟩
  rw [hEq] at hhb
  simp only [decide_eq_true_eq] at hhb
  rcases hhb with ⟨hab, hbc, hc10⟩
  let cs := (List.range 10).map (Pack.column rowsNat)
  have hcsLen : cs.length = 10 := by simp [cs]
  have hmem : (cs[a]'(by omega) &&& (cs[b]'(by omega) &&& cs[c]'(by omega))) ∈
      (Pack.rules rowsNat 10).three :=
    mem_triples_of_idx cs a b c hab hbc (by omega)
  have hle3 := hvalid _ hmem
  unfold Pack.size at hle3
  rw [Bridge.packBits_eq_count] at hle3
  have h18 : List.range 18 = List.range 17 ++ [17] := List.range_succ
  rw [h18, List.filter_append, List.length_append] at hle3
  have htop : ([17].filter fun r => (m &&& (cs[a]'(by omega) &&& (cs[b]'(by omega) &&& cs[c]'(by omega)))).testBit r).length =
      if m.testBit 17 then 1 else 0 := by
    simp only [List.filter_cons, List.filter_nil, Nat.testBit_and, cs, List.getElem_map, List.getElem_range]
    have hta := col_testBit_top rowsNat a; rw [hrLen] at hta
    have htb := col_testBit_top rowsNat b; rw [hrLen] at htb
    have htc := col_testBit_top rowsNat c; rw [hrLen] at htc
    rw [hta, htb, htc]
    cases h17 : m.testBit 17 <;> simp [h17]
  have h17 : ((List.range 17).filter fun r => m.testBit r && triBit idx (rowsArr.getD r 0).toNat) =
      ((List.range 17).filter fun r => (m &&& (cs[a]'(by omega) &&& (cs[b]'(by omega) &&& cs[c]'(by omega)))).testBit r) := by
    apply List.filter_congr
    intro r hr
    have hr17 : r < 17 := List.mem_range.mp hr
    have hrDom : (rowsArr.getD r 0).toNat < 1024 := hdom r hr17
    have hspec := List.all_eq_true.mp (List.all_eq_true.mp triTables10_spec _ (List.mem_range.mpr hrDom)) idx (List.mem_range.mpr hidx)
    rw [hEq] at hspec
    have htb := beq_iff_eq.mp hspec
    have hrGet : rowsNat[r]'(by omega) = (rowsArr.getD r 0).toNat := by
      simp [rowsNat, Array.getD, hlen, hr17]
    simp only [Nat.testBit_and, cs, List.getElem_map, List.getElem_range]
    rw [col_testBit_lt rowsNat a r (by omega), col_testBit_lt rowsNat b r (by omega),
      col_testBit_lt rowsNat c r (by omega), hrGet, htb]
    simp [Bool.and_assoc]
  rw [h17, ← htop]
  exact hle3

private theorem collectRows10_complete_aux (rowsArr : Array UInt32)
    (hdom : ∀ i < 17, (rowsArr.getD i 0).toNat < 1024)
    (m : Nat) (hm : m < 262144) (minSz : UInt32)
    (hcnt : ∀ idx < 120,
      ((List.range 17).filter fun r => m.testBit r && triBit idx (rowsArr.getD r 0).toNat).length +
        (if m.testBit 17 then 1 else 0) ≤ 3) :
    ∀ (i : Nat), i ≤ 17 → ∀ (sz cur : UInt32) (c1l c2l c3l c1h c2h c3h : UInt64) (acc : Array UInt32),
      sz.toNat = ((List.range 17).filter fun r => decide (i ≤ r) && m.testBit r).length →
      (∀ t < 17, cur.toNat.testBit t = (decide (i ≤ t) && m.testBit t)) →
      cur.toNat < 131072 →
      minSz.toNat ≤ ((List.range 17).filter fun r => m.testBit r).length →
      (∀ idx < 64,
        let cnt := ((List.range 17).filter fun r => decide (i ≤ r) && (m.testBit r && triBit idx (rowsArr.getD r 0).toNat)).length +
          (if m.testBit 17 then 1 else 0)
        c1l.toNat.testBit idx = decide (1 ≤ cnt) ∧
        c2l.toNat.testBit idx = decide (2 ≤ cnt) ∧
        c3l.toNat.testBit idx = decide (3 ≤ cnt)) →
      (∀ idx < 56,
        let cnt := ((List.range 17).filter fun r => decide (i ≤ r) && (m.testBit r && triBit (64 + idx) (rowsArr.getD r 0).toNat)).length +
          (if m.testBit 17 then 1 else 0)
        c1h.toNat.testBit idx = decide (1 ≤ cnt) ∧
        c2h.toNat.testBit idx = decide (2 ≤ cnt) ∧
        c3h.toNat.testBit idx = decide (3 ≤ cnt)) →
      m.toUInt32 ∈ (collectRows10 rowsArr minSz (if m.testBit 17 then (1 : UInt32) <<< 17 else 0)
        i sz cur c1l c2l c3l c1h c2h c3h acc).toList := by
  intro i
  induction i with
  | zero =>
    intro _ sz cur _ _ _ _ _ _ acc hsz hcur hcurLt hminLe _ _
    unfold collectRows10
    have hszAll : sz.toNat = ((List.range 17).filter fun r => m.testBit r).length := by
      simpa using hsz
    have hge : (sz ≥ minSz) = true := by
      simp [UInt32.le_iff_toNat_le]; omega
    simp only [hge, ↓reduceIte, Array.toList_push, List.mem_append, List.mem_singleton]
    right
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_or]
    have hmToNat : m.toUInt32.toNat = m := by
      simp [Nat.toUInt32, Nat.mod_eq_of_lt (show m < 2 ^ 32 by omega)]
    rw [hmToNat]
    have h17val : ((1 : UInt32) <<< 17).toNat = 2 ^ 17 := by decide
    apply Nat.eq_of_testBit_eq
    intro t
    rw [Nat.testBit_or]
    by_cases ht17 : t < 17
    · have htop0 : (if m.testBit 17 = true then (1 : UInt32) <<< 17 else 0).toNat.testBit t = false := by
        cases m.testBit 17 with
        | false => simp
        | true => simp only [↓reduceIte, h17val, Nat.testBit_two_pow]; simp [show 17 ≠ t by omega]
      rw [hcur t ht17, htop0]; simp
    · by_cases heq : t = 17
      · subst heq
        have hcur0 : cur.toNat.testBit 17 = false :=
          Nat.testBit_lt_two_pow (by omega : cur.toNat < 2 ^ 17)
        rw [hcur0]
        cases h17 : m.testBit 17 with
        | false => simp
        | true => simp [h17val]; decide
      · have hcur0 : cur.toNat.testBit t = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show cur.toNat < 2 ^ 17 by omega) (Nat.pow_le_pow_right (by omega) (by omega)))
        have htop0 : (if m.testBit 17 = true then (1 : UInt32) <<< 17 else 0).toNat.testBit t = false := by
          cases m.testBit 17 with
          | false => simp
          | true => simp only [↓reduceIte, h17val, Nat.testBit_two_pow]; simp [show 17 ≠ t by omega]
        have hm0 : m.testBit t = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show m < 2 ^ 18 by omega) (Nat.pow_le_pow_right (by omega) (by omega)))
        rw [hcur0, htop0, hm0]; rfl
  | succ i ih =>
    intro hi sz cur c1l c2l c3l c1h c2h c3h acc hsz hcur hcurLt hminLe hlo hhi
    have hi17 : i < 17 := by omega
    have hremBound : ((List.range 17).filter fun r => m.testBit r).length ≤ sz.toNat + (i + 1) := by
      have hsp := filter_split_lt (List.range 17) (i + 1) (fun r => m.testBit r)
      have hltLe : ((List.range 17).filter fun r => decide (r < i + 1) && m.testBit r).length ≤ i + 1 := by
        have h1 := filter_len_le_of_imp (List.range 17) (fun r => decide (r < i + 1) && m.testBit r)
          (fun r => decide (r < i + 1)) (fun r _ hr => (Bool.and_eq_true _ _ |>.mp hr).1)
        rw [range_filter_lt_len 17 (i + 1) (by omega)] at h1; exact h1
      omega
    have hszLt : sz.toNat ≤ 17 := by
      rw [hsz]; exact Nat.le_trans (List.length_filter_le _ _) (by simp)
    have hnotSmall : ¬(sz + (i + 1).toUInt32 < minSz) := by
      have hadd : (sz + (i + 1).toUInt32).toNat = sz.toNat + (i + 1) := by
        rw [UInt32.toNat_add]
        simp [Nat.toUInt32, Nat.mod_eq_of_lt (show i + 1 < 2 ^ 32 by omega),
          Nat.mod_eq_of_lt (show sz.toNat + (i + 1) < 2 ^ 32 by omega)]
      simp only [UInt32.lt_iff_toNat_lt, hadd]; omega
    unfold collectRows10
    simp only [hnotSmall, ↓reduceIte]
    have hstepFilter (p : Nat → Bool) :
        ((List.range 17).filter fun r => decide (i ≤ r) && p r).length =
        ((List.range 17).filter fun r => decide (i + 1 ≤ r) && p r).length + (if p i then 1 else 0) := by
      have h17eq : List.range 17 = List.range i ++ [i] ++ (List.range (16 - i)).map (· + (i + 1)) := by
        have aux : ∀ a b : Nat, List.range (a + b) = List.range a ++ (List.range b).map (· + a) := by
          intro a b; induction b with
          | zero => simp
          | succ b ihB =>
            rw [← Nat.add_assoc, List.range_succ, ihB, List.range_succ, List.map_append,
              List.map_singleton, List.append_assoc, Nat.add_comm b a]
        have h1 := aux (i + 1) (16 - i)
        rw [show i + 1 + (16 - i) = 17 by omega] at h1
        rw [List.range_succ (n := i)] at h1
        exact h1
      rw [h17eq, List.filter_append, List.filter_append, List.filter_append, List.filter_append,
        List.length_append, List.length_append, List.length_append, List.length_append]
      have hf1 : (List.range i).filter (fun r => decide (i ≤ r) && p r) = [] :=
        List.filter_eq_nil_iff.mpr (fun r hr => by have := List.mem_range.mp hr; simp; omega)
      have hf2 : (List.range i).filter (fun r => decide (i + 1 ≤ r) && p r) = [] :=
        List.filter_eq_nil_iff.mpr (fun r hr => by have := List.mem_range.mp hr; simp; omega)
      have hf3 : ((List.range (16 - i)).map (· + (i + 1))).filter (fun r => decide (i ≤ r) && p r) =
          ((List.range (16 - i)).map (· + (i + 1))).filter (fun r => decide (i + 1 ≤ r) && p r) := by
        apply List.filter_congr
        intro r hr
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr
        simp [show i ≤ x + (i + 1) by omega, show i + 1 ≤ x + (i + 1) by omega]
      rw [hf1, hf2, hf3]
      cases hpi : p i <;> simp [hpi, Nat.add_comm]
    cases hmi : m.testBit i with
    | false =>
      have hszSame : sz.toNat = ((List.range 17).filter fun r => decide (i ≤ r) && m.testBit r).length := by
        rw [hstepFilter (fun r => m.testBit r), hmi]; simpa using hsz
      have hnotSmallSkip : ¬(sz + i.toUInt32 < minSz) := by
        have hremI : ((List.range 17).filter fun r => m.testBit r).length ≤ sz.toNat + i := by
          have hsp := filter_split_lt (List.range 17) i (fun r => m.testBit r)
          have hltLe : ((List.range 17).filter fun r => decide (r < i) && m.testBit r).length ≤ i := by
            have h1 := filter_len_le_of_imp (List.range 17) (fun r => decide (r < i) && m.testBit r)
              (fun r => decide (r < i)) (fun r _ hr => (Bool.and_eq_true _ _ |>.mp hr).1)
            rw [range_filter_lt_len 17 i (by omega)] at h1; exact h1
          omega
        have hadd : (sz + i.toUInt32).toNat = sz.toNat + i := by
          rw [UInt32.toNat_add]
          simp [Nat.toUInt32, Nat.mod_eq_of_lt (show i < 2 ^ 32 by omega),
            Nat.mod_eq_of_lt (show sz.toNat + i < 2 ^ 32 by omega)]
        simp only [UInt32.lt_iff_toNat_lt, hadd]; omega
      simp only [hnotSmallSkip, ↓reduceIte]
      apply ih (by omega) sz cur c1l c2l c3l c1h c2h c3h _ hszSame
      · intro t ht
        rw [hcur t ht]
        by_cases heq : t = i
        · subst heq; simp [hmi]
        · simp [show (i + 1 ≤ t) ↔ (i ≤ t) by omega]
      · exact hcurLt
      · exact hminLe
      · intro idx hidx
        have hsame := hstepFilter (fun r => m.testBit r && triBit idx (rowsArr.getD r 0).toNat)
        simp only [hmi, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hsame
        rw [hsame]; exact hlo idx hidx
      · intro idx hidx
        have hsame := hstepFilter (fun r => m.testBit r && triBit (64 + idx) (rowsArr.getD r 0).toNat)
        simp only [hmi, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hsame
        rw [hsame]; exact hhi idx hidx
    | true =>
      let ri := (rowsArr.getD i 0).toNat
      have hriDom : ri < 1024 := hdom i hi17
      let rl := triLo10.getD ri 0
      let rh := triHi10.getD ri 0
      have hc3Lo : (c3l &&& rl) = 0 := by
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_and, UInt64.toNat_zero]
        apply Nat.eq_of_testBit_eq
        intro idx
        rw [Nat.testBit_and, Nat.zero_testBit]
        by_cases h64 : idx < 64
        · have ⟨_, _, h3⟩ := hlo idx h64
          rw [h3]
          by_cases hrl : rl.toNat.testBit idx = true
          · have htb : triBit idx ri = true := by
              unfold triBit; simp only [h64, ↓reduceIte, beq_iff_eq]
              apply UInt64.toNat_inj.mp
              have hiU : idx.toUInt64.toNat = idx := by simp [Nat.toUInt64, Nat.mod_eq_of_lt (show idx < 2 ^ 64 by omega)]
              rw [UInt64.toNat_and, UInt64.toNat_shiftRight, UInt64.toNat_one, hiU, Nat.mod_eq_of_lt h64,
                Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
              rw [Nat.testBit_eq_decide_div_mod_eq] at hrl
              exact of_decide_eq_true hrl
            have hle3 := hcnt idx (by omega)
            have hs1 := hstepFilter (fun r => m.testBit r && triBit idx (rowsArr.getD r 0).toNat)
            have hs1' : ((List.range 17).filter fun r => decide (i ≤ r) && (m.testBit r && triBit idx (rowsArr.getD r 0).toNat)).length =
                ((List.range 17).filter fun r => decide (i + 1 ≤ r) && (m.testBit r && triBit idx (rowsArr.getD r 0).toNat)).length + 1 := by
              dsimp only [ri] at htb
              rw [hmi, htb] at hs1
              simpa using hs1
            have hs2 := filter_len_le_of_imp (List.range 17)
              (fun r => decide (i ≤ r) && (m.testBit r && triBit idx (rowsArr.getD r 0).toNat))
              (fun r => m.testBit r && triBit idx (rowsArr.getD r 0).toNat)
              (fun r _ hr => (Bool.and_eq_true _ _ |>.mp hr).2)
            have hnot3 : ¬(3 ≤ ((List.range 17).filter fun r => decide (i + 1 ≤ r) && (m.testBit r && triBit idx (rowsArr.getD r 0).toNat)).length +
                (if m.testBit 17 = true then 1 else 0)) := by omega
            rw [decide_eq_false hnot3]; rfl
          · have hrlf : rl.toNat.testBit idx = false := by cases h : rl.toNat.testBit idx <;> simp_all
            simp [hrlf]
        · have hf : c3l.toNat.testBit idx = false :=
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le c3l.toNat_lt (Nat.pow_le_pow_right (by omega) (by omega)))
          simp [hf]
      have hc3Hi : (c3h &&& rh) = 0 := by
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_and, UInt64.toNat_zero]
        apply Nat.eq_of_testBit_eq
        intro idx
        rw [Nat.testBit_and, Nat.zero_testBit]
        by_cases h56 : idx < 56
        · have ⟨_, _, h3⟩ := hhi idx h56
          rw [h3]
          by_cases hrh : rh.toNat.testBit idx = true
          · have htb : triBit (64 + idx) ri = true := by
              unfold triBit; simp only [show ¬(64 + idx < 64) by omega, ↓reduceIte, Nat.add_sub_cancel_left, beq_iff_eq]
              apply UInt64.toNat_inj.mp
              have hiU : idx.toUInt64.toNat = idx := by simp [Nat.toUInt64, Nat.mod_eq_of_lt (show idx < 2 ^ 64 by omega)]
              rw [UInt64.toNat_and, UInt64.toNat_shiftRight, UInt64.toNat_one, hiU, Nat.mod_eq_of_lt (by omega),
                Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
              rw [Nat.testBit_eq_decide_div_mod_eq] at hrh
              exact of_decide_eq_true hrh
            have hle3 := hcnt (64 + idx) (by omega)
            have hs1 := hstepFilter (fun r => m.testBit r && triBit (64 + idx) (rowsArr.getD r 0).toNat)
            have hs1' : ((List.range 17).filter fun r => decide (i ≤ r) && (m.testBit r && triBit (64 + idx) (rowsArr.getD r 0).toNat)).length =
                ((List.range 17).filter fun r => decide (i + 1 ≤ r) && (m.testBit r && triBit (64 + idx) (rowsArr.getD r 0).toNat)).length + 1 := by
              dsimp only [ri] at htb
              rw [hmi, htb] at hs1
              simpa using hs1
            have hs2 := filter_len_le_of_imp (List.range 17)
              (fun r => decide (i ≤ r) && (m.testBit r && triBit (64 + idx) (rowsArr.getD r 0).toNat))
              (fun r => m.testBit r && triBit (64 + idx) (rowsArr.getD r 0).toNat)
              (fun r _ hr => (Bool.and_eq_true _ _ |>.mp hr).2)
            have hnot3 : ¬(3 ≤ ((List.range 17).filter fun r => decide (i + 1 ≤ r) && (m.testBit r && triBit (64 + idx) (rowsArr.getD r 0).toNat)).length +
                (if m.testBit 17 = true then 1 else 0)) := by omega
            rw [decide_eq_false hnot3]; rfl
          · have hrhf : rh.toNat.testBit idx = false := by cases h : rh.toNat.testBit idx <;> simp_all
            simp [hrhf]
        · have hrh0 : rh.toNat.testBit idx = false := by
            have hhi0 := beq_iff_eq.mp (List.all_eq_true.mp triTables10_hi_zero ri (List.mem_range.mpr hriDom))
            have hlt56 : rh.toNat < 2 ^ 56 := by
              have hdiv0 : rh.toNat / 2 ^ 56 = 0 := by
                have := congrArg UInt64.toNat hhi0
                rw [UInt64.toNat_shiftRight, UInt64.toNat_zero, Nat.shiftRight_eq_div_pow] at this
                simpa [rh] using this
              exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos 56)).mp hdiv0
            exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt56 (Nat.pow_le_pow_right (by omega) (by omega)))
          simp [hrh0]
      have hincOk : (((c3l &&& rl) != 0 || (c3h &&& rh) != 0)) = false := by
        simp [hc3Lo, hc3Hi]
      have hbitI : ((1 : UInt32) <<< i.toUInt32).toNat = 2 ^ i := by
        have hiU : i.toUInt32.toNat = i := by simp [Nat.toUInt32, Nat.mod_eq_of_lt (show i < 2 ^ 32 by omega)]
        rw [UInt32.toNat_shiftLeft, UInt32.toNat_one, hiU, Nat.mod_eq_of_lt (show i < 32 by omega),
          Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) (show i < 32 by omega))]
      have hmemInc : m.toUInt32 ∈ (collectRows10 rowsArr minSz
          (if m.testBit 17 = true then (1 : UInt32) <<< 17 else 0)
          i (sz + 1) (cur ||| ((1 : UInt32) <<< i.toUInt32))
          (c1l ||| rl) (c2l ||| (c1l &&& rl)) (c3l ||| (c2l &&& rl))
          (c1h ||| rh) (c2h ||| (c1h &&& rh)) (c3h ||| (c2h &&& rh)) acc).toList := by
        apply ih (by omega) (sz + 1) (cur ||| ((1 : UInt32) <<< i.toUInt32)) _ _ _ _ _ _ acc
        · have hszAdd : (sz + 1).toNat = sz.toNat + 1 := by
            rw [UInt32.toNat_add, UInt32.toNat_one, Nat.mod_eq_of_lt (by omega)]
          rw [hszAdd, hsz, hstepFilter (fun r => m.testBit r), hmi]; simp
        · intro t ht
          rw [UInt32.toNat_or, Nat.testBit_or, hcur t ht, hbitI, Nat.testBit_two_pow]
          by_cases heq : t = i
          · subst heq; simp [hmi]
          · simp [show i ≠ t by omega, show (i + 1 ≤ t) ↔ (i ≤ t) by omega]
        · rw [UInt32.toNat_or, hbitI]
          exact Nat.or_lt_two_pow hcurLt (Nat.pow_lt_pow_right (by omega) hi17)
        · exact hminLe
        · intro idx hidx
          have ⟨h1, h2, h3⟩ := hlo idx hidx
          have hs := hstepFilter (fun r => m.testBit r && triBit idx (rowsArr.getD r 0).toNat)
          have hrlEq : rl.toNat.testBit idx = triBit idx ri := by
            unfold triBit; simp only [hidx, ↓reduceIte]
            have hiU : idx.toUInt64.toNat = idx := by simp [Nat.toUInt64, Nat.mod_eq_of_lt (show idx < 2 ^ 64 by omega)]
            have h1' : ((rl >>> idx.toUInt64) &&& 1).toNat = (rl.toNat / 2 ^ idx) % 2 := by
              rw [UInt64.toNat_and, UInt64.toNat_shiftRight, UInt64.toNat_one, hiU, Nat.mod_eq_of_lt hidx,
                Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
            rw [Nat.testBit_eq_decide_div_mod_eq, ← h1']
            cases hmod : ((rl >>> idx.toUInt64) &&& 1 == 1) with
            | true => have := beq_iff_eq.mp hmod; rw [this]; rfl
            | false =>
              have hne : ((rl >>> idx.toUInt64) &&& 1) ≠ 1 := by intro e; rw [e] at hmod; simp at hmod
              have hneN : ((rl >>> idx.toUInt64) &&& 1).toNat ≠ 1 := fun e => hne (UInt64.toNat_inj.mp e)
              exact decide_eq_false hneN
          simp only [UInt64.toNat_or, UInt64.toNat_and, Nat.testBit_or, Nat.testBit_and, h1, h2, h3, hrlEq]
          rw [hs]
          cases htri : triBit idx ri with
          | false => rw [hmi]; simp
          | true =>
            rw [hmi]
            simp only [Bool.and_true, ↓reduceIte, Bool.or_true]
            refine ⟨?_, ?_, ?_⟩
            · symm; exact decide_eq_true (by omega)
            · apply Bool.eq_iff_iff.mpr; simp; omega
            · apply Bool.eq_iff_iff.mpr; simp; omega
        · intro idx hidx
          have ⟨h1, h2, h3⟩ := hhi idx hidx
          have hs := hstepFilter (fun r => m.testBit r && triBit (64 + idx) (rowsArr.getD r 0).toNat)
          have hrhEq : rh.toNat.testBit idx = triBit (64 + idx) ri := by
            unfold triBit; simp only [show ¬(64 + idx < 64) by omega, ↓reduceIte, Nat.add_sub_cancel_left]
            have hiU : idx.toUInt64.toNat = idx := by simp [Nat.toUInt64, Nat.mod_eq_of_lt (show idx < 2 ^ 64 by omega)]
            have h1' : ((rh >>> idx.toUInt64) &&& 1).toNat = (rh.toNat / 2 ^ idx) % 2 := by
              rw [UInt64.toNat_and, UInt64.toNat_shiftRight, UInt64.toNat_one, hiU, Nat.mod_eq_of_lt (by omega),
                Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
            rw [Nat.testBit_eq_decide_div_mod_eq, ← h1']
            cases hmod : ((rh >>> idx.toUInt64) &&& 1 == 1) with
            | true => have := beq_iff_eq.mp hmod; rw [this]; rfl
            | false =>
              have hne : ((rh >>> idx.toUInt64) &&& 1) ≠ 1 := by intro e; rw [e] at hmod; simp at hmod
              have hneN : ((rh >>> idx.toUInt64) &&& 1).toNat ≠ 1 := fun e => hne (UInt64.toNat_inj.mp e)
              exact decide_eq_false hneN
          simp only [UInt64.toNat_or, UInt64.toNat_and, Nat.testBit_or, Nat.testBit_and, h1, h2, h3, hrhEq]
          rw [hs]
          cases htri : triBit (64 + idx) ri with
          | false => rw [hmi]; simp
          | true =>
            rw [hmi]
            simp only [Bool.and_true, ↓reduceIte, Bool.or_true]
            refine ⟨?_, ?_, ?_⟩
            · symm; exact decide_eq_true (by omega)
            · apply Bool.eq_iff_iff.mpr; simp; omega
            · apply Bool.eq_iff_iff.mpr; simp; omega
      simp only [show rl = triLo10.getD (rowsArr.getD i 0).toNat 0 from rfl,
        show rh = triHi10.getD (rowsArr.getD i 0).toNat 0 from rfl] at hincOk hmemInc
      simp only [hincOk, Bool.false_eq_true, ↓reduceIte]
      split
      · exact hmemInc
      · exact collectRows10_mono rowsArr minSz _ i sz cur c1l c2l c3l c1h c2h c3h _ m.toUInt32 hmemInc

private theorem collectRows10_complete (rowsArr : Array UInt32) (hlen : rowsArr.size = 17)
    (hdom : ∀ i < 17, (rowsArr.getD i 0).toNat < 1024)
    (m : Nat) (hm : m < 262144)
    (hvalid : ∀ t ∈ (Pack.rules (rowsArr.toList.map UInt32.toNat) 10).three, Pack.size (m &&& t) ≤ 3)
    (k : Nat) (hk : k ≤ Pack.size m) (hk1 : 1 ≤ k) (hk17 : k ≤ 18) :
    let all56 : UInt64 := ((1 : UInt64) <<< 56) - 1
    let p1 := collectRows10 rowsArr (k - 1).toUInt32 ((1 : UInt32) <<< 17) 17 0 0 (~~~(0 : UInt64)) 0 0 all56 0 0 #[]
    let p2 := collectRows10 rowsArr k.toUInt32 0 17 0 0 0 0 0 0 0 0 p1
    m.toUInt32 ∈ p2.toList := by
  have hcnt : ∀ idx < 120,
      ((List.range 17).filter fun r => m.testBit r && triBit idx (rowsArr.getD r 0).toNat).length +
        (if m.testBit 17 then 1 else 0) ≤ 3 :=
    fun idx hidx => triple_count_le3 rowsArr hlen hdom m hvalid idx hidx
  have hszSplit : Pack.size m =
      ((List.range 17).filter fun r => m.testBit r).length + (if m.testBit 17 then 1 else 0) := by
    unfold Pack.size
    rw [Bridge.packBits_eq_count, show List.range 18 = List.range 17 ++ [17] from List.range_succ,
      List.filter_append, List.length_append]
    cases h17 : m.testBit 17 <;> simp [h17]
  have h17nil (p : Nat → Bool) :
      ((List.range 17).filter fun r => decide (17 ≤ r) && p r) = [] :=
    List.filter_eq_nil_iff.mpr fun r hr => by have := List.mem_range.mp hr; simp; omega
  have hnot0 : (~~~(0 : UInt64)).toNat = 2 ^ 64 - 1 := by decide
  have hall56 : (((1 : UInt64) <<< 56) - 1).toNat = 2 ^ 56 - 1 := by decide
  cases htop : m.testBit 17 with
  | true =>
    have hmem1 : m.toUInt32 ∈ (collectRows10 rowsArr (k - 1).toUInt32 ((1 : UInt32) <<< 17) 17 0 0
        (~~~(0 : UInt64)) 0 0 (((1 : UInt64) <<< 56) - 1) 0 0 #[]).toList := by
      have hsub := collectRows10_complete_aux rowsArr hdom m hm (k - 1).toUInt32 hcnt 17 (by omega)
        0 0 (~~~(0 : UInt64)) 0 0 (((1 : UInt64) <<< 56) - 1) 0 0 #[]
        (by rw [h17nil]; rfl)
        (fun t ht => by simp [show ¬(17 ≤ t) by omega])
        (by decide)
        (by simp [Nat.toUInt32, Nat.mod_eq_of_lt (show k - 1 < 2 ^ 32 by omega)]; rw [hszSplit, htop] at hk; simp at hk; omega)
        (fun idx hidx => by
          rw [h17nil]; simp only [List.length_nil, htop, ↓reduceIte, Nat.zero_add, UInt64.toNat_zero, Nat.zero_testBit]
          have hbit1 : (~~~(0 : UInt64)).toNat.testBit idx = true := by
            rw [hnot0, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hidx
          exact ⟨by rw [hbit1]; rfl, rfl, rfl⟩)
        (fun idx hidx => by
          rw [h17nil]; simp only [List.length_nil, htop, ↓reduceIte, Nat.zero_add, UInt64.toNat_zero, Nat.zero_testBit]
          have hbit1 : (((1 : UInt64) <<< 56) - 1).toNat.testBit idx = true := by
            rw [hall56, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hidx
          exact ⟨by rw [hbit1]; rfl, rfl, rfl⟩)
      simpa [htop] using hsub
    exact collectRows10_mono rowsArr k.toUInt32 0 17 0 0 0 0 0 0 0 0 _ m.toUInt32 hmem1
  | false =>
    let p1 := collectRows10 rowsArr (k - 1).toUInt32 ((1 : UInt32) <<< 17) 17 0 0
        (~~~(0 : UInt64)) 0 0 (((1 : UInt64) <<< 56) - 1) 0 0 #[]
    have hsub := collectRows10_complete_aux rowsArr hdom m hm k.toUInt32 hcnt 17 (by omega)
      0 0 0 0 0 0 0 0 p1
      (by rw [h17nil]; rfl)
      (fun t ht => by simp [show ¬(17 ≤ t) by omega])
      (by decide)
      (by simp [Nat.toUInt32, Nat.mod_eq_of_lt (show k < 2 ^ 32 by omega)]; rw [hszSplit, htop] at hk; simp at hk; omega)
      (fun idx _ => by rw [h17nil]; simp [htop])
      (fun idx _ => by rw [h17nil]; simp [htop])
    simpa [htop] using hsub

private theorem allIdx_true (a : Array UInt32) (f : Nat → UInt32 → Bool) :
    ∀ i, allIdx a i f = true → ∀ j, i ≤ j → (hj : j < a.size) → f j a[j] = true := by
  intro i
  induction h : a.size - i generalizing i with
  | zero =>
    intro _ j hij hj; omega
  | succ d ih =>
    intro hall j hij hj
    unfold allIdx at hall
    have hi : i < a.size := by omega
    simp only [hi, ↓reduceDIte] at hall
    cases hfi : f i a[i] with
    | false => simp [hfi] at hall
    | true =>
      simp only [hfi, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hall
      by_cases heq : j = i
      · subst heq; exact hfi
      · exact ih (i + 1) (by omega) hall j (by omega) hj

private theorem exists_min_index (a : Array UInt32) (cs : List UInt32) (hne : cs ≠ [])
    (hmem : ∀ u ∈ cs, u ∈ a.toList) :
    ∃ (k : Nat) (hk : k < cs.length) (i : Nat) (hi : i < a.size),
      a[i] = cs[k] ∧ ∀ u ∈ cs, ∃ j, i ≤ j ∧ ∃ hj : j < a.size, a[j] = u := by
  induction cs with
  | nil => exact False.elim (hne rfl)
  | cons x xs ih =>
    have hx := hmem x (by simp)
    obtain ⟨ix, hix, hax⟩ := List.getElem_of_mem hx
    have hix' : ix < a.size := by simpa using hix
    have hax' : a[ix]'hix' = x := hax
    cases xs with
    | nil =>
      refine ⟨0, by simp, ix, hix', hax', ?_⟩
      intro u hu; simp at hu; subst hu
      exact ⟨ix, Nat.le_refl _, hix', hax'⟩
    | cons y ys =>
      obtain ⟨k, hk, i, hi, hai, hmin⟩ := ih (by simp) (fun u hu => hmem u (by simp [hu]))
      by_cases hle : ix ≤ i
      · refine ⟨0, by simp, ix, hix', hax', ?_⟩
        intro u hu
        simp only [List.mem_cons] at hu
        rcases hu with rfl | hu
        · exact ⟨ix, Nat.le_refl _, hix', hax'⟩
        · obtain ⟨j, hj, hjsz, haj⟩ := hmin u (by simpa using hu)
          exact ⟨j, Nat.le_trans hle hj, hjsz, haj⟩
      · refine ⟨k + 1, by simp only [List.length_cons] at hk ⊢; omega, i, hi, hai, ?_⟩
        intro u hu
        simp only [List.mem_cons] at hu
        rcases hu with rfl | hu
        · exact ⟨ix, by omega, hix', hax'⟩
        · exact hmin u (by simpa using hu)

private theorem remove_at_props {α : Type} (R : α → α → Prop) (hSym : ∀ x y, R x y → R y x)
    (l : List α) (k : Nat) (hk : k < l.length) (hpw : l.Pairwise R) :
    ∃ l' : List α, l'.length + 1 = l.length ∧
      (∀ f : α → Nat, (l'.map f).sum + f (l[k]'hk) = (l.map f).sum) ∧
      (∀ x ∈ l', x ∈ l) ∧
      (∀ x ∈ l', R (l[k]'hk) x) ∧
      l'.Pairwise R := by
  induction l generalizing k with
  | nil => simp at hk
  | cons a as ih =>
    cases k with
    | zero =>
      obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hpw
      exact ⟨as, by simp, fun f => by simp [Nat.add_comm], fun x hx => by simp [hx], hhead, htail⟩
    | succ k =>
      obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hpw
      obtain ⟨as', hlen, hsum, hsub, hrel, hpw'⟩ := ih k (by simp at hk; omega) htail
      refine ⟨a :: as', by simp; omega, ?_, ?_, ?_, ?_⟩
      · intro f
        have := hsum f
        simp only [List.map_cons, List.sum_cons, List.getElem_cons_succ]
        omega
      · intro x hx
        simp only [List.mem_cons] at hx ⊢
        rcases hx with rfl | hx
        · left; rfl
        · right; exact hsub x hx
      · intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact hSym x _ (hhead _ (List.getElem_mem _))
        · exact hrel x hx
      · exact List.pairwise_cons.mpr ⟨fun x hx => hhead x (hsub x hx), hpw'⟩

private theorem noExcessHigh_sound (two : Array UInt32) :
    ∀ (rem needExc : Nat) (high : Array UInt32),
      noExcessHigh two rem needExc high = true →
      ∀ cs : List UInt32, cs.length ≤ rem →
        (∀ u ∈ cs, u ∈ high.toList) →
        cs.Pairwise (fun u v => two.all (fun t => Fast10.thin32 ((u &&& v) &&& t)) = true) →
        (cs.map fun u => (Fast10.pop32 u).toNat - 10).sum < needExc := by
  intro rem
  induction rem with
  | zero =>
    intro needExc high hpass cs hlen _ _
    cases needExc with
    | zero => simp [noExcessHigh] at hpass
    | succ n =>
      have : cs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst this; simp
  | succ rem ih =>
    intro needExc high hpass cs hlen hmem hpw
    cases needExc with
    | zero => simp [noExcessHigh] at hpass
    | succ need =>
      cases cs with
      | nil => simp
      | cons c0 cs0 =>
        unfold noExcessHigh at hpass
        obtain ⟨k, hk, i, hi, hai, hmin⟩ := exists_min_index high (c0 :: cs0) (by simp) hmem
        have hstep := allIdx_true high _ 0 hpass i (Nat.zero_le _) hi
        dsimp only at hstep
        by_cases hbig : (Fast10.pop32 high[i]).toNat - 10 ≥ need + 1
        · simp [hbig] at hstep
        · simp only [hbig, ↓reduceIte] at hstep
          have hSym : ∀ x y : UInt32,
              (two.all fun t => Fast10.thin32 ((x &&& y) &&& t)) = true →
              (two.all fun t => Fast10.thin32 ((y &&& x) &&& t)) = true := by
            intro x y h
            have hcomm : x &&& y = y &&& x := by
              apply UInt32.toNat_inj.mp; rw [UInt32.toNat_and, UInt32.toNat_and, Nat.and_comm]
            rwa [← hcomm]
          obtain ⟨cs', hlen', hsum', hsub', hrel', hpw'⟩ :=
            remove_at_props _ hSym (c0 :: cs0) k hk hpw
          have hmemNext : ∀ u ∈ cs', u ∈ ((high.extract i high.size).filter fun n =>
              two.all fun t => Fast10.thin32 ((high[i] &&& n) &&& t)).toList := by
            intro u hu
            rw [Array.toList_filter, List.mem_filter]
            refine ⟨?_, ?_⟩
            · obtain ⟨j, hij, hjsz, haj⟩ := hmin u (hsub' u hu)
              rw [← haj]
              have hlt : j - i < (high.extract i high.size).size := by
                rw [Array.size_extract]; omega
              have hget : (high.extract i high.size)[j - i]'hlt = high[j]'hjsz := by
                rw [Array.getElem_extract]; congr 1; omega
              rw [← hget]
              exact Array.getElem_mem_toList hlt
            · rw [hai]; exact hrel' u hu
          have hlt := ih (need + 1 - ((Fast10.pop32 high[i]).toNat - 10)) _ hstep cs' (by omega) hmemNext hpw'
          have hs := hsum' (fun u => (Fast10.pop32 u).toNat - 10)
          rw [← hai] at hs
          omega

private theorem pop32_eq_pack (m : UInt32) : Fast10.pop32 m = Pack.pop32 m := by
  rfl

private theorem thin32_eq_pack (x : UInt32) : Fast10.thin32 x = Pack.thin32 x := by
  rfl

private theorem leafReject10_sound (outNeed : Nat) (revRows : List UInt32)
    (hlen : revRows.length = 17) (hdom : ∀ r ∈ revRows, r.toNat < 1024)
    (hout : 80 < outNeed)
    (hpass : leafReject10 outNeed revRows = true)
    {outs : List Nat} (hol : outs.length = 8)
    (hadm : Pack.Admissible (Pack.rules (revRows.reverse.map UInt32.toNat) 10) outs) :
    (outs.map Pack.size).sum < outNeed := by
  unfold leafReject10 at hpass
  dsimp only at hpass
  generalize hrowsDef : revRows.reverse.toArray = rowsArr at hpass
  have hrowsSz : rowsArr.size = 17 := by rw [← hrowsDef]; simp [hlen]
  have hrowsListRaw : rowsArr.toList = revRows.reverse := by
    rw [← hrowsDef]
  have hrowsDom : ∀ i < 17, (rowsArr.getD i 0).toNat < 1024 := by
    intro i hi
    have hi' : i < rowsArr.size := by omega
    have hget : rowsArr.getD i 0 = rowsArr[i]'hi' := by simp [Array.getD, hi']
    rw [hget]
    have hmem : rowsArr[i]'hi' ∈ revRows := by
      have h1 : rowsArr[i]'hi' ∈ rowsArr.toList := Array.getElem_mem_toList hi'
      rw [hrowsListRaw] at h1
      exact List.mem_reverse.mp h1
    exact hdom _ hmem
  have hrowsList : rowsArr.toList.map UInt32.toNat = revRows.reverse.map UInt32.toNat := by
    rw [hrowsListRaw]
  generalize hhighDef : collectRows10 rowsArr 11 0 17 0 0 0 0 0 0 0 0
      (collectRows10 rowsArr 10 ((1 : UInt32) <<< 17) 17 0 0 (~~~(0 : UInt64)) 0 0 (((1 : UInt64) <<< 56) - 1) 0 0 #[]) = high at hpass
  have hhighComp : ∀ m < 262144, (∀ t ∈ (Pack.rules (revRows.reverse.map UInt32.toNat) 10).three, Pack.size (m &&& t) ≤ 3) →
      10 < Pack.size m → m.toUInt32 ∈ high.toList := by
    intro m hm hval hgt
    rw [← hrowsList] at hval
    rw [← hhighDef]
    exact collectRows10_complete rowsArr hrowsSz hrowsDom m hm hval 11 (by omega) (by omega) (by omega)
  split at hpass
  · rename_i hemp
    have hnoHigh : ∀ m ∈ outs, Pack.size m ≤ 10 := by
      intro m hm
      by_cases hgt : 10 < Pack.size m
      · obtain ⟨hlt, hval⟩ := hadm.1 m hm
        have hmem := hhighComp m hlt hval hgt
        have hsz0 : high.size = 0 := by simpa [Array.isEmpty] using hemp
        have hnil : high.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using hsz0)
        rw [hnil] at hmem; simp at hmem
      · omega
    have hsumLe : (outs.map Pack.size).sum ≤ 10 * outs.length := by
      clear hpass hemp hhighComp hadm hol
      induction outs with
      | nil => simp
      | cons x xs ih =>
        have hx := hnoHigh x (by simp)
        have hxs := ih (fun y hy => hnoHigh y (by simp [hy]))
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        omega
    omega
  · split at hpass
    · rename_i hexc
      let r := Pack.rules (revRows.reverse.map UInt32.toNat) 10
      let two := Pack.fastList r.two
      have hexc' : noExcessHigh two 8 (outNeed - 80) high = true := by
        simpa only [two, r, ← hrowsList] using hexc
      let hiOuts := outs.filter fun m => decide (10 < Pack.size m)
      let hiU := hiOuts.map Nat.toUInt32
      have hhiLen : hiU.length ≤ 8 := by
        simp only [hiU, List.length_map]
        exact Nat.le_trans (List.length_filter_le _ _) (by omega)
      have hhiMem : ∀ u ∈ hiU, u ∈ high.toList := by
        intro u hu
        obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hu
        have ⟨hmOuts, hmGt⟩ := List.mem_filter.mp hm
        obtain ⟨hlt, hval⟩ := hadm.1 m hmOuts
        exact hhighComp m hlt hval (of_decide_eq_true hmGt)
      have hhiPw : hiU.Pairwise (fun u v => two.all (fun t => Fast10.thin32 ((u &&& v) &&& t)) = true) := by
        have hsub : hiOuts.Sublist outs := List.filter_sublist
        have hpwNat : hiOuts.Pairwise (fun a b => ∀ t ∈ r.two, Pack.size (a &&& b &&& t) ≤ 3) :=
          hadm.2.sublist hsub
        refine List.pairwise_map.mpr (hpwNat.imp_of_mem ?_)
        intro a b ha hb hrel
        have haO := hsub.subset ha
        have hbO := hsub.subset hb
        have haLt := (hadm.1 a haO).1
        rw [Array.all_eq_true]
        intro idx hidx
        have hmemT : two[idx]'hidx ∈ two.toList := Array.getElem_mem_toList hidx
        obtain ⟨t0, ht0, heqT⟩ := Pack.fastList_sub r.two (two[idx]'hidx) hmemT
        rw [← heqT, thin32_eq_pack]
        have heq : (a.toUInt32 &&& b.toUInt32) &&& t0.toUInt32 = (a &&& b &&& t0).toUInt32 := by
          apply UInt32.toNat_inj.mp
          apply Nat.eq_of_testBit_eq
          intro k
          simp only [UInt32.toNat_and, Nat.toUInt32, UInt32.toNat_ofNat', Nat.testBit_and, Nat.testBit_mod_two_pow]
          by_cases hk : k < 32 <;> simp [hk]
        rw [heq]
        exact Pack.thin32_correct _ (Nat.lt_of_le_of_lt Nat.and_le_left (Nat.lt_of_le_of_lt Nat.and_le_left haLt)) (hrel t0 ht0)
      have hltExc := noExcessHigh_sound two 8 (outNeed - 80) high hexc' hiU hhiLen hhiMem hhiPw
      have hsumSplit : (outs.map Pack.size).sum ≤ 10 * outs.length + (hiU.map fun u => (Fast10.pop32 u).toNat - 10).sum := by
        have hEqSum : (hiU.map fun u => (Fast10.pop32 u).toNat - 10).sum =
            (hiOuts.map fun m => Pack.size m - 10).sum := by
          simp only [hiU, List.map_map]
          apply congrArg List.sum
          apply List.map_congr_left
          intro m hm
          have hmO := (List.mem_filter.mp hm).1
          have hlt := (hadm.1 m hmO).1
          simp only [Function.comp_def, pop32_eq_pack, Pack.pop32_eq m hlt]
        rw [hEqSum]
        have haux : ∀ l : List Nat, (l.map Pack.size).sum ≤
            10 * l.length + ((l.filter fun m => decide (10 < Pack.size m)).map fun m => Pack.size m - 10).sum := by
          intro l
          induction l with
          | nil => simp
          | cons x xs ih =>
            by_cases hgt : 10 < Pack.size x
            · simp [hgt]; omega
            · simp [hgt]; omega
        exact haux outs
      omega
    · refine Pack.unorderedWithPools ?_ ?_ hpass hol hadm
      · intro m hm hval hge
        rw [← hrowsList] at hval
        exact collectRows10_complete rowsArr hrowsSz hrowsDom m hm hval 10 hge (by omega) (by omega)
      · intro m hm hval hgt
        exact hhighComp m hm hval hgt

-- ============================================================
-- Depth-4 prefix canonicality soundness: isCanon4_sound
-- ============================================================

private theorem exists_perm_map {α β : Type} (f : α → β) {l : List β} {c : List α}
    (hp : l.Perm (c.map f)) : ∃ c' : List α, c'.Perm c ∧ c'.map f = l := by
  induction l generalizing c with
  | nil =>
    have hlen : c.length = 0 := by have := hp.length_eq; simp at this; exact this.symm
    exact ⟨[], List.eq_nil_of_length_eq_zero hlen ▸ .refl _, rfl⟩
  | cons b bs ih =>
    have hmem : b ∈ c.map f := hp.subset (by simp)
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hmem
    obtain ⟨u, v, rfl⟩ := List.mem_iff_append.mp ha
    have hpc : (a :: (u ++ v)).Perm (u ++ a :: v) := List.perm_middle.symm
    have hp' : (f a :: bs).Perm (f a :: (u ++ v).map f) := hp.trans (hpc.symm.map f)
    obtain ⟨c', hc', heq⟩ := ih hp'.cons_inv
    exact ⟨a :: c', (hc'.cons a).trans hpc, by simp [heq]⟩

private theorem rowFromCols_eq_mask (M : Square) (x0 x1 x2 x3 : I) (c : List I) (hc : c.length ≤ 10) :
    let colKey (u : I) : UInt32 :=
      (if M x0 u then 8 else 0) ||| (if M x1 u then 4 else 0) |||
      (if M x2 u then 2 else 0) ||| (if M x3 u then 1 else 0)
    rowFromCols (c.map colKey) 8 = (mask (M x0) c).toUInt32 ∧
    rowFromCols (c.map colKey) 4 = (mask (M x1) c).toUInt32 ∧
    rowFromCols (c.map colKey) 2 = (mask (M x2) c).toUInt32 ∧
    rowFromCols (c.map colKey) 1 = (mask (M x3) c).toUInt32 := by
  intro colKey
  have hbit (bit : UInt32) (p : I → Bool)
      (hmatch : ∀ u, ((colKey u &&& bit) != 0) = p u) :
      ∀ l : List I, l.length ≤ 10 → rowFromCols (l.map colKey) bit = (mask p l).toUInt32 := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons u us ih =>
      intro hlen
      simp only [List.map_cons, rowFromCols, List.foldr_cons, mask]
      change ((rowFromCols (us.map colKey) bit <<< 1) ||| (if (colKey u &&& bit) != 0 then 1 else 0)) =
        ((if p u then 1 else 0) + 2 * mask p us).toUInt32
      rw [ih (by simp at hlen; omega), hmatch u]
      have hfits : mask p us < 2 ^ us.length := fits p us
      have husLen : us.length ≤ 9 := by simp only [List.length_cons] at hlen; omega
      have hpow : 2 ^ us.length ≤ 2 ^ 9 := Nat.pow_le_pow_right (by omega) husLen
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_or, UInt32.toNat_shiftLeft]
      have hmU : (mask p us).toUInt32.toNat = mask p us := by
        simp [Nat.toUInt32, Nat.mod_eq_of_lt (show mask p us < 2 ^ 32 by omega)]
      rw [hmU, show (1 : UInt32).toNat % 32 = 1 by decide, Nat.shiftLeft_eq, Nat.pow_one]
      have hlt2 : mask p us * 2 < 2 ^ 32 := by omega
      rw [Nat.mod_eq_of_lt hlt2]
      cases p u with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, UInt32.toNat_zero, Nat.or_zero, Nat.zero_add,
          Nat.toUInt32, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (show 2 * mask p us < 2 ^ 32 by omega)]
        omega
      | true =>
        simp only [↓reduceIte, UInt32.toNat_one, Nat.toUInt32, UInt32.toNat_ofNat',
          Nat.mod_eq_of_lt (show 1 + 2 * mask p us < 2 ^ 32 by omega)]
        have hor : (mask p us * 2) ||| 1 = 1 + 2 * mask p us := by
          apply Nat.eq_of_testBit_eq
          intro t
          rw [Nat.testBit_or]
          cases t with
          | zero => simp [Nat.testBit_zero]
          | succ t =>
            have h1 : (mask p us * 2) / 2 = mask p us := by omega
            have h2 : (1 + 2 * mask p us) / 2 = mask p us := by omega
            rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ, h1, h2]
            simp
        exact hor
  refine ⟨hbit 8 (M x0) ?_ c hc, hbit 4 (M x1) ?_ c hc, hbit 2 (M x2) ?_ c hc, hbit 1 (M x3) ?_ c hc⟩
  · intro u; dsimp only [colKey]; cases M x0 u <;> cases M x1 u <;> cases M x2 u <;> cases M x3 u <;> rfl
  · intro u; dsimp only [colKey]; cases M x0 u <;> cases M x1 u <;> cases M x2 u <;> cases M x3 u <;> rfl
  · intro u; dsimp only [colKey]; cases M x0 u <;> cases M x1 u <;> cases M x2 u <;> cases M x3 u <;> rfl
  · intro u; dsimp only [colKey]; cases M x0 u <;> cases M x1 u <;> cases M x2 u <;> cases M x3 u <;> rfl

private theorem mask_testBit_eq (p : I → Bool) (c : List I) (j : Nat) (hj : j < c.length) :
    (mask p c).testBit j = p (c[j]'hj) := by
  induction c generalizing j with
  | nil => simp at hj
  | cons u us ih =>
    cases j with
    | zero =>
      simp only [mask, Nat.testBit_zero, List.getElem_cons_zero]
      cases p u <;> simp
    | succ j =>
      simp only [Nat.testBit_succ, List.getElem_cons_succ]
      have hdiv : mask p (u :: us) / 2 = mask p us := by simp only [mask]; split <;> omega
      rw [hdiv]
      exact ih j (by simp at hj; omega)

private theorem isCanon4_sound (M : Square) (x0 x1 x2 x3 : I) (rest c : List I)
    (hc : c.length = 10) (can : Canon M (x0 :: x1 :: x2 :: x3 :: rest) c) :
    isCanon4 (mask (M x0) c).toUInt32 (mask (M x1) c).toUInt32
      (mask (M x2) c).toUInt32 (mask (M x3) c).toUInt32 = true := by
  unfold isCanon4
  rw [List.all_eq_true]
  rintro ⟨i0, i1, i2, i3⟩ hmem
  dsimp only
  let r0 := (mask (M x0) c).toUInt32
  let r1 := (mask (M x1) c).toUInt32
  let r2 := (mask (M x2) c).toUInt32
  let r3 := (mask (M x3) c).toUInt32
  let getR : Nat → UInt32 | 0 => r0 | 1 => r1 | 2 => r2 | _ => r3
  let getX : Nat → I | 0 => x0 | 1 => x1 | 2 => x2 | _ => x3
  have hgetEq : ∀ k < 4, getR k = (mask (M (getX k)) c).toUInt32 := by
    intro k hk; match k with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl
  have hpermIdx : [i0, i1, i2, i3].Perm [0, 1, 2, 3] ∧ i0 < 4 ∧ i1 < 4 ∧ i2 < 4 ∧ i3 < 4 := by
    have haux : ∀ p ∈ perms4, [p.1, p.2.1, p.2.2.1, p.2.2.2].Perm [0, 1, 2, 3] ∧
        p.1 < 4 ∧ p.2.1 < 4 ∧ p.2.2.1 < 4 ∧ p.2.2.2 < 4 := by
      intro p hp
      simp only [perms4, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨by decide, by decide, by decide, by decide, by decide⟩
    exact haux (i0, i1, i2, i3) hmem
  rcases hpermIdx with ⟨hperm4, hi0, hi1, hi2, hi3⟩
  change (if (Fast10.pop32 (getR i0) != Fast10.pop32 r0 ||
      Fast10.pop32 (getR i1) != Fast10.pop32 r1 ||
      Fast10.pop32 (getR i2) != Fast10.pop32 r2 ||
      Fast10.pop32 (getR i3) != Fast10.pop32 r3) = true then true else _) = true
  by_cases hpop : (Fast10.pop32 (getR i0) != Fast10.pop32 r0 ||
      Fast10.pop32 (getR i1) != Fast10.pop32 r1 ||
      Fast10.pop32 (getR i2) != Fast10.pop32 r2 ||
      Fast10.pop32 (getR i3) != Fast10.pop32 r3) = true
  · rw [if_pos hpop]
  · rw [if_neg hpop]
    have hpopNe := hpop
    simp only [Bool.or_eq_true, bne_iff_ne, not_or, Decidable.not_not] at hpopNe
    rcases hpopNe with ⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩
    let a0 := getR i0; let a1 := getR i1; let a2 := getR i2; let a3 := getR i3
    let y0 := getX i0; let y1 := getX i1; let y2 := getX i2; let y3 := getX i3
    let colKey (u : I) : UInt32 :=
      (if M y0 u then 8 else 0) ||| (if M y1 u then 4 else 0) |||
      (if M y2 u then 2 else 0) ||| (if M y3 u then 1 else 0)
    have hhistEq : (List.range 10).map (colHist4 a0 a1 a2 a3) = c.map colKey := by
      apply List.ext_getElem (by simp [hc])
      intro j hj1 hj2
      simp only [List.getElem_map, List.getElem_range]
      have hj10 : j < 10 := by simpa using hj1
      have hjb (x : I) : (((mask (M x) c).toUInt32 >>> j.toUInt32) &&& 1) = if M x (c[j]'(by omega)) then 1 else 0 := by
        have hmLt : mask (M x) c < 1024 := by simpa [hc] using fits (M x) c
        apply UInt32.toNat_inj.mp
        rw [UInt32.toNat_and, UInt32.toNat_shiftRight, UInt32.toNat_one]
        have hmU : (mask (M x) c).toUInt32.toNat = mask (M x) c := by
          simp [Nat.toUInt32, Nat.mod_eq_of_lt (show mask (M x) c < 2 ^ 32 by omega)]
        have hjU : j.toUInt32.toNat = j := by
          simp [Nat.toUInt32, Nat.mod_eq_of_lt (show j < 2 ^ 32 by omega)]
        rw [hmU, hjU, Nat.mod_eq_of_lt (show j < 32 by omega), Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
        have htb := mask_testBit_eq (M x) c j (by omega)
        rw [Nat.testBit_eq_decide_div_mod_eq] at htb
        cases hMx : M x (c[j]'(by omega)) with
        | true => rw [hMx] at htb; simpa using of_decide_eq_true htb
        | false =>
          rw [hMx] at htb
          have hne := of_decide_eq_false htb
          have hlt2 : (mask (M x) c / 2 ^ j) % 2 < 2 := Nat.mod_lt _ (by omega)
          simp; omega
      unfold colHist4 colKey
      change ((((getR i0 >>> j.toUInt32) &&& 1) <<< 3) ||| (((getR i1 >>> j.toUInt32) &&& 1) <<< 2) |||
        (((getR i2 >>> j.toUInt32) &&& 1) <<< 1) ||| ((getR i3 >>> j.toUInt32) &&& 1)) = _
      rw [hgetEq i0 hi0, hgetEq i1 hi1, hgetEq i2 hi2, hgetEq i3 hi3,
        hjb y0, hjb y1, hjb y2, hjb y3]
      cases M y0 (c[j]'(by omega)) <;> cases M y1 (c[j]'(by omega)) <;>
        cases M y2 (c[j]'(by omega)) <;> cases M y3 (c[j]'(by omega)) <;> decide
    have hsortPerm : (((List.range 10).map (colHist4 a0 a1 a2 a3)).mergeSort (fun x y => decide (x ≥ y))).Perm (c.map colKey) :=
      hhistEq ▸ List.mergeSort_perm _ _
    obtain ⟨c', hcPerm, hcolsEq'⟩ := exists_perm_map colKey hsortPerm
    have hcolsEq : ((List.range 10).map (colHist4 a0 a1 a2 a3)).mergeSort (fun x y => decide (x ≥ y)) =
        c'.map colKey := hcolsEq'.symm
    have hcLen : c'.length = 10 := hcPerm.length_eq.trans hc
    have hrowsEq := rowFromCols_eq_mask M y0 y1 y2 y3 c' (by omega)
    let cols := ((List.range 10).map (colHist4 a0 a1 a2 a3)).mergeSort (fun x y => decide (x ≥ y))
    change (!(decide (rowFromCols cols 8 < r0) || (rowFromCols cols 8 == r0 &&
      (decide (rowFromCols cols 4 < r1) || (rowFromCols cols 4 == r1 &&
      (decide (rowFromCols cols 2 < r2) || (rowFromCols cols 2 == r2 &&
      decide (rowFromCols cols 1 < r3)))))))) = true
    have hcolsEq2 : cols = c'.map colKey := hcolsEq
    rw [hcolsEq2, hrowsEq.1, hrowsEq.2.1, hrowsEq.2.2.1, hrowsEq.2.2.2]
    have hrPerm : (y0 :: y1 :: y2 :: y3 :: rest).Perm (x0 :: x1 :: x2 :: x3 :: rest) := by
      have hmap : ([i0, i1, i2, i3].map getX).Perm ([0, 1, 2, 3].map getX) := hperm4.map getX
      exact hmap.append_right rest
    have hbitsEq (y x : I) (hp : Fast10.pop32 (mask (M y) c).toUInt32 = Fast10.pop32 (mask (M x) c).toUInt32) :
        bits 10 (mask (M y) c') = bits 10 (mask (M x) c) := by
      have h1 : bits 10 (mask (M y) c') = bits 10 (mask (M y) c) := by
        have h1' : bits 10 (mask (M y) c') = (c'.filter (M y)).length := by rw [← hcLen, count]
        have h2' : bits 10 (mask (M y) c) = (c.filter (M y)).length := by rw [← hc, count]
        rw [h1', h2']; exact (hcPerm.filter (M y)).length_eq
      rw [h1]
      have hltY : mask (M y) c < 1024 := by simpa [hc] using fits (M y) c
      have hltX : mask (M x) c < 1024 := by simpa [hc] using fits (M x) c
      have hpopBits (m : Nat) (hm : m < 1024) : (Fast10.pop32 m.toUInt32).toNat = bits 10 m := by
        have htab : (List.range 1024).all (fun n => (Fast10.pop32 n.toUInt32).toNat == bits 10 n) = true := by
          native_decide
        exact beq_iff_eq.mp (List.all_eq_true.mp htab m (List.mem_range.mpr hm))
      rw [← hpopBits _ hltY, ← hpopBits _ hltX, hp]
    have hb0 : bits 10 (mask (M y0) c') = bits 10 (mask (M x0) c) := hbitsEq y0 x0 (by simpa [getR, hgetEq i0 hi0] using hp0)
    have hb1 : bits 10 (mask (M y1) c') = bits 10 (mask (M x1) c) := hbitsEq y1 x1 (by simpa [getR, hgetEq i1 hi1] using hp1)
    have hb2 : bits 10 (mask (M y2) c') = bits 10 (mask (M x2) c) := hbitsEq y2 x2 (by simpa [getR, hgetEq i2 hi2] using hp2)
    have hb3 : bits 10 (mask (M y3) c') = bits 10 (mask (M x3) c) := hbitsEq y3 x3 (by simpa [getR, hgetEq i3 hi3] using hp3)
    have hltKey (y x : I) (hb : bits 10 (mask (M y) c') = bits 10 (mask (M x) c))
        (hlt : (mask (M y) c').toUInt32 < (mask (M x) c).toUInt32) :
        key 10 (mask (M y) c') < key 10 (mask (M x) c) := by
      have hly : mask (M y) c' < 1024 := by simpa [hcLen] using fits (M y) c'
      have hlx : mask (M x) c < 1024 := by simpa [hc] using fits (M x) c
      have hltN : mask (M y) c' < mask (M x) c := by
        rw [UInt32.lt_iff_toNat_lt] at hlt
        simpa [Nat.toUInt32, Nat.mod_eq_of_lt (show mask (M y) c' < 2 ^ 32 by omega),
          Nat.mod_eq_of_lt (show mask (M x) c < 2 ^ 32 by omega)] using hlt
      unfold key; rw [hb]; omega
    have heqKey (y x : I) (hb : bits 10 (mask (M y) c') = bits 10 (mask (M x) c))
        (heq : (mask (M y) c').toUInt32 = (mask (M x) c).toUInt32) :
        key 10 (mask (M y) c') = key 10 (mask (M x) c) := by
      have hly : mask (M y) c' < 1024 := by simpa [hcLen] using fits (M y) c'
      have hlx : mask (M x) c < 1024 := by simpa [hc] using fits (M x) c
      have heqN : mask (M y) c' = mask (M x) c := by
        have := congrArg UInt32.toNat heq
        simpa [Nat.toUInt32, Nat.mod_eq_of_lt (show mask (M y) c' < 2 ^ 32 by omega),
          Nat.mod_eq_of_lt (show mask (M x) c < 2 ^ 32 by omega)] using this
      unfold key; rw [hb, heqN]
    have hnotLess := can (y0 :: y1 :: y2 :: y3 :: rest) c' hrPerm hcPerm
    simp only [keys, List.map_cons, hcLen, hc] at hnotLess
    cases hcond : (decide ((mask (M y0) c').toUInt32 < r0) ||
      ((mask (M y0) c').toUInt32 == r0 && (decide ((mask (M y1) c').toUInt32 < r1) ||
      ((mask (M y1) c').toUInt32 == r1 && (decide ((mask (M y2) c').toUInt32 < r2) ||
      ((mask (M y2) c').toUInt32 == r2 && decide ((mask (M y3) c').toUInt32 < r3))))))) with
    | false => rfl
    | true =>
      exfalso
      apply hnotLess
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
      rcases hcond with h0 | ⟨e0, h1 | ⟨e1, h2 | ⟨e2, h3⟩⟩⟩
      · exact .rel (hltKey y0 x0 hb0 h0)
      · rw [heqKey y0 x0 hb0 e0]; exact .cons (.rel (hltKey y1 x1 hb1 h1))
      · rw [heqKey y0 x0 hb0 e0, heqKey y1 x1 hb1 e1]; exact .cons (.cons (.rel (hltKey y2 x2 hb2 h2)))
      · rw [heqKey y0 x0 hb0 e0, heqKey y1 x1 hb1 e1, heqKey y2 x2 hb2 e2]
        exact .cons (.cons (.cons (.rel (hltKey y3 x3 hb3 h3))))

-- ============================================================
-- DFS bitset-pool soundness: dfsPool10_sound & width10Load_sound
-- ============================================================

private theorem bks10_complete (m : Nat) (hm : m < 1024) :
    ∃ idx < (bks10.getD (bits 10 m) #[]).size, (bks10.getD (bits 10 m) #[]).getD idx 0 = m.toUInt32 := by
  have htab : (List.range 1024).all (fun n =>
      let bk := bks10.getD (bits 10 n) #[]
      (List.range bk.size).any fun idx => bk.getD idx 0 == n.toUInt32) = true := by native_decide
  have h1 := List.all_eq_true.mp htab m (List.mem_range.mpr hm)
  obtain ⟨idx, hidx, heq⟩ := List.any_eq_true.mp h1
  exact ⟨idx, List.mem_range.mp hidx, beq_iff_eq.mp heq⟩

private theorem bks10_size_lt (d : Nat) (hd : d ≤ 10) :
    (bks10.getD d #[]).size < 256 := by
  have htab : (List.range 11).all (fun k => (bks10.getD k #[]).size < 256) = true := by native_decide
  exact of_decide_eq_true (List.all_eq_true.mp htab d (List.mem_range.mpr (by omega)))

private theorem bks10_mono (d : Nat) (hd : d ≤ 10) (i j : Nat)
    (hi : i < (bks10.getD d #[]).size) (hj : j < (bks10.getD d #[]).size)
    (hlt : ((bks10.getD d #[]).getD i 0).toNat ≤ ((bks10.getD d #[]).getD j 0).toNat) : i ≤ j := by
  have hadj : (List.range 11).all (fun k =>
      let bk := bks10.getD k #[]
      (List.range bk.size).all fun t =>
        if t + 1 < bk.size then bk.getD t 0 < bk.getD (t + 1) 0 else true) = true := by native_decide
  have hstep : ∀ t, t + 1 < (bks10.getD d #[]).size →
      ((bks10.getD d #[]).getD t 0).toNat < ((bks10.getD d #[]).getD (t + 1) 0).toNat := by
    intro t ht
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp hadj d (List.mem_range.mpr (by omega))) t (List.mem_range.mpr (by omega))
    simp only [ht, ↓reduceIte, decide_eq_true_eq, UInt32.lt_iff_toNat_lt] at h1
    exact h1
  have hstrict : ∀ a b, a < b → b < (bks10.getD d #[]).size →
      ((bks10.getD d #[]).getD a 0).toNat < ((bks10.getD d #[]).getD b 0).toNat := by
    intro a b hab hb
    induction b with
    | zero => omega
    | succ b ih =>
      by_cases e : a = b
      · subst e; exact hstep a hb
      · exact Nat.lt_trans (ih (by omega) (by omega)) (hstep b hb)
  by_cases h : i ≤ j
  · exact h
  · have := hstrict j i (by omega) hi; omega

private theorem thin32_of_bits_le3 (m : Nat) (hm : m < 1024) (hb : bits 10 m ≤ 3) :
    Fast10.thin32 m.toUInt32 = true := by
  have htab : (List.range 1024).all (fun n => !(bits 10 n ≤ 3) || Fast10.thin32 n.toUInt32) = true := by
    native_decide
  have h := List.all_eq_true.mp htab m (List.mem_range.mpr hm)
  simp [hb] at h; exact h

private theorem bits10_le10 (m : Nat) (hm : m < 1024) : bits 10 m ≤ 10 := by
  have htab : (List.range 1024).all (fun n => bits 10 n ≤ 10) = true := by native_decide
  exact of_decide_eq_true (List.all_eq_true.mp htab m (List.mem_range.mpr hm))

private theorem allDownRange_true {hi lo : Nat} {f : Nat → Bool} (h : allDownRange hi lo f = true) :
    ∀ d, lo ≤ d → d ≤ hi → f d = true := by
  induction hi with
  | zero =>
    intro d hlo hhi
    have hd0 : d = 0 := by omega
    subst hd0
    unfold allDownRange at h
    have hnl : ¬(0 < lo) := by omega
    simp only [hnl, ↓reduceIte] at h
    cases hf : f 0 with
    | false => simp [hf] at h
    | true => rfl
  | succ hi ih =>
    intro d hlo hhi
    unfold allDownRange at h
    have hnl : ¬(hi + 1 < lo) := by omega
    simp only [hnl, ↓reduceIte] at h
    cases hf : f (hi + 1) with
    | false => simp [hf] at h
    | true =>
      simp only [hf, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      by_cases e : d = hi + 1
      · subst e; exact hf
      · exact ih h d hlo (by omega)

private theorem allWords_true {startW : Nat} {f : Nat → Bool} (h : allWords startW f = true) :
    ∀ w, startW ≤ w → w < 4 → f w = true := by
  have aux : ∀ k w0, k = 4 - w0 → allWords.go f w0 = true → ∀ w, w0 ≤ w → w < 4 → f w = true := by
    intro k
    induction k with
    | zero => intro w0 hk _ w hw0 hw4; omega
    | succ k ih =>
      intro w0 hk hgo w hw0 hw4
      unfold allWords.go at hgo
      have hlt : ¬(w0 ≥ 4) := by omega
      simp only [hlt, ↓reduceIte] at hgo
      cases hf : f w0 with
      | false => simp [hf] at hgo
      | true =>
        simp only [hf, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hgo
        by_cases e : w = w0
        · subst e; exact hf
        · exact ih (w0 + 1) (by omega) hgo w (by omega) hw4
  exact aux (4 - startW) startW rfl h

private def nib (cr : UInt64) (j : Nat) : Nat :=
  ((cr >>> (4 * j).toUInt64) &&& (0xf : UInt64)).toNat

private theorem nib_eq_div_mod (cr : UInt64) (j : Nat) (hj : j < 10) :
    nib cr j = (cr.toNat / 2 ^ (4 * j)) % 16 := by
  unfold nib
  have h4j : (4 * j).toUInt64.toNat = 4 * j := by
    simp [Nat.toUInt64, Nat.mod_eq_of_lt (show 4 * j < 2 ^ 64 by omega)]
  rw [UInt64.toNat_and, UInt64.toNat_shiftRight, h4j, Nat.mod_eq_of_lt (show 4 * j < 64 by omega),
    Nat.shiftRight_eq_div_pow]
  have h15 : (0xf : UInt64).toNat = 2 ^ 4 - 1 := by decide
  rw [h15, Nat.and_two_pow_sub_one_eq_mod]

private theorem list_sum_append (a b : List Nat) : (a ++ b).sum = a.sum + b.sum := by
  induction a with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_assoc]

private theorem list_sum_singleton (a : Nat) : [a].sum = a := by simp

private theorem nib_testBit (cr : UInt64) (j b : Nat) (hj : j < 10) (hb : b < 4) :
    (nib cr j).testBit b = cr.toNat.testBit (4 * j + b) := by
  rw [nib_eq_div_mod cr j hj, show (16 : Nat) = 2 ^ 4 from rfl, Nat.testBit_mod_two_pow]
  simp only [show b < 4 by omega, decide_true, Bool.true_and]
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
    Nat.div_div_eq_div_mul, ← Nat.pow_add]

private def crValid (cr : UInt64) (defSum : UInt32) (tail : List Nat) : Prop :=
  cr.toNat < 2 ^ 40 ∧
  (∀ j < 10, nib cr j ≤ 10 ∧ nib cr j ≤ (tail.filter fun m => m.testBit j).length) ∧
  defSum.toNat = ((List.range 10).map (nib cr)).sum

private theorem nib_sum_le_bits_sum (cr : UInt64) (defSum : UInt32) (tail : List Nat)
    (hcr : crValid cr defSum tail) :
    defSum.toNat ≤ (tail.map (bits 10)).sum := by
  rw [hcr.2.2]
  have hle : ((List.range 10).map (nib cr)).sum ≤
      ((List.range 10).map fun j => (tail.filter fun m => m.testBit j).length).sum := by
    have aux : ∀ l : List Nat, (∀ j ∈ l, nib cr j ≤ (tail.filter fun m => m.testBit j).length) →
        (l.map (nib cr)).sum ≤ (l.map fun j => (tail.filter fun m => m.testBit j).length).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons x xs ih =>
        have hx := hl x (by simp)
        have hxs := ih (fun y hy => hl y (by simp [hy]))
        simp only [List.map_cons, List.sum_cons]; omega
    exact aux (List.range 10) (fun j hj => (hcr.2.1 j (List.mem_range.mp hj)).2)
  have heq : ((List.range 10).map fun j => (tail.filter fun m => m.testBit j).length).sum =
      (tail.map (bits 10)).sum := by
    have hbitSum (m : Nat) : bits 10 m = ((List.range 10).filter fun j => m.testBit j).length := by
      have aux : ∀ k n, bits k n = ((List.range k).filter fun j => n.testBit j).length := by
        intro k
        induction k with
        | zero => intro n; simp [bits]
        | succ k ih =>
          intro n
          simp only [bits, ih (n / 2)]
          have hshift : List.range (k + 1) = 0 :: (List.range k).map (· + 1) := by
            clear ih
            induction k with
            | zero => rfl
            | succ k ihk =>
              calc List.range (k + 2) = List.range (k + 1) ++ [k + 1] := List.range_succ
                _ = (0 :: (List.range k).map (· + 1)) ++ [k + 1] := by rw [ihk]
                _ = 0 :: ((List.range k).map (· + 1) ++ [k + 1]) := List.cons_append ..
                _ = 0 :: (List.range k ++ [k]).map (· + 1) := by rw [List.map_append, List.map_singleton]
                _ = 0 :: (List.range (k + 1)).map (· + 1) := by rw [← List.range_succ]
          rw [hshift, List.filter_cons, List.filter_map]
          have hfc : (List.range k).filter ((fun j => n.testBit j) ∘ (· + 1)) =
              (List.range k).filter (fun j => (n / 2).testBit j) := by
            apply List.filter_congr; intro j _; simp [Nat.testBit_succ]
          rw [hfc, Nat.testBit_zero]
          have hmod : n % 2 < 2 := Nat.mod_lt _ (by omega)
          by_cases h1 : n % 2 = 1 <;> simp [h1] <;> omega
      exact aux 10 m
    clear hcr hle
    induction tail with
    | nil => simp; decide
    | cons m ms ih =>
      rw [List.map_cons, List.sum_cons, ← ih, hbitSum m]
      have hsplit : ∀ l : List Nat,
          (l.map fun j => ((m :: ms).filter fun x => x.testBit j).length).sum =
          (l.filter fun j => m.testBit j).length + (l.map fun j => (ms.filter fun x => x.testBit j).length).sum := by
        intro l
        induction l with
        | nil => simp
        | cons j js ihj =>
          rw [List.map_cons, List.sum_cons, List.filter_cons, List.map_cons, List.sum_cons, ihj, List.filter_cons]
          cases hmb : m.testBit j <;> simp [hmb] <;> omega
      exact hsplit (List.range 10)
  omega

private theorem checkCols10Fast_sound (rem : Nat) (cr : UInt64) (defSum : UInt32) (m : Nat) (rest : List Nat)
    (hrem : rem < 17) (hcr : crValid cr defSum (m :: rest)) (hlen : (m :: rest).length = rem + 1) :
    let forced := checkCols10Fast (rem + 1).toUInt32 cr
    forced ≠ (0xffffffff : UInt32) ∧ forced.toNat < 1024 ∧ (m.toUInt32 &&& forced) = forced := by
  have hloop : ∀ k, k ≤ 10 → ∀ forced : UInt32,
      forced.toNat < 1024 → (m.toUInt32 &&& forced) = forced →
      let res := checkCols10Loop (rem + 1).toUInt32 cr k forced
      res ≠ (0xffffffff : UInt32) ∧ res.toNat < 1024 ∧ (m.toUInt32 &&& res) = res := by
    intro k
    induction k with
    | zero =>
      intro _ forced hlt hand
      unfold checkCols10Loop
      refine ⟨fun h => by have := congrArg UInt32.toNat h; simp at this; omega, hlt, hand⟩
    | succ j ih =>
      intro hj forced hlt hand
      unfold checkCols10Loop
      have hj10 : j < 10 := by omega
      have hcntLe : ((m :: rest).filter fun x => x.testBit j).length ≤ rem + 1 := by
        have := List.length_filter_le (fun x : Nat => x.testBit j) (m :: rest); omega
      have hnibLe : nib cr j ≤ rem + 1 := Nat.le_trans (hcr.2.1 j hj10).2 hcntLe
      have hrEq : (((cr >>> (4 * j).toUInt64) &&& (0xf : UInt64)).toUInt32).toNat = nib cr j := by
        have h10 := (hcr.2.1 j hj10).1
        unfold nib at h10 ⊢
        rw [UInt64.toNat_toUInt32, Nat.mod_eq_of_lt (by omega)]
      have hremU : (rem + 1).toUInt32.toNat = rem + 1 := by
        simp [Nat.toUInt32, Nat.mod_eq_of_lt (show rem + 1 < 2 ^ 32 by omega)]
      have hnotGt : ¬(((cr >>> (4 * j).toUInt64) &&& (0xf : UInt64)).toUInt32 > (rem + 1).toUInt32) := by
        rw [gt_iff_lt, UInt32.lt_iff_toNat_lt, hrEq, hremU]; omega
      simp only [hnotGt, ↓reduceIte]
      apply ih (by omega)
      · split
        · rename_i heq
          have hjU : j.toUInt32.toNat = j := by simp [Nat.toUInt32, Nat.mod_eq_of_lt (show j < 2 ^ 32 by omega)]
          have hbit : ((1 : UInt32) <<< j.toUInt32).toNat = 2 ^ j := by
            rw [UInt32.toNat_shiftLeft, UInt32.toNat_one, hjU, Nat.mod_eq_of_lt (show j < 32 by omega),
              Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) (show j < 32 by omega))]
          rw [UInt32.toNat_or, hbit]
          exact Nat.or_lt_two_pow hlt (Nat.pow_lt_pow_right (by omega) hj10)
        · exact hlt
      · split
        · rename_i heq
          have hreq : nib cr j = rem + 1 := by
            have := congrArg UInt32.toNat (beq_iff_eq.mp heq); omega
          have hmBit : m.testBit j = true := by
            by_cases hmb : m.testBit j = true
            · exact hmb
            · have hmf : m.testBit j = false := by cases h : m.testBit j <;> simp_all
              have hrestLe : (rest.filter fun x => x.testBit j).length ≤ rest.length := List.length_filter_le _ _
              have h1 := (hcr.2.1 j hj10).2
              simp only [List.filter_cons, hmf, Bool.false_eq_true, ↓reduceIte] at h1
              simp only [List.length_cons] at hlen; omega
          have hjU : j.toUInt32.toNat = j := by simp [Nat.toUInt32, Nat.mod_eq_of_lt (show j < 2 ^ 32 by omega)]
          have hbit : ((1 : UInt32) <<< j.toUInt32).toNat = 2 ^ j := by
            rw [UInt32.toNat_shiftLeft, UInt32.toNat_one, hjU, Nat.mod_eq_of_lt (show j < 32 by omega),
              Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) (show j < 32 by omega))]
          apply UInt32.toNat_inj.mp
          apply Nat.eq_of_testBit_eq
          intro t
          rw [UInt32.toNat_and, UInt32.toNat_or, Nat.testBit_and, Nat.testBit_or,
            hbit, Nat.testBit_two_pow]
          have handT : (m.toUInt32.toNat.testBit t && forced.toNat.testBit t) = forced.toNat.testBit t := by
            have := congrArg (fun x => x.toNat.testBit t) hand
            simpa [UInt32.toNat_and, Nat.testBit_and] using this
          by_cases e : j = t
          · subst e
            have hmt : m.toUInt32.toNat.testBit j = true := by
              simp only [Nat.toUInt32, UInt32.toNat_ofNat', Nat.testBit_mod_two_pow,
                show j < 32 by omega, decide_true, Bool.true_and, hmBit]
            rw [hmt]; simp
          · simp only [e, decide_false, Bool.or_false]; exact handT
        · exact hand
  unfold checkCols10Fast
  split
  · refine ⟨by decide, by decide, by simp⟩
  · exact hloop 10 (Nat.le_refl _) 0 (by decide) (by simp)

private theorem nib10_spec (m : Nat) (hm : m < 1024) :
    (nib10.getD m 0).toNat < 2 ^ 40 ∧
    (∀ j < 10, nib (nib10.getD m 0) j = if m.testBit j then 1 else 0) ∧
    (Fast10.pop64 (nib10.getD m 0)).toNat = bits 10 m := by
  have htab : (List.range 1024).all (fun n =>
      let v := nib10.getD n 0
      (v >>> 40 == 0) &&
      ((Fast10.pop64 v).toNat == bits 10 n) &&
      (List.range 10).all fun j =>
        nib v j == if n.testBit j then 1 else 0) = true := by native_decide
  have h := List.all_eq_true.mp htab m (List.mem_range.mpr hm)
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨hhi, hpop⟩, hfn⟩
  refine ⟨?_, ?_, hpop⟩
  · have hdiv0 : (nib10.getD m 0).toNat / 2 ^ 40 = 0 := by
      have := congrArg UInt64.toNat hhi
      rw [UInt64.toNat_shiftRight, UInt64.toNat_zero, Nat.shiftRight_eq_div_pow] at this
      simpa using this
    exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos 40)).mp hdiv0
  · intro j hj
    exact beq_iff_eq.mp (List.all_eq_true.mp hfn j (List.mem_range.mpr hj))

private theorem colRem_step (cr : UInt64) (defSum : UInt32) (m : Nat) (rest : List Nat)
    (hm : m < 1024) (hcr : crValid cr defSum (m :: rest)) :
    let nz := (cr ||| (cr >>> 1) ||| (cr >>> 2) ||| (cr >>> 3)) &&& (0x1111111111111111 : UInt64)
    let dec := nz &&& nib10.getD m 0
    crValid (cr - dec) (defSum - Fast10.pop64 dec) rest := by
  intro nz dec
  let k : Nat := (List.range 10).foldr (fun j acc =>
    acc * 2 + if nib cr j > 0 ∧ m.testBit j then 1 else 0) 0
  have hkLt : k < 1024 := by
    have aux : ∀ n : Nat, ∀ f : Nat → Bool,
        ((List.range n).foldr (fun j acc => acc * 2 + if f j then 1 else 0) 0) < 2 ^ n := by
      intro n f
      induction n with
      | zero => simp
      | succ n ih =>
        have hsplit : List.range (n + 1) = List.range n ++ [n] := List.range_succ
        have aux2 : ∀ l : List Nat, (l.foldr (fun j acc => acc * 2 + if f j then 1 else 0) 0) < 2 ^ l.length := by
          intro l
          induction l with
          | nil => simp
          | cons a as iha =>
            simp only [List.foldr_cons, List.length_cons, Nat.pow_succ]
            split <;> omega
        simpa [List.length_range] using aux2 (List.range (n + 1))
    simpa [k] using aux 10 (fun j => decide (nib cr j > 0 ∧ m.testBit j))
  have hkBit : ∀ j < 10, k.testBit j = decide (nib cr j > 0 ∧ m.testBit j) := by
    intro j hj
    have aux : ∀ (l : List Nat) (f : Nat → Bool) (t : Nat) (ht : t < l.length),
        (l.foldr (fun a acc => acc * 2 + if f a then 1 else 0) 0).testBit t = f (l[t]'ht) := by
      intro l f
      induction l with
      | nil => intro t ht; simp at ht
      | cons a as ih =>
        intro t ht
        cases t with
        | zero =>
          simp only [List.foldr_cons, Nat.testBit_zero, List.getElem_cons_zero]
          cases f a <;> simp
        | succ t =>
          simp only [List.foldr_cons, Nat.testBit_succ, List.getElem_cons_succ]
          have hdiv : (as.foldr (fun a acc => acc * 2 + if f a then 1 else 0) 0 * 2 + if f a then 1 else 0) / 2 =
              as.foldr (fun a acc => acc * 2 + if f a then 1 else 0) 0 := by split <;> omega
          rw [hdiv]
          exact ih t (by simp at ht; omega)
    have h1 := aux (List.range 10) (fun j => decide (nib cr j > 0 ∧ m.testBit j)) j (by simp; omega)
    simpa [k] using h1
  have hdecEq : dec = nib10.getD k 0 := by
    apply UInt64.toNat_inj.mp
    apply Nat.eq_of_testBit_eq
    intro t
    by_cases ht40 : t < 40
    · let j := t / 4
      let b := t % 4
      have hj : j < 10 := by omega
      have hb : b < 4 := by omega
      have htEq : t = 4 * j + b := by omega
      rw [htEq]
      have hnbK := (nib10_spec k hkLt).2.1 j hj
      have hnbM := (nib10_spec m hm).2.1 j hj
      have htbK : (nib10.getD k 0).toNat.testBit (4 * j + b) = (nib (nib10.getD k 0) j).testBit b :=
        (nib_testBit (nib10.getD k 0) j b hj hb).symm
      rw [htbK, hnbK, hkBit j hj]
      have htbM : (nib10.getD m 0).toNat.testBit (4 * j + b) = (nib (nib10.getD m 0) j).testBit b :=
        (nib_testBit (nib10.getD m 0) j b hj hb).symm
      simp only [dec, UInt64.toNat_and, Nat.testBit_and, htbM, hnbM]
      cases b with
      | zero =>
        have hmask1 : (0x1111111111111111 : UInt64).toNat.testBit (4 * j) = true := by
          have htab : (List.range 10).all (fun i => (0x1111111111111111 : UInt64).toNat.testBit (4 * i)) = true := by decide
          exact List.all_eq_true.mp htab j (List.mem_range.mpr hj)
        have hnzBit : nz.toNat.testBit (4 * j) = decide (nib cr j > 0) := by
          simp only [nz, UInt64.toNat_and, UInt64.toNat_or,
            Nat.testBit_and, Nat.testBit_or, hmask1, Bool.and_true]
          have hsh (s : Nat) (hs : s < 4) : (cr >>> s.toUInt64).toNat.testBit (4 * j) = (nib cr j).testBit s := by
            have hsU : s.toUInt64.toNat = s := by simp [Nat.toUInt64, Nat.mod_eq_of_lt (show s < 2 ^ 64 by omega)]
            rw [UInt64.toNat_shiftRight, hsU, Nat.mod_eq_of_lt (show s < 64 by omega),
              Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq, Nat.div_div_eq_div_mul,
              ← Nat.pow_add, Nat.add_comm s (4 * j), ← Nat.testBit_eq_decide_div_mod_eq, nib_testBit cr j s hj hs]
          rw [show (1 : UInt64) = (1 : Nat).toUInt64 from rfl,
              show (2 : UInt64) = (2 : Nat).toUInt64 from rfl,
              show (3 : UInt64) = (3 : Nat).toUInt64 from rfl]
          rw [show cr.toNat.testBit (4 * j) = (nib cr j).testBit 0 from (nib_testBit cr j 0 hj (by omega)).symm,
              hsh 1 (by omega), hsh 2 (by omega), hsh 3 (by omega)]
          have hnibLt : nib cr j < 16 := by have := (hcr.2.1 j hj).1; omega
          have htab : (List.range 16).all (fun v =>
              (v.testBit 0 || v.testBit 1 || v.testBit 2 || v.testBit 3) == decide (v > 0)) = true := by decide
          exact beq_iff_eq.mp (List.all_eq_true.mp htab (nib cr j) (List.mem_range.mpr hnibLt))
        rw [Nat.add_zero, hnzBit]
        cases m.testBit j <;> cases hpos : decide (nib cr j > 0)
        · simp
        · simp
        · have hnot : ¬(nib cr j > 0) := of_decide_eq_false hpos; simp [hnot]
        · have hgt : nib cr j > 0 := of_decide_eq_true hpos; simp [hgt]
      | succ b' =>
        have h1 : (if m.testBit j = true then 1 else 0).testBit (b' + 1) = false := by
          cases m.testBit j <;> simp <;>
            exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega) (Nat.pow_le_pow_right (by omega) (show 1 ≤ b' + 1 by omega)))
        have h2 : (if (decide (nib cr j > 0 ∧ m.testBit j = true)) = true then 1 else 0).testBit (b' + 1) = false := by
          split <;>
            exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega) (Nat.pow_le_pow_right (by omega) (show 1 ≤ b' + 1 by omega)))
        rw [h1, h2, Bool.and_false]
    · have h1 : dec.toNat.testBit t = false := by
        simp only [dec, UInt64.toNat_and, Nat.testBit_and]
        have h2 : (nib10.getD m 0).toNat.testBit t = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (nib10_spec m hm).1 (Nat.pow_le_pow_right (by omega) (by omega)))
        rw [h2, Bool.and_false]
      have h2 : (nib10.getD k 0).toNat.testBit t = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (nib10_spec k hkLt).1 (Nat.pow_le_pow_right (by omega) (by omega)))
      rw [h1, h2]
  -- Prove nibble-wise subtraction without borrow
  have hbase16 (x : UInt64) (hx : x.toNat < 2 ^ 40) :
      x.toNat = ((List.range 10).map fun j => nib x j * 16 ^ j).sum := by
    have aux : ∀ n : Nat, n ≤ 10 → ∀ v : Nat, v < 16 ^ n →
        v = ((List.range n).map fun j => ((v / 16 ^ j) % 16) * 16 ^ j).sum := by
      intro n
      induction n with
      | zero => intro _ v hv; simp at hv ⊢; omega
      | succ n ih =>
        intro hn v hv
        rw [List.range_succ, List.map_append, List.map_singleton, list_sum_append, list_sum_singleton]
        have hmodLt : v % 16 ^ n < 16 ^ n := Nat.mod_lt v (Nat.pow_pos (by omega))
        have hrec := ih (by omega) (v % 16 ^ n) hmodLt
        have hcongr : (List.range n).map (fun j => ((v % 16 ^ n / 16 ^ j) % 16) * 16 ^ j) =
            (List.range n).map (fun j => ((v / 16 ^ j) % 16) * 16 ^ j) := by
          apply List.map_congr_left
          intro j hj
          have hjn : j < n := List.mem_range.mp hj
          congr 1
          have hpow : 16 ^ n = 16 ^ j * (16 * 16 ^ (n - j - 1)) := by
            rw [← Nat.pow_succ', ← Nat.pow_add, show j + (n - j - 1 + 1) = n by omega]
          have h1 : v % 16 ^ n / 16 ^ j = (v / 16 ^ j) % (16 * 16 ^ (n - j - 1)) := by
            rw [hpow, Nat.mul_comm (16 ^ j) _, Nat.mod_mul_left_div_self]
          rw [h1, Nat.mod_mul_right_mod]
        rw [← hcongr, ← hrec]
        have hdiv : v / 16 ^ n < 16 := by
          rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega))]
          rw [Nat.pow_succ] at hv; omega
        rw [Nat.mod_eq_of_lt hdiv, Nat.mul_comm (v / 16 ^ n) (16 ^ n), Nat.add_comm, Nat.div_add_mod]
    have h16 : (16 : Nat) ^ 10 = 2 ^ 40 := by decide
    have hmain := aux 10 (Nat.le_refl _) x.toNat (by omega)
    rw [hmain]
    congr 1
    apply List.map_congr_left
    intro j hj
    have hj10 : j < 10 := List.mem_range.mp hj
    rw [nib_eq_div_mod x j hj10, show (16 : Nat) ^ j = 2 ^ (4 * j) by rw [show (16 : Nat) = 2 ^ 4 from rfl, ← Nat.pow_mul]]
  have hdecLe : ∀ j < 10, nib dec j ≤ nib cr j := by
    intro j hj
    rw [hdecEq, (nib10_spec k hkLt).2.1 j hj, hkBit j hj]
    by_cases h : nib cr j > 0 ∧ m.testBit j = true
    · simp [h]; omega
    · simp [h]
  have hsubNat : (cr - dec).toNat = ((List.range 10).map fun j => (nib cr j - nib dec j) * 16 ^ j).sum := by
    have hleSum : dec.toNat ≤ cr.toNat := by
      rw [hbase16 cr hcr.1, hbase16 dec (by rw [hdecEq]; exact (nib10_spec k hkLt).1)]
      have aux : ∀ l : List Nat, (∀ j ∈ l, nib dec j ≤ nib cr j) →
          (l.map fun j => nib dec j * 16 ^ j).sum ≤ (l.map fun j => nib cr j * 16 ^ j).sum := by
        intro l hl
        induction l with
        | nil => simp
        | cons a as ih =>
          have ha := Nat.mul_le_mul_right (16 ^ a) (hl a (by simp))
          have has := ih (fun y hy => hl y (by simp [hy]))
          simp only [List.map_cons, List.sum_cons]; omega
      exact aux (List.range 10) (fun j hj => hdecLe j (List.mem_range.mp hj))
    rw [UInt64.toNat_sub_of_le cr dec (UInt64.le_iff_toNat_le.mpr hleSum),
      hbase16 cr hcr.1, hbase16 dec (by rw [hdecEq]; exact (nib10_spec k hkLt).1)]
    have aux : ∀ l : List Nat, (∀ j ∈ l, nib dec j ≤ nib cr j) →
        (l.map fun j => nib cr j * 16 ^ j).sum - (l.map fun j => nib dec j * 16 ^ j).sum =
        (l.map fun j => (nib cr j - nib dec j) * 16 ^ j).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons a as ih =>
        have ha := hl a (by simp)
        have hma : nib dec a * 16 ^ a ≤ nib cr a * 16 ^ a := Nat.mul_le_mul_right _ ha
        have hmas : (as.map fun j => nib dec j * 16 ^ j).sum ≤ (as.map fun j => nib cr j * 16 ^ j).sum := by
          clear ih ha hma
          induction as with
          | nil => simp
          | cons b bs ihb =>
            have hb := Nat.mul_le_mul_right (16 ^ b) (hl b (by simp))
            have hbs := ihb (fun y hy => hl y (by simp at hy ⊢; rcases hy with rfl | hy; exact Or.inl rfl; exact Or.inr (Or.inr hy)))
            simp only [List.map_cons, List.sum_cons]; omega
        simp only [List.map_cons, List.sum_cons]
        have hih := ih (fun y hy => hl y (by simp [hy]))
        rw [← hih, Nat.sub_mul]
        omega
    exact aux (List.range 10) (fun j hj => hdecLe j (List.mem_range.mp hj))
  have hncrLt : (cr - dec).toNat < 2 ^ 40 := by
    have hle : (cr - dec).toNat ≤ cr.toNat := by
      have hleSum : dec.toNat ≤ cr.toNat := by
        rw [hbase16 cr hcr.1, hbase16 dec (by rw [hdecEq]; exact (nib10_spec k hkLt).1)]
        have aux : ∀ l : List Nat, (∀ j ∈ l, nib dec j ≤ nib cr j) →
            (l.map fun j => nib dec j * 16 ^ j).sum ≤ (l.map fun j => nib cr j * 16 ^ j).sum := by
          intro l hl
          induction l with
          | nil => simp
          | cons a as ih =>
            have ha := Nat.mul_le_mul_right (16 ^ a) (hl a (by simp))
            have has := ih (fun y hy => hl y (by simp [hy]))
            simp only [List.map_cons, List.sum_cons]; omega
        exact aux (List.range 10) (fun j hj => hdecLe j (List.mem_range.mp hj))
      rw [UInt64.toNat_sub_of_le cr dec (UInt64.le_iff_toNat_le.mpr hleSum)]; omega
    have hcr1 := hcr.1; omega
  have hnibSub : ∀ j < 10, nib (cr - dec) j = nib cr j - nib dec j := by
    have huniq : ∀ (n : Nat) (f g : Nat → Nat),
        (∀ j < n, f j < 16) → (∀ j < n, g j < 16) →
        ((List.range n).map fun j => f j * 16 ^ j).sum = ((List.range n).map fun j => g j * 16 ^ j).sum →
        ∀ j < n, f j = g j := by
      intro n
      induction n with
      | zero => intro _ _ _ _ _ j hj; omega
      | succ n ih =>
        intro f g hf hg hsum j hj
        rw [List.range_succ, List.map_append, List.map_singleton, list_sum_append, list_sum_singleton,
            List.map_append, List.map_singleton, list_sum_append, list_sum_singleton] at hsum
        have hlt (h : Nat → Nat) (hh : ∀ i < n, h i < 16) :
            ((List.range n).map fun i => h i * 16 ^ i).sum < 16 ^ n := by
          clear ih hsum hf hg f g j hj
          induction n with
          | zero => simp
          | succ n ihn =>
            rw [List.range_succ, List.map_append, List.map_singleton, list_sum_append, list_sum_singleton, Nat.pow_succ]
            have h1 := ihn (fun i hi => hh i (by omega))
            have h2 := hh n (by omega)
            have : h n * 16 ^ n ≤ 15 * 16 ^ n := Nat.mul_le_mul_right _ (by omega)
            omega
        have hltF := hlt f (fun i hi => hf i (by omega))
        have hltG := hlt g (fun i hi => hg i (by omega))
        have hfn : f n = g n := by
          by_cases hlt' : f n < g n
          · have : (f n + 1) * 16 ^ n ≤ g n * 16 ^ n := Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, Nat.one_mul] at this; omega
          · by_cases hgt' : g n < f n
            · have : (g n + 1) * 16 ^ n ≤ f n * 16 ^ n := Nat.mul_le_mul_right _ (by omega)
              rw [Nat.add_mul, Nat.one_mul] at this; omega
            · omega
        by_cases e : j = n
        · subst e; exact hfn
        · exact ih f g (fun i hi => hf i (by omega)) (fun i hi => hg i (by omega))
            (by rw [hfn] at hsum; omega) j (by omega)
    have hsumEq := (hbase16 (cr - dec) hncrLt).symm.trans hsubNat
    exact huniq 10 (nib (cr - dec)) (fun j => nib cr j - nib dec j)
      (fun j hj => by rw [nib_eq_div_mod _ j hj]; exact Nat.mod_lt _ (by omega))
      (fun j hj => by dsimp only; have := (hcr.2.1 j hj).1; omega)
      hsumEq
  refine ⟨hncrLt, ?_, ?_⟩
  · intro j hj
    rw [hnibSub j hj]
    have ⟨h10, hlen⟩ := hcr.2.1 j hj
    refine ⟨by omega, ?_⟩
    rw [hdecEq, (nib10_spec k hkLt).2.1 j hj, hkBit j hj]
    simp only [List.filter_cons] at hlen
    cases hmBit : m.testBit j with
    | false => simp [hmBit] at hlen ⊢; omega
    | true =>
      simp only [hmBit, ↓reduceIte, List.length_cons] at hlen
      by_cases hpos : nib cr j > 0 <;> simp [hmBit, hpos] <;> omega
  · have hpopDec : (Fast10.pop64 dec).toNat = ((List.range 10).map (nib dec)).sum := by
      rw [hdecEq, (nib10_spec k hkLt).2.2]
      have hbitsSum : bits 10 k = ((List.range 10).map fun j => if k.testBit j then 1 else 0).sum := by
        have htab : (List.range 1024).all (fun n =>
            bits 10 n == ((List.range 10).map fun j => if n.testBit j then 1 else 0).sum) = true := by
          native_decide
        exact beq_iff_eq.mp (List.all_eq_true.mp htab k (List.mem_range.mpr hkLt))
      rw [hbitsSum]
      congr 1
      apply List.map_congr_left
      intro j hj
      exact ((nib10_spec k hkLt).2.1 j (List.mem_range.mp hj)).symm
    have hleDef : (Fast10.pop64 dec).toNat ≤ defSum.toNat := by
      rw [hpopDec, hcr.2.2]
      have aux : ∀ l : List Nat, (∀ j ∈ l, nib dec j ≤ nib cr j) →
          (l.map (nib dec)).sum ≤ (l.map (nib cr)).sum := by
        intro l hl
        induction l with
        | nil => simp
        | cons a as ih =>
          have ha := hl a (by simp)
          have has := ih (fun y hy => hl y (by simp [hy]))
          simp only [List.map_cons, List.sum_cons]; omega
      exact aux (List.range 10) (fun j hj => hdecLe j (List.mem_range.mp hj))
    rw [UInt32.toNat_sub_of_le defSum (Fast10.pop64 dec) (UInt32.le_iff_toNat_le.mpr hleDef),
      hpopDec, hcr.2.2]
    have aux : ∀ l : List Nat, (∀ j ∈ l, nib dec j ≤ nib cr j) →
        (l.map (nib cr)).sum - (l.map (nib dec)).sum = (l.map fun j => nib cr j - nib dec j).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons a as ih =>
        have ha := hl a (by simp)
        have hasLe : (as.map (nib dec)).sum ≤ (as.map (nib cr)).sum := by
          clear ih ha
          induction as with
          | nil => simp
          | cons b bs ihb =>
            have hb := hl b (by simp)
            have hbs := ihb (fun y hy => hl y (by simp at hy ⊢; rcases hy with rfl | hy; exact Or.inl rfl; exact Or.inr (Or.inr hy)))
            simp only [List.map_cons, List.sum_cons]; omega
        have := ih (fun y hy => hl y (by simp [hy]))
        simp only [List.map_cons, List.sum_cons]; omega
    rw [aux (List.range 10) (fun j hj => hdecLe j (List.mem_range.mp hj))]
    congr 1
    apply List.map_congr_left
    intro j hj
    exact (hnibSub j (List.mem_range.mp hj)).symm

private def tiesInv (ties : UInt32) (prev : List UInt32) : Prop :=
  ties.toNat < 512 ∧
  ∀ j < 9, ties.toNat.testBit j = true ↔ ∀ r ∈ prev, r.toNat.testBit j = r.toNat.testBit (j + 1)

private theorem ties_aligned (ties : UInt32) (prev : List UInt32) (m : Nat) (rest : List Nat)
    (ht : tiesInv ties prev) (hm : m < 1024)
    (hal : ∀ j, j + 1 < 10 → cols j (prev.reverse.map UInt32.toNat ++ m :: rest) = true) :
    Fast10.aligned32 ties m.toUInt32 = true := by
  unfold Fast10.aligned32
  rw [beq_iff_eq]
  apply UInt32.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro j
  rw [UInt32.toNat_and, UInt32.toNat_and, UInt32.toNat_zero, Nat.testBit_and, Nat.testBit_and, Nat.zero_testBit]
  by_cases hj9 : j < 9
  · cases htj : ties.toNat.testBit j with
    | false => simp
    | true =>
      have hallPrev := (ht.2 j hj9).mp htj
      have hcols := hal j (by omega)
      have hdrop : ∀ l : List Nat, (∀ r ∈ l, r.testBit j = r.testBit (j + 1)) →
          cols j (l ++ m :: rest) = cols j (m :: rest) := by
        intro l hl
        induction l with
        | nil => rfl
        | cons x xs ih =>
          simp only [List.cons_append, cols, hl x (by simp), beq_self_eq_true, ↓reduceIte]
          exact ih (fun y hy => hl y (by simp [hy]))
      rw [hdrop (prev.reverse.map UInt32.toNat) (fun r hr => by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hr
        exact hallPrev u (List.mem_reverse.mp hu))] at hcols
      simp only [cols] at hcols
      have hnot01 : ¬(m.testBit j = false ∧ m.testBit (j + 1) = true) := by
        rintro ⟨h0, h1⟩
        simp [h0, h1] at hcols
      have hmU : m.toUInt32.toNat = m := by simp [Nat.toUInt32, Nat.mod_eq_of_lt (show m < 2 ^ 32 by omega)]
      have hsh : (m.toUInt32 >>> 1).toNat.testBit j = m.testBit (j + 1) := by
        rw [UInt32.toNat_shiftRight, hmU, show (1 : UInt32).toNat % 32 = 1 by decide,
          Nat.shiftRight_eq_div_pow, Nat.pow_one, ← Nat.testBit_succ]
      have hnot : (~~~m.toUInt32).toNat.testBit j = !m.testBit j := by
        have hbv : (~~~m.toUInt32).toBitVec = ~~~m.toUInt32.toBitVec := UInt32.toBitVec_not
        have h1 : (~~~m.toUInt32).toNat.testBit j = (~~~m.toUInt32).toBitVec.getLsbD j := by
          rw [← BitVec.testBit_toNat, UInt32.toNat_toBitVec]
        rw [h1, hbv, BitVec.getLsbD_not, ← BitVec.testBit_toNat, UInt32.toNat_toBitVec, hmU]
        simp [show j < 32 by omega]
      rw [hsh, hnot]
      cases hj0 : m.testBit j <;> cases hj1 : m.testBit (j + 1)
      · simp
      · exact False.elim (hnot01 ⟨hj0, hj1⟩)
      · simp
      · simp
  · have htf : ties.toNat.testBit j = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show ties.toNat < 2 ^ 9 by exact ht.1)
        (Nat.pow_le_pow_right (by omega) (by omega)))
    simp [htf]

private theorem nextTies_inv (ties : UInt32) (prev : List UInt32) (m : Nat) (hm : m < 1024)
    (ht : tiesInv ties prev) :
    tiesInv (Fast10.nextTies ties m.toUInt32) (m.toUInt32 :: prev) := by
  have hmU : m.toUInt32.toNat = m := by simp [Nat.toUInt32, Nat.mod_eq_of_lt (show m < 2 ^ 32 by omega)]
  refine ⟨?_, ?_⟩
  · unfold Fast10.nextTies
    rw [UInt32.toNat_and]
    exact Nat.lt_of_le_of_lt Nat.and_le_left ht.1
  · intro j hj9
    unfold Fast10.nextTies
    rw [UInt32.toNat_and, Nat.testBit_and]
    have hnot : (~~~(m.toUInt32 ^^^ (m.toUInt32 >>> 1))).toNat.testBit j =
        decide (m.testBit j = m.testBit (j + 1)) := by
      have hbv : (~~~(m.toUInt32 ^^^ (m.toUInt32 >>> 1))).toBitVec =
          ~~~(m.toUInt32 ^^^ (m.toUInt32 >>> 1)).toBitVec := UInt32.toBitVec_not
      have h1 : (~~~(m.toUInt32 ^^^ (m.toUInt32 >>> 1))).toNat.testBit j =
          (~~~(m.toUInt32 ^^^ (m.toUInt32 >>> 1))).toBitVec.getLsbD j := by
        rw [← BitVec.testBit_toNat, UInt32.toNat_toBitVec]
      rw [h1, hbv, BitVec.getLsbD_not, ← BitVec.testBit_toNat, UInt32.toNat_toBitVec,
        UInt32.toNat_xor, Nat.testBit_xor, UInt32.toNat_shiftRight, hmU,
        show (1 : UInt32).toNat % 32 = 1 by decide, Nat.shiftRight_eq_div_pow, Nat.pow_one, ← Nat.testBit_succ]
      simp only [show j < 32 by omega, decide_true, Bool.true_and]
      cases m.testBit j <;> cases m.testBit (j + 1) <;> rfl
    rw [hnot, Bool.and_eq_true, ht.2 j hj9, decide_eq_true_eq]
    constructor
    · rintro ⟨hprev, hmeq⟩ r hr
      simp only [List.mem_cons] at hr
      rcases hr with rfl | hr
      · rw [hmU]; exact hmeq
      · exact hprev r hr
    · intro hall
      exact ⟨fun r hr => hall r (by simp [hr]), by simpa [hmU] using hall m.toUInt32 (by simp)⟩

private def poolInv (pool : Array Word4) (floorRow upper : Nat) (tail : List Nat) : Prop :=
  ∀ m ∈ tail, ∀ d idx, d = bits 10 m → floorRow ≤ d → d ≤ upper →
    idx < (bks10.getD d #[]).size → (bks10.getD d #[]).getD idx 0 = m.toUInt32 →
    word4Bit (pool.getD d ⟨0,0,0,0⟩) idx = true

private theorem word4Bit_and (a b : Word4) (idx : Nat) :
    word4Bit ⟨a.w0 &&& b.w0, a.w1 &&& b.w1, a.w2 &&& b.w2, a.w3 &&& b.w3⟩ idx =
    (word4Bit a idx && word4Bit b idx) := by
  unfold word4Bit Word4.getWord
  have hbit (x y : UInt64) (s : UInt64) :
      ((((x &&& y) >>> s) &&& 1) == 1) = ((((x >>> s) &&& 1) == 1) && (((y >>> s) &&& 1) == 1)) := by
    have hshift : ((x &&& y) >>> s) &&& 1 = ((x >>> s) &&& 1) &&& ((y >>> s) &&& 1) := by
      apply UInt64.toNat_inj.mp
      apply Nat.eq_of_testBit_eq
      intro t
      simp only [UInt64.toNat_and, UInt64.toNat_shiftRight, UInt64.toNat_one, Nat.testBit_and,
        Nat.shiftRight_eq_div_pow, Nat.testBit_div_two_pow]
      cases (1 : Nat).testBit t <;> cases x.toNat.testBit (t + s.toNat % 64) <;> cases y.toNat.testBit (t + s.toNat % 64) <;> rfl
    rw [hshift]
    have hx : ((x >>> s) &&& 1).toNat < 2 := by rw [UInt64.toNat_and, UInt64.toNat_one, Nat.and_one_is_mod]; exact Nat.mod_lt _ (by omega)
    have hy : ((y >>> s) &&& 1).toNat < 2 := by rw [UInt64.toNat_and, UInt64.toNat_one, Nat.and_one_is_mod]; exact Nat.mod_lt _ (by omega)
    cases hx0 : ((x >>> s) &&& 1).toNat with
    | zero =>
      have : ((x >>> s) &&& 1) = 0 := UInt64.toNat_inj.mp hx0
      rw [this]; simp
    | succ a =>
      have : ((x >>> s) &&& 1) = 1 := UInt64.toNat_inj.mp (by rw [UInt64.toNat_one]; omega)
      rw [this]
      cases hy0 : ((y >>> s) &&& 1).toNat with
      | zero =>
        have : ((y >>> s) &&& 1) = 0 := UInt64.toNat_inj.mp hy0
        rw [this]; simp
      | succ b =>
        have : ((y >>> s) &&& 1) = 1 := UInt64.toNat_inj.mp (by rw [UInt64.toNat_one]; omega)
        rw [this]; simp
  cases idx >>> 6 with
  | zero => exact hbit a.w0 b.w0 _
  | succ k =>
    cases k with
    | zero => exact hbit a.w1 b.w1 _
    | succ k =>
      cases k with
      | zero => exact hbit a.w2 b.w2 _
      | succ _ => exact hbit a.w3 b.w3 _

private theorem updateBucket_inv (pool : Array Word4) (hsz : pool.size = 11)
    (common : Nat) (hcom : common < 1024) (v upper : Nat) (hup : upper ≤ 10) :
    (updateBucket pool (common * 11) v upper).size = 11 ∧
    ∀ d ≤ 10, ∀ idx < (bks10.getD d #[]).size,
      word4Bit (pool.getD d ⟨0,0,0,0⟩) idx = true →
      (v ≤ d → d ≤ upper → Fast10.thin32 ((bks10.getD d #[]).getD idx 0 &&& common.toUInt32) = true) →
      word4Bit ((updateBucket pool (common * 11) v upper).getD d ⟨0,0,0,0⟩) idx = true := by
  induction hk : upper + 1 - v generalizing pool v with
  | zero =>
    unfold updateBucket
    have hgt : v > upper := by omega
    simp only [hgt, ↓reduceIte]
    exact ⟨hsz, fun _ _ _ _ h _ => h⟩
  | succ k ih =>
    unfold updateBucket
    have hle : ¬(v > upper) := by omega
    simp only [hle, ↓reduceIte]
    let cur := pool.getD v ⟨0,0,0,0⟩
    let av := avoid4Table.getD (common * 11 + v) ⟨0,0,0,0⟩
    let merged : Word4 := ⟨cur.w0 &&& av.w0, cur.w1 &&& av.w1, cur.w2 &&& av.w2, cur.w3 &&& av.w3⟩
    let next := if merged.w0 != cur.w0 || merged.w1 != cur.w1 || merged.w2 != cur.w2 || merged.w3 != cur.w3 then
      pool.set! v merged else pool
    have hnextSz : next.size = 11 := by
      dsimp only [next]; split
      · simp [hsz]
      · exact hsz
    have hrec := ih next hnextSz (v + 1) (by omega)
    refine ⟨hrec.1, ?_⟩
    intro d hd idx hidx hbit hthin
    apply hrec.2 d hd idx hidx _ (fun h1 h2 => hthin (by omega) h2)
    by_cases e : d = v
    · subst e
      have hthinD := hthin (Nat.le_refl _) (by omega)
      have hav : word4Bit av idx = true := by
        have h1 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp avoid4Table_sound common
          (List.mem_range.mpr hcom)) d (List.mem_range.mpr (by omega))) idx (List.mem_range.mpr hidx)
        dsimp only [av]
        rw [hthinD] at h1
        simpa using h1
      dsimp only [next]
      split
      · have hget : (pool.set! d merged).getD d ⟨0,0,0,0⟩ = merged := by
          simp [Array.getD, Array.set!, show d < pool.size by omega]
        rw [hget]
        dsimp only [merged]
        rw [word4Bit_and, hbit, hav]; rfl
      · exact hbit
    · dsimp only [next]
      split
      · have hget : (pool.set! v merged).getD d ⟨0,0,0,0⟩ = pool.getD d ⟨0,0,0,0⟩ := by
          simp [Array.getD, Array.set!, show d < pool.size by omega, Array.getElem_setIfInBounds, show v ≠ d by omega]
        rw [hget]; exact hbit
      · exact hbit

private theorem updatePool_inv (pool : Array Word4) (hsz : pool.size = 11)
    (prev : List UInt32) (m : UInt32) (floorRow upper : Nat) (hup : upper ≤ 10)
    (hm : m.toNat < 1024) (hprevDom : ∀ r ∈ prev, r.toNat < 1024)
    (tail : List Nat) (hpool : poolInv pool floorRow upper tail)
    (hsafe : ∀ r ∈ prev, ∀ x ∈ tail, bits 10 (r.toNat &&& m.toNat &&& x) ≤ 3) :
    (updatePool pool prev m floorRow upper).size = 11 ∧
    poolInv (updatePool pool prev m floorRow upper) floorRow upper tail := by
  induction prev generalizing pool with
  | nil => exact ⟨hsz, hpool⟩
  | cons r rs ih =>
    unfold updatePool
    have hrDom : r.toNat < 1024 := hprevDom r (by simp)
    have hcomLt : (m &&& r).toNat < 1024 := by
      rw [UInt32.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_left hm
    let next := if Fast10.thin32 (m &&& r) then pool else updateBucket pool ((m &&& r).toNat * 11) floorRow upper
    have hnext : next.size = 11 ∧ poolInv next floorRow upper tail := by
      dsimp only [next]
      split
      · exact ⟨hsz, hpool⟩
      · have hub := updateBucket_inv pool hsz (m &&& r).toNat hcomLt floorRow upper hup
        refine ⟨hub.1, ?_⟩
        intro x hx d idx hd hlo hhi hidx hget
        apply hub.2 d (by omega) idx hidx (hpool x hx d idx hd hlo hhi hidx hget)
        intro _ _
        rw [hget]
        have hsafeR := hsafe r (by simp) x hx
        have heq : x.toUInt32 &&& (m &&& r).toNat.toUInt32 = (r.toNat &&& m.toNat &&& x).toUInt32 := by
          apply UInt32.toNat_inj.mp
          apply Nat.eq_of_testBit_eq
          intro t
          simp only [UInt32.toNat_and, Nat.toUInt32, UInt32.toNat_ofNat', Nat.testBit_and, Nat.testBit_mod_two_pow]
          by_cases ht : t < 32
          · simp only [ht, decide_true, Bool.true_and]
            cases r.toNat.testBit t <;> cases m.toNat.testBit t <;> cases x.testBit t <;> rfl
          · simp [ht]
        rw [heq]
        exact thin32_of_bits_le3 _ (Nat.lt_of_le_of_lt Nat.and_le_left (Nat.lt_of_le_of_lt Nat.and_le_left hrDom)) hsafeR
    exact ih next hnext.1 (fun y hy => hprevDom y (by simp [hy])) hnext.2 (fun y hy => hsafe y (by simp [hy]))

private theorem dfsPool10_sound (outNeed floorRow shardIdx numShards : Nat)
    (hout : 80 < outNeed)
    (M : Square) (r c : List I) (hrLen : r.length = 17) (hcLen : c.length = 10) (can : Canon M r c)
    (outs : List Nat) (hol : outs.length = 8)
    (hadm : Pack.Admissible (Pack.rules (encode M r c) 10) outs)
    (houtSum : outNeed ≤ (outs.map Pack.size).sum)
    (hform : Form 10 (encode M r c))
    (hfloor : ∀ m ∈ encode M r c, floorRow ≤ bits 10 m)
    (hshard : match encode M r c with
      | m0 :: m1 :: m2 :: m3 :: _ =>
        numShards ≤ 1 ∨ hash4 m0.toUInt32 m1.toUInt32 m2.toUInt32 m3.toUInt32 % numShards = shardIdx
      | _ => True) :
    ∀ (rem : Nat) (left : UInt32) (hiPop startIdx : Nat) (ties : UInt32)
      (colRem : UInt64) (defSum : UInt32) (pool : Array Word4) (prev : List UInt32) (tail : List Nat),
      rem ≤ 17 →
      prev.length + rem = 17 →
      tail.length = rem →
      prev.reverse.map UInt32.toNat ++ tail = encode M r c →
      left.toNat = (tail.map (bits 10)).sum →
      hiPop ≤ 10 →
      (match tail with
        | [] => True
        | m :: _ => bits 10 m ≤ hiPop ∧
          (bits 10 m = hiPop → ∀ idx < (bks10.getD hiPop #[]).size,
            (bks10.getD hiPop #[]).getD idx 0 = m.toUInt32 → startIdx ≤ idx)) →
      tiesInv ties prev →
      crValid colRem defSum tail →
      pool.size = 11 →
      poolInv pool floorRow hiPop tail →
      dfsPool10 outNeed floorRow shardIdx numShards rem left hiPop startIdx ties colRem defSum pool prev = true →
      False := by
  intro rem
  induction rem with
  | zero =>
    intro left hiPop startIdx ties colRem defSum pool prev tail _ hpl htl hcat hleft _ _ _ hcr _ _ hpass
    have htailNil : tail = [] := List.eq_nil_of_length_eq_zero htl
    subst htailNil
    have hleft0 : left = 0 := UInt32.toNat_inj.mp (by simpa using hleft)
    have hdef0 : defSum = 0 := by
      have := nib_sum_le_bits_sum colRem defSum [] hcr
      simp at this
      exact UInt32.toNat_inj.mp (by rw [UInt32.toNat_zero]; omega)
    unfold dfsPool10 at hpass
    simp only [hleft0, hdef0, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hpass
    have hmsEq : prev.reverse.map UInt32.toNat = encode M r c := by simpa using hcat
    have hdomPrev : ∀ u ∈ prev, u.toNat < 1024 := by
      intro u hu
      have hmem : u.toNat ∈ encode M r c := by
        rw [← hmsEq]; exact List.mem_map.mpr ⟨u, List.mem_reverse.mpr hu, rfl⟩
      exact hform.domain u.toNat hmem
    rw [← hmsEq] at hadm
    have hlt := leafReject10_sound outNeed prev (by omega) hdomPrev hout hpass hol hadm
    omega
  | succ rem ih =>
    intro left hiPop startIdx ties colRem defSum pool prev tail hremLe hpl htl hcat hleft hhiPop hord hties hcr hpsz hpinv hpass
    cases tail with
    | nil => simp at htl
    | cons m rest =>
      have hdefLe : defSum.toNat ≤ left.toNat := by
        rw [hleft]; exact nib_sum_le_bits_sum colRem defSum (m :: rest) hcr
      have hfloorSum : ∀ l : List Nat, (∀ x ∈ l, floorRow ≤ bits 10 x) → floorRow * l.length ≤ (l.map (bits 10)).sum := by
        intro l hl
        induction l with
        | nil => simp
        | cons a as iha =>
          have ha := hl a (by simp)
          have has := iha (fun y hy => hl y (by simp [hy]))
          simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.mul_succ]; omega
      have htailMem : ∀ x ∈ m :: rest, x ∈ encode M r c := fun x hx => by
        rw [← hcat]; exact List.mem_append_right _ hx
      have hleftGe : floorRow * (rem + 1) ≤ left.toNat := by
        rw [hleft, ← htl]; exact hfloorSum (m :: rest) (fun x hx => hfloor x (htailMem x hx))
      have hnotPrune : ¬(defSum > left ∨ left.toNat < floorRow * (rem + 1)) := by
        rw [gt_iff_lt, UInt32.lt_iff_toNat_lt]; omega
      unfold dfsPool10 at hpass
      have hcond1 : ((defSum > left || left.toNat < floorRow * (rem + 1))) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; exact not_or.mp hnotPrune
      have noPerm : improves 10 (prev.reverse.map UInt32.toNat) = false := by
        let n := prev.length
        have can2 : Canon M (r.take n ++ r.drop n) c := by rw [List.take_append_drop]; exact can
        have cp := canonicalPrefix M (r.take n) (r.drop n) c can2
        have eq : encode M (r.take n) c = prev.reverse.map UInt32.toNat := by
          unfold encode
          rw [List.map_take]
          change (encode M r c).take n = _
          rw [← hcat]
          have le : n = (prev.reverse.map UInt32.toNat).length := by simp [n]
          rw [le,List.take_left]
        rw [hcLen,eq] at cp
        exact cp
      simp only [noPerm, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hpass
      simp only [hcond1, Bool.false_eq_true, ↓reduceIte] at hpass
      have hpass2 : (if (checkCols10Fast (rem + 1).toUInt32 colRem == (0xffffffff : UInt32)) = true then true else
          allDownRange (min hiPop (left.toNat - floorRow * rem)) ((left.toNat + rem) / (rem + 1)) fun d =>
            let begin := if d == hiPop then startIdx else 0
            let startW := begin >>> 6
            let beginMod := (begin &&& 63).toUInt64
            let bk := bks10.getD d #[]
            let pW := pool.getD d ⟨0,0,0,0⟩
            let cW := canonTable.getD (ties.toNat * 11 + d) ⟨0,0,0,0⟩
            let hasForced := checkCols10Fast (rem + 1).toUInt32 colRem != 0
            let fW := if hasForced then containTable.getD ((checkCols10Fast (rem + 1).toUInt32 colRem).toNat * 11 + d) ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩
            allWords startW fun w =>
              let b0 := pW.getWord w &&& cW.getWord w
              let b1 := if hasForced then b0 &&& fW.getWord w else b0
              let bits := if w == startW then b1 &&& ((~~~(0 : UInt64)) <<< beginMod) else b1
              let wOff := w <<< 6
              allBits bits fun b =>
                let kIdx := wOff + b
                let m := bk.getD kIdx 0
                let nt := Fast10.nextTies ties m
                let nz := (colRem ||| (colRem >>> 1) ||| (colRem >>> 2) ||| (colRem >>> 3)) &&& (0x1111111111111111 : UInt64)
                let dec := nz &&& nib10.getD m.toNat 0
                let ncr := colRem - dec
                let ndef := defSum - Fast10.pop64 dec
                let nleft := left - d.toUInt32
                let nupper := if rem == 0 then 0 else min d (nleft.toNat - floorRow * (rem - 1))
                let npool := if rem == 0 then pool else updatePool pool prev m floorRow nupper
                dfsPool10 outNeed floorRow shardIdx numShards rem nleft d kIdx nt ncr ndef npool (m :: prev)) = true := by
        by_cases h12 : rem = 12
        · subst h12
          simp only [beq_self_eq_true, ↓reduceIte] at hpass
          match prev with
          | [r3, r2, r1, r0] =>
            match r with
            | x0 :: x1 :: x2 :: x3 :: rrest =>
              simp only [List.reverse_cons, List.reverse_nil, List.nil_append,
                List.map_cons, encode, List.cons_append, List.cons.injEq] at hcat hshard
              rcases hcat with ⟨hr0, hr1, hr2, hr3, _⟩
              have htoU (u : UInt32) (n : Nat) (h : u.toNat = n) : u = n.toUInt32 := by
                apply UInt32.toNat_inj.mp
                rw [h]; simp [Nat.toUInt32, Nat.mod_eq_of_lt (show n < 2 ^ 32 by rw [← h]; exact u.toNat_lt)]
              have eu0 : r0 = (mask (M x0) c).toUInt32 := htoU r0 _ hr0
              have eu1 : r1 = (mask (M x1) c).toUInt32 := htoU r1 _ hr1
              have eu2 : r2 = (mask (M x2) c).toUInt32 := htoU r2 _ hr2
              have eu3 : r3 = (mask (M x3) c).toUInt32 := htoU r3 _ hr3
              have hcanTrue : ((decide (numShards ≤ 1) || hash4 r0 r1 r2 r3 % numShards == shardIdx) &&
                  isCanon4 r0 r1 r2 r3) = true := by
                rw [eu0, eu1, eu2, eu3, isCanon4_sound M x0 x1 x2 x3 rrest c hcLen can, Bool.and_true]
                rcases hshard with h1 | h2
                · simp [h1]
                · simp only [h2, beq_self_eq_true, Bool.or_true]
              simpa only [hcanTrue, Bool.not_true, Bool.false_eq_true, ↓reduceIte] using hpass
            | [] | [_] | [_, _] | [_, _, _] => simp at hrLen
          | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
            simpa only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] using hpass
        · simpa only [beq_false_of_ne h12, Bool.false_eq_true, ↓reduceIte, Bool.not_true] using hpass
      clear hpass
      have hpass := hpass2
      have hfc := checkCols10Fast_sound rem colRem defSum m rest (by omega) hcr htl
      have hfcNe : (checkCols10Fast (rem + 1).toUInt32 colRem == (0xffffffff : UInt32)) = false :=
        beq_false_of_ne hfc.1
      simp only [hfcNe, Bool.false_eq_true, ↓reduceIte] at hpass
      -- Compute d = bits 10 m and verify low ≤ d ≤ high
      let d := bits 10 m
      have hmDom : m < 1024 := hform.domain m (htailMem m (by simp))
      have hdLe10 : d ≤ 10 := bits10_le10 m hmDom
      have hrestGe : floorRow * rem ≤ (rest.map (bits 10)).sum := by
        have h1 := hfloorSum rest (fun x hx => hfloor x (htailMem x (by simp [hx])))
        simp only [List.length_cons] at htl
        rw [show rest.length = rem by omega] at h1; exact h1
      have hleftSplit : left.toNat = d + (rest.map (bits 10)).sum := by simpa [d] using hleft
      have hdHi : d ≤ min hiPop (left.toNat - floorRow * rem) := by
        have := hord.1; omega
      have htailDesc : ∀ x ∈ rest, bits 10 x ≤ d := by
        have hpw : (m :: rest).Pairwise (fun a b => key 10 a ≤ key 10 b) := by
          have := hform.sorted
          rw [← hcat] at this
          exact (List.pairwise_append.mp this).2.1
        intro x hx
        have hkey := (List.pairwise_cons.mp hpw).1 x hx
        have hxDom : x < 1024 := hform.domain x (htailMem x (by simp [hx]))
        have hx10 : bits 10 x ≤ 10 := bits10_le10 x hxDom
        unfold key at hkey
        by_cases hgt : bits 10 x > d
        · have : (10 - bits 10 x) + 1 ≤ 10 - d := by omega
          have : ((10 - bits 10 x) + 1) * 2 ^ 10 ≤ (10 - d) * 2 ^ 10 := Nat.mul_le_mul_right _ this
          rw [Nat.add_mul, Nat.one_mul] at this
          omega
        · omega
      have hsumLeD : left.toNat ≤ (rem + 1) * d := by
        have aux : ∀ l : List Nat, (∀ x ∈ l, bits 10 x ≤ d) → (l.map (bits 10)).sum ≤ l.length * d := by
          intro l hl
          induction l with
          | nil => simp
          | cons a as iha =>
            have ha := hl a (by simp)
            have has := iha (fun y hy => hl y (by simp [hy]))
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]; omega
        have := aux (m :: rest) (fun x hx => by
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx; exact Nat.le_refl _; exact htailDesc x hx)
        rw [hleft, ← htl]; exact this
      have hdLo : (left.toNat + rem) / (rem + 1) ≤ d := by
        have : left.toNat + rem < (d + 1) * (rem + 1) := by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm d (rem + 1)]; omega
        have := (Nat.div_lt_iff_lt_mul (by omega : 0 < rem + 1)).mpr this
        omega
      have hstepD := allDownRange_true hpass d hdLo hdHi
      -- Find m in bks10[d]
      obtain ⟨kIdx, hkIdxLt, hkIdxGet⟩ := bks10_complete m hmDom
      have hkIdx256 : kIdx < 256 := Nat.lt_trans hkIdxLt (bks10_size_lt d hdLe10)
      let begin := if d == hiPop then startIdx else 0
      have hbeginLe : begin ≤ kIdx := by
        dsimp only [begin]
        by_cases e : d = hiPop
        · simp only [e, beq_self_eq_true, ↓reduceIte]
          exact hord.2 e kIdx (e ▸ hkIdxLt) (e ▸ hkIdxGet)
        · simp [e]
      let startW := begin >>> 6
      let w := kIdx >>> 6
      let b := kIdx &&& 63
      have hwGe : startW ≤ w := by
        dsimp only [startW, w]; simp only [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_div_right hbeginLe
      have hwLt4 : w < 4 := by
        dsimp only [w]; simp only [Nat.shiftRight_eq_div_pow]; omega
      have hbLt64 : b < 64 := by
        dsimp only [b]; rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by omega)
      have hkIdxEq : (w <<< 6) + b = kIdx := by
        dsimp only [w, b]
        rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, show (63 : Nat) = 2 ^ 6 - 1 from rfl,
          Nat.and_two_pow_sub_one_eq_mod, Nat.mul_comm, Nat.div_add_mod]
      have hstepW := allWords_true hstepD w hwGe hwLt4
      -- Show bit b is set in `bits`
      have hbitSet : (((let b0 := (pool.getD d ⟨0,0,0,0⟩).getWord w &&& (canonTable.getD (ties.toNat * 11 + d) ⟨0,0,0,0⟩).getWord w
          let hasForced := checkCols10Fast (rem + 1).toUInt32 colRem != 0
          let fW := if hasForced then containTable.getD ((checkCols10Fast (rem + 1).toUInt32 colRem).toNat * 11 + d) ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩
          let b1 := if hasForced then b0 &&& fW.getWord w else b0
          if w == startW then b1 &&& ((~~~(0 : UInt64)) <<< (begin &&& 63).toUInt64) else b1) >>> b.toUInt64) &&& 1) = 1 := by
        have hbitHelper (x : UInt64) (h : ((x >>> b.toUInt64) &&& 1) == 1) : ((x >>> b.toUInt64) &&& 1) = 1 :=
          beq_iff_eq.mp h
        have hpBit : word4Bit (pool.getD d ⟨0,0,0,0⟩) kIdx = true :=
          hpinv m (by simp) d kIdx rfl (hfloor m (htailMem m (by simp))) hord.1 hkIdxLt hkIdxGet
        have halM : Fast10.aligned32 ties m.toUInt32 = true :=
          ties_aligned ties prev m rest hties hmDom (fun j hj => by rw [hcat]; exact hform.aligned j hj)
        have hcBit : word4Bit (canonTable.getD (ties.toNat * 11 + d) ⟨0,0,0,0⟩) kIdx = true := by
          have h1 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp canonTable_sound
            ties.toNat (List.mem_range.mpr hties.1)) d (List.mem_range.mpr (by omega))) kIdx (List.mem_range.mpr hkIdxLt)
          have htiesEq : ties.toNat.toUInt32 = ties := by apply UInt32.toNat_inj.mp; simp [Nat.toUInt32]
          rw [hkIdxGet, htiesEq, halM] at h1
          simpa using h1
        have hfBit : word4Bit (containTable.getD ((checkCols10Fast (rem + 1).toUInt32 colRem).toNat * 11 + d) ⟨0,0,0,0⟩) kIdx = true := by
          have h1 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp containTable_sound
            (checkCols10Fast (rem + 1).toUInt32 colRem).toNat (List.mem_range.mpr hfc.2.1))
            d (List.mem_range.mpr (by omega))) kIdx (List.mem_range.mpr hkIdxLt)
          have hfcEq : (checkCols10Fast (rem + 1).toUInt32 colRem).toNat.toUInt32 = checkCols10Fast (rem + 1).toUInt32 colRem := by
            apply UInt32.toNat_inj.mp; simp [Nat.toUInt32]
          rw [hkIdxGet, hfcEq, hfc.2.2] at h1
          simpa using h1
        have hband (x y : UInt64) (hx : ((x >>> b.toUInt64) &&& 1) = 1) (hy : ((y >>> b.toUInt64) &&& 1) = 1) :
            (((x &&& y) >>> b.toUInt64) &&& 1) = 1 := by
          have hsh : ((x &&& y) >>> b.toUInt64) &&& 1 = ((x >>> b.toUInt64) &&& 1) &&& ((y >>> b.toUInt64) &&& 1) := by
            apply UInt64.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro t
            simp only [UInt64.toNat_and, UInt64.toNat_shiftRight, UInt64.toNat_one, Nat.testBit_and,
              Nat.shiftRight_eq_div_pow, Nat.testBit_div_two_pow]
            cases (1 : Nat).testBit t <;> cases x.toNat.testBit (t + b.toUInt64.toNat % 64) <;>
              cases y.toNat.testBit (t + b.toUInt64.toNat % 64) <;> rfl
          rw [hsh, hx, hy]; decide
        have hb0 : ((((pool.getD d ⟨0,0,0,0⟩).getWord w &&& (canonTable.getD (ties.toNat * 11 + d) ⟨0,0,0,0⟩).getWord w) >>> b.toUInt64) &&& 1) = 1 :=
          hband _ _ (hbitHelper _ hpBit) (hbitHelper _ hcBit)
        have hb1 : (((let b0 := (pool.getD d ⟨0,0,0,0⟩).getWord w &&& (canonTable.getD (ties.toNat * 11 + d) ⟨0,0,0,0⟩).getWord w
            let hasForced := checkCols10Fast (rem + 1).toUInt32 colRem != 0
            let fW := if hasForced then containTable.getD ((checkCols10Fast (rem + 1).toUInt32 colRem).toNat * 11 + d) ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩
            if hasForced then b0 &&& fW.getWord w else b0) >>> b.toUInt64) &&& 1) = 1 := by
          dsimp only
          by_cases hhf : (checkCols10Fast (rem + 1).toUInt32 colRem != 0) = true
          · simp only [hhf, ↓reduceIte]
            exact hband _ _ hb0 (hbitHelper _ hfBit)
          · simp only [hhf, ↓reduceIte]
            exact hb0
        dsimp only
        split
        · rename_i heqW
          have hweq : w = startW := beq_iff_eq.mp heqW
          have hbmLe : (begin &&& 63) ≤ b := by
            have h1 : begin = (startW <<< 6) + (begin &&& 63) := by
              dsimp only [startW]
              rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, show (63 : Nat) = 2 ^ 6 - 1 from rfl,
                Nat.and_two_pow_sub_one_eq_mod, Nat.mul_comm, Nat.div_add_mod]
            rw [← hweq] at h1; omega
          have hbmLt : (begin &&& 63) < 64 := by
            rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by omega)
          have hmaskBit : ((((~~~(0 : UInt64)) <<< (begin &&& 63).toUInt64) >>> b.toUInt64) &&& 1) = 1 := by
            have htab : (List.range 64).all (fun s => (List.range 64).all fun t =>
                !(s ≤ t) || ((((~~~(0 : UInt64)) <<< s.toUInt64) >>> t.toUInt64) &&& 1) == 1) = true := by
              native_decide
            have h := List.all_eq_true.mp (List.all_eq_true.mp htab (begin &&& 63) (List.mem_range.mpr hbmLt)) b (List.mem_range.mpr hbLt64)
            simp only [hbmLe, decide_true, Bool.not_true, Bool.false_or, beq_iff_eq] at h
            exact h
          exact hband _ _ hb1 hmaskBit
        · exact hb1
      have hstepB := allBits_true hstepW b hbLt64 hbitSet
      rw [hkIdxEq, hkIdxGet] at hstepB
      -- Apply induction hypothesis!
      have hmU : m.toUInt32.toNat = m := by simp [Nat.toUInt32, Nat.mod_eq_of_lt (show m < 2 ^ 32 by omega)]
      have hcatNext : (m.toUInt32 :: prev).reverse.map UInt32.toNat ++ rest = encode M r c := by
        simp only [List.reverse_cons, List.map_append, List.map_singleton, List.append_assoc,
          List.singleton_append, hmU]
        exact hcat
      have hleftNext : (left - d.toUInt32).toNat = (rest.map (bits 10)).sum := by
        have hdU : d.toUInt32.toNat = d := by simp [Nat.toUInt32, Nat.mod_eq_of_lt (show d < 2 ^ 32 by omega)]
        rw [UInt32.toNat_sub_of_le left d.toUInt32 (UInt32.le_iff_toNat_le.mpr (by omega)), hdU]; omega
      have hordNext : (fun l : List Nat => match l with
        | [] => True
        | m' :: _ => bits 10 m' ≤ d ∧
          (bits 10 m' = d → ∀ idx < (bks10.getD d #[]).size,
            (bks10.getD d #[]).getD idx 0 = m'.toUInt32 → kIdx ≤ idx)) rest := by
        cases hrest : rest with
        | nil => trivial
        | cons m' rest' =>
          refine ⟨htailDesc m' (by simp [hrest]), ?_⟩
          intro hdeq idx hidx hget
          have hpw : (m :: m' :: rest').Pairwise (fun a b => key 10 a ≤ key 10 b) := by
            have := hform.sorted
            rw [← hcat, hrest] at this
            exact (List.pairwise_append.mp this).2.1
          have hkey := (List.pairwise_cons.mp hpw).1 m' (by simp)
          unfold key at hkey
          rw [hdeq] at hkey
          have hmLe : m ≤ m' := by omega
          have hm'Dom : m' < 1024 := hform.domain m' (htailMem m' (by simp [hrest]))
          have hm'U : m'.toUInt32.toNat = m' := by simp [Nat.toUInt32, Nat.mod_eq_of_lt (show m' < 2 ^ 32 by omega)]
          exact bks10_mono d hdLe10 kIdx idx hkIdxLt hidx (by rw [hkIdxGet, hget, hmU, hm'U]; exact hmLe)
      have hcrNext := colRem_step colRem defSum m rest hmDom hcr
      have htiesNext := nextTies_inv ties prev m hmDom hties
      have hpoolNext : (if rem == 0 then pool else updatePool pool prev m.toUInt32 floorRow
          (if rem == 0 then 0 else min d ((left - d.toUInt32).toNat - floorRow * (rem - 1)))).size = 11 ∧
          poolInv (if rem == 0 then pool else updatePool pool prev m.toUInt32 floorRow
          (if rem == 0 then 0 else min d ((left - d.toUInt32).toNat - floorRow * (rem - 1)))) floorRow d rest := by
        by_cases hr0 : rem = 0
        · subst hr0
          have hrestNil : rest = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at htl; omega)
          subst hrestNil
          simp only [beq_self_eq_true, ↓reduceIte]
          exact ⟨hpsz, fun x hx => by simp at hx⟩
        · simp only [beq_false_of_ne hr0, Bool.false_eq_true, ↓reduceIte]
          let nupper := min d ((left - d.toUInt32).toNat - floorRow * (rem - 1))
          have hprevDom : ∀ u ∈ prev, u.toNat < 1024 := by
            intro u hu
            have hmem : u.toNat ∈ encode M r c := by
              rw [← hcat]; exact List.mem_append_left _ (List.mem_map.mpr ⟨u, List.mem_reverse.mpr hu, rfl⟩)
            exact hform.domain u.toNat hmem
          have hsafePrev : ∀ u ∈ prev, ∀ x ∈ rest, bits 10 (u.toNat &&& m.toUInt32.toNat &&& x) ≤ 3 := by
            intro u hu x hx
            rw [hmU]
            have hsub : [u.toNat, m, x].Sublist (encode M r c) := by
              rw [← hcat]
              have h1 : [u.toNat].Sublist (prev.reverse.map UInt32.toNat) :=
                List.singleton_sublist.mpr (List.mem_map.mpr ⟨u, List.mem_reverse.mpr hu, rfl⟩)
              have h2 : [m, x].Sublist (m :: rest) :=
                List.Sublist.cons₂ m (List.singleton_sublist.mpr hx)
              exact h1.append h2
            exact hform.safe u.toNat m x hsub
          have hpinvSub : poolInv pool floorRow nupper rest := by
            intro x hx d' idx' hd' hlo' hhi' hidx' hget'
            exact hpinv x (by simp [hx]) d' idx' hd' hlo' (by omega) hidx' hget'
          have hupRes := updatePool_inv pool hpsz prev m.toUInt32 floorRow nupper (by omega)
            (by rw [hmU]; exact hmDom) hprevDom rest hpinvSub hsafePrev
          refine ⟨hupRes.1, ?_⟩
          intro x hx d' idx' hd' hlo' hhi' hidx' hget'
          have hd'LeNup : d' ≤ nupper := by
            obtain ⟨u1, v1, heqR⟩ := List.mem_iff_append.mp hx
            have hrestNoX : floorRow * (rem - 1) ≤ ((u1 ++ v1).map (bits 10)).sum := by
              have h1 := hfloorSum (u1 ++ v1) (fun y hy => hfloor y (htailMem y (by
                rw [List.mem_cons]; right; rw [heqR]; simp at hy ⊢; rcases hy with h | h; exact Or.inl h; exact Or.inr (Or.inr h))))
              have hlenU : (u1 ++ v1).length = rem - 1 := by
                have h2 : (u1 ++ x :: v1).length = rem := by rw [← heqR]; simp at htl; exact htl
                simp at h2 ⊢; omega
              rwa [hlenU] at h1
            have hsumSplit : (rest.map (bits 10)).sum = d' + ((u1 ++ v1).map (bits 10)).sum := by
              rw [heqR, hd']; simp; omega
            dsimp only [nupper]; omega
          exact hupRes.2 x hx d' idx' hd' hlo' hd'LeNup hidx' hget'
      rw [hmU] at hstepB
      exact ih (left - d.toUInt32) d kIdx (Fast10.nextTies ties m.toUInt32) _ _ _ (m.toUInt32 :: prev) rest
        (by omega) (by simp; omega) (by simp at htl; exact htl) hcatNext hleftNext hdLe10 hordNext
        htiesNext hcrNext hpoolNext.1 hpoolNext.2 hstepB

/-- Soundness of sharded Width-10 verification: if all `numShards` shards pass for `(target, minCol, floorRow)`,
no K_{4,4}-free 18×18 matrix of weight 197 can have a 10-column anchor slice of core weight `target`. -/
theorem check10Shards_sound (target minCol floorRow numShards : Nat)
    (htarget : 103 ≤ target) (htargetHi : target ≤ 105)
    (hminCol : target - 96 = minCol)
    (hfloorRow : target - 100 = floorRow)
    (hnum : 0 < numShards)
    (hshards : ∀ s < numShards, check10Shard target 10 minCol floorRow 197 s numShards = true)
    (M : Square) (free : Free M) (hw : weight M = 197)
    (a : I) (cs : List I) (hc : cs.Nodup) (hlen : cs.length = 10)
    (hit : ∀ j ∈ cs, M a j = true)
    (hsum : (cs.map (deg (tr M))).sum = target + 10) : False := by
  have hprev : ∀ sub : List I, sub.Nodup → (∀ j ∈ sub, M a j = true) →
      sub.length + 1 = cs.length → (sub.map (deg (tr M))).sum ≤ 96 + sub.length := by
    intro sub hnd hhit hsubLen
    have h9 : sub.length = 9 := by omega
    have hcap := Z18Eq196.width9Bound M free a sub hnd hhit h9
    change (sub.map (deg (tr M))).sum ≤ 96 + 9 at hcap; omega
  obtain ⟨ms, outs, ⟨r, c, hrLen, hcLen, ndAR, ndC, hitC, can, rfl⟩, hform, hmsLen, houtLen, hadm, hwSum, hcoreSum, hminC⟩ :=
    coreAndOutside M free a cs hc hit 96 hprev
  rw [hlen] at hform houtLen hadm hwSum hcoreSum hminC hcLen
  have hmsSum : ((encode M r c).map (bits 10)).sum = target := by omega
  have houtSum : (outs.map Pack.size).sum = 197 - 10 - target := by omega
  -- Every row in `encode M r c` has `bits 10 m ≥ floorRow` (since Z(16,10) ≤ 100)
  have hfloor : ∀ m ∈ encode M r c, floorRow ≤ bits 10 m := by
    intro m hm
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
    obtain ⟨u1, v1, heqR⟩ := List.mem_iff_append.mp hx
    let r16 := u1 ++ v1
    have hr16Len : r16.length = 16 := by
      have : (u1 ++ x :: v1).length = 17 := heqR ▸ hrLen
      simp only [List.length_append, List.length_cons] at this
      simp only [r16, List.length_append]; omega
    obtain ⟨r', c', pr', pc', can'⟩ := canonical M r16 c
    have hc'Len : c'.length = 10 := pc'.length_eq.trans hcLen
    have hr'Len : r'.length = 16 := pr'.length_eq.trans hr16Len
    have hndAR' : (a :: r').Nodup := by
      have hsub16 : (a :: r16).Sublist (a :: r) := by
        rw [heqR]; exact List.Sublist.cons₂ a (List.Sublist.append (List.Sublist.refl u1) (List.Sublist.cons x (List.Sublist.refl v1)))
      exact (pr'.cons a).symm.nodup (ndAR.sublist hsub16)
    have hndC' : c'.Nodup := pc'.symm.nodup ndC
    have hhitC' : ∀ j ∈ c', M a j = true := fun j hj => hitC j (pc'.subset hj)
    have hform16 : Form 10 (encode M r' c') := by
      rw [← hc'Len]
      refine ⟨fun w hw => ?_, safeCore free hndAR' hndC' hhitC', rowOrder can', colOrder can'⟩
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw
      exact fits _ _
    have hlt101 := noCore_sound (k := 10) (rows := 16) (target := 101) (by omega) (by omega) noCore_16_10_101
      hform16 (by simp [encode, hr'Len])
    have hsum16 : ((encode M r' c').map (bits 10)).sum + bits 10 (mask (M x) c) = target := by
      have heq1 : ((encode M r' c').map (bits 10)).sum = ((encode M r16 c).map (bits 10)).sum := by
        have hpSum := permSum (pr'.map fun i => (c.filter (M i)).length)
        have hcolEq (i : I) : bits 10 (mask (M i) c') = (c.filter (M i)).length := by
          rw [← hc'Len, count]; exact (pc'.filter (M i)).length_eq
        have hcolEq2 (i : I) : bits 10 (mask (M i) c) = (c.filter (M i)).length := by
          rw [← hcLen, count]
        simp only [encode, List.map_map, Function.comp_def, hcolEq, hcolEq2]
        exact hpSum
      rw [heq1]
      have hsplitR : ((encode M r c).map (bits 10)).sum =
          ((encode M r16 c).map (bits 10)).sum + bits 10 (mask (M x) c) := by
        rw [heqR]
        simp only [r16, encode, List.map_append, List.map_cons, list_sum_append, List.sum_cons]
        omega
      omega
    omega
  -- Pick the shard for `encode M r c`
  let s := match encode M r c with
    | m0 :: m1 :: m2 :: m3 :: _ => hash4 m0.toUInt32 m1.toUInt32 m2.toUInt32 m3.toUInt32 % numShards
    | _ => 0
  have hsLt : s < numShards := by
    dsimp only [s]
    split
    · exact Nat.mod_lt _ hnum
    · exact hnum
  have hpass := hshards s hsLt
  unfold check10Shard at hpass
  have hcr0 : crValid (initColRem10 minCol) (10 * minCol).toUInt32 (encode M r c) := by
    have hmcLt : minCol < 10 := by omega
    have htab : (List.range 10).all (fun mc =>
        (initColRem10 mc >>> 40 == 0) &&
        (List.range 10).all fun j => nib (initColRem10 mc) j == mc) = true := by native_decide
    have h := List.all_eq_true.mp htab minCol (List.mem_range.mpr hmcLt)
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    refine ⟨?_, ?_, ?_⟩
    · have hdiv0 : (initColRem10 minCol).toNat / 2 ^ 40 = 0 := by
        have := congrArg UInt64.toNat h.1
        rw [UInt64.toNat_shiftRight, UInt64.toNat_zero, Nat.shiftRight_eq_div_pow] at this
        simpa using this
      exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos 40)).mp hdiv0
    · intro j hj
      have hnj := beq_iff_eq.mp (List.all_eq_true.mp h.2 j (List.mem_range.mpr hj))
      have hmc := hminC j hj
      unfold colWeight at hmc
      rw [hnj]; omega
    · have hsum10 : ((List.range 10).map (nib (initColRem10 minCol))).sum = 10 * minCol := by
        have hcongr : (List.range 10).map (nib (initColRem10 minCol)) = (List.range 10).map (fun _ => minCol) := by
          apply List.map_congr_left; intro j hj
          exact beq_iff_eq.mp (List.all_eq_true.mp h.2 j (List.mem_range.mpr (List.mem_range.mp hj)))
        rw [hcongr]
        have aux : ∀ n : Nat, ((List.range n).map fun _ => minCol).sum = n * minCol := by
          intro n; induction n with
          | zero => simp
          | succ n ihn => rw [List.range_succ, List.map_append, List.map_singleton, list_sum_append, list_sum_singleton, ihn, Nat.succ_mul]
        exact aux 10
      rw [hsum10]; simp [Nat.toUInt32, Nat.mod_eq_of_lt (show 10 * minCol < 2 ^ 32 by omega)]
  have hties0 : tiesInv 511 [] := by
    refine ⟨by decide, fun j hj => ?_⟩
    have htab : (List.range 9).all (fun k => (511 : UInt32).toNat.testBit k) = true := by decide
    have h1 := List.all_eq_true.mp htab j (List.mem_range.mpr hj)
    rw [h1]; simp
  have hpool0 : fullPool10.size = 11 ∧ poolInv fullPool10 floorRow 10 (encode M r c) := by
    refine ⟨by native_decide, ?_⟩
    intro m _ d idx hd _ hhi hidx _
    exact List.all_eq_true.mp (List.all_eq_true.mp fullPool10_sound d (List.mem_range.mpr (by omega))) idx (List.mem_range.mpr hidx)
  have hshardMatch : match encode M r c with
      | m0 :: m1 :: m2 :: m3 :: _ =>
        numShards ≤ 1 ∨ hash4 m0.toUInt32 m1.toUInt32 m2.toUInt32 m3.toUInt32 % numShards = s
      | _ => True := by
    dsimp only [s]
    cases encode M r c with
    | nil => trivial
    | cons m0 t0 => cases t0 with
      | nil => trivial
      | cons m1 t1 => cases t1 with
        | nil => trivial
        | cons m2 t2 => cases t2 with
          | nil => trivial
          | cons m3 t3 => exact Or.inr rfl
  exact dfsPool10_sound (197 - 10 - target) floorRow s numShards (by omega)
    M r c hrLen hcLen can outs houtLen hadm (by omega) hform hfloor hshardMatch
    17 target.toUInt32 10 0 511 (initColRem10 minCol) (10 * minCol).toUInt32 fullPool10 [] (encode M r c)
    (Nat.le_refl _) (by simp) hmsLen (by simp)
    (by simp [Nat.toUInt32, Nat.mod_eq_of_lt (show target < 2 ^ 32 by omega), hmsSum])
    (Nat.le_refl _)
    (by cases hms : encode M r c with
      | nil => trivial
      | cons m0 _ => exact ⟨bits10_le10 m0 (hform.domain m0 (by simp [hms])), fun _ _ _ _ => Nat.zero_le _⟩)
    hties0 hcr0 hpool0.1 hpool0.2 hpass

/-- Discharges width 10 (`cap 10 = 102`) directly from the sharded pure-Lean checks for loads 105, 104, and 103. -/
theorem width10BoundFromShards
    {n105 n104 n103 : Nat} (hn105 : 0 < n105) (hn104 : 0 < n104) (hn103 : 0 < n103)
    (h105 : ∀ s < n105, check10Shard 105 10 9 5 197 s n105 = true)
    (h104 : ∀ s < n104, check10Shard 104 10 8 4 197 s n104 = true)
    (h103 : ∀ s < n103, check10Shard 103 10 7 3 197 s n103 = true)
    (M : Square) (free : Free M) (hw : weight M = 197)
    (a : I) (cs : List I) (hc : cs.Nodup) (hit : ∀ j ∈ cs, M a j = true) (hlen : cs.length = 10) :
    (cs.map (deg (tr M))).sum ≤ cap 10 + 10 := by
  change (cs.map (deg (tr M))).sum ≤ 102 + 10
  apply Classical.byContradiction
  intro hgt
  have hge113 : 113 ≤ (cs.map (deg (tr M))).sum := by omega
  obtain ⟨ms, form, mlen, tot⟩ := getForm M free a cs hc hit
  rw [hlen] at form tot
  have hlt106 := noCore_sound (k := 10) (rows := 17) (target := 106) (by omega) (by omega)
    noCore_17_10_106 form mlen
  have hle115 : (cs.map (deg (tr M))).sum ≤ 115 := by omega
  have hcases : (cs.map (deg (tr M))).sum = 113 ∨ (cs.map (deg (tr M))).sum = 114 ∨
      (cs.map (deg (tr M))).sum = 115 := by omega
  rcases hcases with h113 | h114 | h115
  · exact check10Shards_sound 103 7 3 n103 (by omega) (by omega) rfl rfl hn103 h103 M free hw a cs hc hlen hit h113
  · exact check10Shards_sound 104 8 4 n104 (by omega) (by omega) rfl rfl hn104 h104 M free hw a cs hc hlen hit h114
  · exact check10Shards_sound 105 9 5 n105 (by omega) (by omega) rfl rfl hn105 h105 M free hw a cs hc hlen hit h115

end Z18Eq196.Fast10Sound
