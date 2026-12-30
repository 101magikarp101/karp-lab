import Bridge
import RectSound
import Width9
import Fast10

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

end Z18Eq196.Fast10Sound
