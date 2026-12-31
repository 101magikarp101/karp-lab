import Pool
import ExtendSound
namespace Z18Eq196.RectSearch
open Rect

private theorem tabBit (p : Nat → Bool) (m : Nat) (hm : m < 2048) (h : p m = true) :
    (tab p).testBit m = true := by
  have aux (l : List Nat) (hl : m ∈ l) :
      (l.foldr (fun t acc => if p t then acc ||| (1 <<< t) else acc) (0 : Nat)).testBit m = true := by
    induction l with
    | nil => simp at hl
    | cons t ts ih =>
      rw [List.foldr_cons]
      rcases List.mem_cons.mp hl with rfl|e
      · simp [h,Nat.testBit_or,Nat.testBit_shiftLeft]
      · split <;> simp [Nat.testBit_or,ih e]
  exact aux _ (List.mem_range.mpr hm)

private theorem tabLt (p : Nat → Bool) : tab p < 2 ^ 2048 := by
  have aux (l : List Nat) (hl : ∀ t ∈ l, t < 2048) :
      l.foldr (fun t acc => if p t then acc ||| (1 <<< t) else acc) (0 : Nat) < 2 ^ 2048 := by
    induction l with
    | nil => exact Nat.two_pow_pos 2048
    | cons t ts ih =>
      rw [List.foldr_cons]
      have hts := ih (fun x hx => hl x (by simp [hx]))
      have ht := hl t (by simp)
      split
      · have h1 : (1 <<< t) < 2 ^ 2048 := by
          rw [Nat.shiftLeft_eq, Nat.one_mul]
          exact Nat.pow_lt_pow_right (by omega) ht
        exact Nat.or_lt_two_pow hts h1
      · exact hts
  exact aux _ (fun t ht => List.mem_range.mp ht)

private theorem tabGet (p : Nat → Nat → Bool) (n j m : Nat)
    (hj : j < n) (hm : m < 2048) (h : p j m = true) :
    (((List.range n).map fun t => tab (p t)).toArray.getD j 0).testBit m = true := by
  simpa [Array.getD,hj] using tabBit (p j) m hm h

private theorem visits (f : Nat → Bool) (fuel s m : Nat)
    (pass : foreachMask f fuel s = true) (bit : s.testBit m = true) : f m = true := by
  induction fuel generalizing s with
  | zero =>
    simp [foreachMask] at pass
    simp [pass] at bit
  | succ n ih =>
    have sn : s ≠ 0 := by intro e; simp [e] at bit
    simp only [foreachMask, beq_eq_false_iff_ne.mpr sn, Bool.false_eq_true,
      ↓reduceIte, Bool.and_eq_true] at pass
    have le := (Nat.le_log2 sn).mpr (Nat.ge_two_pow_of_testBit bit)
    by_cases eq : m = s.log2
    · exact eq.symm ▸ pass.1
    apply ih _ pass.2
    rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_mod_two_pow]
    simp [bit,show m < s.log2 by omega]

private theorem scheduled (n : Nat) (f : Nat → Bool) (s m : Nat)
    (pass : schedule n f s = true) (bit : s.testBit m = true) : f m = true := by
  have eq (fuel b : Nat) : parallelMasks f fuel b = foreachMask f fuel b := by
    induction fuel generalizing b with
    | zero => rfl
    | succ n ih =>
      rw [parallelMasks,foreachMask]
      split
      · rfl
      dsimp only
      rw [ih,Bool.and_comm]; rfl
  unfold schedule at pass
  simp only [eq,ite_self] at pass
  exact visits f _ _ _ pass bit

private theorem keep (m p y : Nat) (l : List Nat) (bit : p.testBit y = true)
    (dom : y < 2048) (dm : m < 2048)
    (ok : ∀ x ∈ l, bits 11 (y &&& (x &&& m)) ≤ 3) :
    (shrink m p l).testBit y = true := by
  induction l generalizing p with
  | nil => exact bit
  | cons x xs ih =>
    rw [shrink]
    apply ih _ _ (fun z hz => ok z (by simp [hz]))
    split
    · exact bit
    rw [Nat.testBit_and, bit, Bool.true_and]
    have lt : x &&& m < 2048 := Nat.lt_of_le_of_lt Nat.and_le_right dm
    exact tabGet (fun t y => thin32 ((y &&& t).toUInt32)) 2048 _ _ lt dom
      (thin32_bits (k:=11) (by decide) (Nat.lt_of_le_of_lt Nat.and_le_left dom) (ok x (by simp)))

-- ============================================================
-- Small-pool UInt64 DFS soundness helpers
-- ============================================================

private theorem ctz64_pow2 (i : Nat) (hi : i < 64) :
    Fast10.ctz64 ((1 : UInt64) <<< i.toUInt64) = i := by
  have tab : (List.range 64).all (fun k => Fast10.ctz64 ((1 : UInt64) <<< k.toUInt64) == k) = true := by
    native_decide
  exact beq_iff_eq.mp (List.all_eq_true.mp tab i (List.mem_range.mpr hi))

private theorem bit64_iff_testBit (x : UInt64) (i : Nat) (hi : i < 64) :
    (((x >>> i.toUInt64) &&& 1) = 1) ↔ x.toNat.testBit i = true := by
  have hiU : i.toUInt64.toNat = i := by
    simp [Nat.toUInt64, Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega)]
  have h1 : (((x >>> i.toUInt64) &&& 1).toNat) = (x.toNat / 2 ^ i) % 2 := by
    rw [UInt64.toNat_and, UInt64.toNat_shiftRight, UInt64.toNat_one, hiU,
      Nat.mod_eq_of_lt hi, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
  constructor
  · intro h; rw [← h1, h]; rfl
  · intro h; apply UInt64.toNat_inj.mp; rw [h1, h]; rfl

private theorem lsb_eq_pow2 (bits : UInt64) (hne : bits ≠ 0) :
    ∃ b < 64, Fast10.ctz64 bits = b ∧
      bits.toNat.testBit b = true ∧
      ∀ j < 64, j ≠ b → (bits &&& (bits - 1)).toNat.testBit j = bits.toNat.testBit j := by
  have hpos : 0 < bits.toNat := by
    cases h0 : bits.toNat with
    | zero => exact False.elim (hne (UInt64.toNat_inj.mp h0))
    | succ _ => omega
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
    by_cases hk : k < b <;> simp [hk, hmin]
  have hdivOdd : (bits.toNat / 2 ^ b) % 2 = 1 := by
    have := (Nat.testBit_eq_decide_div_mod_eq (x := bits.toNat) (i := b)).symm
    rw [hbit] at this
    simpa using this
  have hpowPos : 0 < 2 ^ b := Nat.two_pow_pos b
  let q := bits.toNat / 2 ^ b / 2
  have hbitsEq : bits.toNat = (2 * q + 1) * 2 ^ b := by
    have h1 := Nat.div_add_mod bits.toNat (2 ^ b)
    have h2 := Nat.div_add_mod (bits.toNat / 2 ^ b) 2
    rw [hmod0, Nat.add_zero] at h1
    rw [hdivOdd] at h2
    calc bits.toNat = 2 ^ b * (bits.toNat / 2 ^ b) := h1.symm
      _ = 2 ^ b * (2 * q + 1) := congrArg (2 ^ b * ·) h2.symm
      _ = (2 * q + 1) * 2 ^ b := Nat.mul_comm _ _
  have hsubNat : (bits - 1).toNat = 2 * q * 2 ^ b + (2 ^ b - 1) := by
    have hsub := UInt64.toNat_sub_of_le bits 1 (by rw [UInt64.le_iff_toNat_le]; simp; omega)
    rw [hsub, UInt64.toNat_one, hbitsEq, Nat.add_mul, Nat.one_mul]; omega
  have handClear : (bits &&& (bits - 1)).toNat = 2 * q * 2 ^ b := by
    rw [UInt64.toNat_and, hbitsEq, hsubNat]
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and]
    by_cases hk : k < b
    · have ht1 : ((2 * q + 1) * 2 ^ b).testBit k = false := by rw [← hbitsEq]; exact hmin k hk
      have ht2 : (2 * q * 2 ^ b).testBit k = false := by
        rw [Nat.testBit_mul_two_pow]; simp [show ¬(b ≤ k) by omega]
      rw [ht1, ht2]; rfl
    · have hge : b ≤ k := by omega
      have h1 : ((2 * q + 1) * 2 ^ b).testBit k = (2 * q + 1).testBit (k - b) := by
        rw [Nat.testBit_mul_two_pow]; simp [hge]
      have h2 : (2 * q * 2 ^ b + (2 ^ b - 1)).testBit k = (2 * q).testBit (k - b) := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
        have hkSplit : 2 ^ k = 2 ^ b * 2 ^ (k - b) := by rw [← Nat.pow_add, Nat.add_sub_cancel' hge]
        have hdivB : (2 * q * 2 ^ b + (2 ^ b - 1)) / 2 ^ b = 2 * q := by
          rw [Nat.mul_comm (2 * q) (2 ^ b), Nat.mul_add_div hpowPos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
        rw [hkSplit, ← Nat.div_div_eq_div_mul, hdivB]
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
        have hnat := congrArg BitVec.toNat (UInt64.toBitVec_not (a := bits))
        simp only [UInt64.toNat_toBitVec, BitVec.toNat_not] at hnat
        exact hnat
      have hlt : bits.toNat < 2 ^ 64 := bits.toNat_lt
      rw [UInt64.toNat_add, UInt64.toNat_one, h1,
        show 2 ^ 64 - 1 - bits.toNat + 1 = 2 ^ 64 - bits.toNat by omega,
        Nat.mod_eq_of_lt (by omega)]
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
        have h64 : 2 ^ 64 = 2 ^ (64 - b) * 2 ^ b := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
        have hdiff : 2 ^ 64 - bits.toNat = (2 ^ (64 - b) - (2 * q + 1)) * 2 ^ b := by
          rw [h64, hbitsEq, Nat.sub_mul]
        have h2b : (2 ^ 64 - bits.toNat).testBit b = true := by
          rw [hdiff, Nat.testBit_mul_two_pow]
          simp only [Nat.le_refl, decide_true, Nat.sub_self, Bool.true_and, Nat.testBit_zero]
          have hpowEven : 2 ^ (64 - b) % 2 = 0 := by
            obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : 64 - b ≠ 0)
            rw [hm, Nat.pow_succ]; omega
          have hleQ : 2 * q + 1 ≤ 2 ^ (64 - b) := by
            have := bits.toNat_lt; rw [h64, hbitsEq] at this
            exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_right this)
          exact decide_eq_true (by omega)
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
              have := bits.toNat_lt; rw [h64, h2p, hbitsEq] at this
              have : 2 * q + 1 < 2 * 2 ^ (64 - b - 1) := Nat.lt_of_mul_lt_mul_right this
              omega
            have hbv := BitVec.toNat_not (x := BitVec.ofNat (64 - b - 1) q)
            have hbitEq := congrArg (fun x => x.testBit m) hbv
            simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hqLt] at hbitEq
            rw [← hbitEq]
            have hmLt : m < 64 - b - 1 := by omega
            have hget := BitVec.getLsbD_not (x := BitVec.ofNat (64 - b - 1) q) (i := m)
            simp only [hmLt, decide_true, Bool.true_and] at hget
            rw [BitVec.testBit_toNat, hget, BitVec.getLsbD_ofNat]
            simp [hmLt]
          rw [hcompl]
          cases bits.toNat.testBit k <;> simp [show b ≠ k by omega]
        · have hf : bits.toNat.testBit k = false :=
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le bits.toNat_lt (Nat.pow_le_pow_right (by omega) (by omega)))
          simp [hf, show b ≠ k by omega]
  refine ⟨b, hb64, ?_, hbit, ?_⟩
  · unfold Fast10.ctz64
    rw [hlsb]
    have := ctz64_pow2 b hb64
    unfold Fast10.ctz64 at this
    have h1 : (((1 : UInt64) <<< b.toUInt64) &&& (~~~((1 : UInt64) <<< b.toUInt64) + 1)) = (1 : UInt64) <<< b.toUInt64 := by
      have tab : (List.range 64).all (fun k =>
        let p : UInt64 := (1 : UInt64) <<< k.toUInt64
        (p &&& (~~~p + 1)) == p) = true := by native_decide
      exact beq_iff_eq.mp (List.all_eq_true.mp tab b (List.mem_range.mpr hb64))
    rwa [h1] at this
  · intro j hj hneB
    rw [handClear, hbitsEq]
    by_cases hlt : j < b
    · rw [Nat.testBit_mul_two_pow, Nat.testBit_mul_two_pow]; simp [show ¬(b ≤ j) by omega]
    · rw [Nat.testBit_mul_two_pow, Nat.testBit_mul_two_pow]
      simp only [show b ≤ j by omega, decide_true, Bool.true_and]
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j - b ≠ 0)
      rw [hm, Nat.testBit_succ, Nat.testBit_succ]
      have : (2 * q + 1) / 2 = (2 * q) / 2 := by omega
      rw [this]

private theorem allBits64_true {bits : UInt64} {f : Nat → Bool} (h : allBits64 bits f = true) :
    ∀ i < 64, bits.toNat.testBit i = true → f i = true := by
  induction hn : bits.toNat using Nat.strongRecOn generalizing bits with
  | ind n ih =>
    intro i hi hbi
    by_cases h0 : bits = 0
    · subst h0; rw [← hn, UInt64.toNat_zero, Nat.zero_testBit] at hbi; exact Bool.noConfusion hbi
    · have hne : (bits == 0) = false := beq_false_of_ne h0
      unfold allBits64 at h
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
          rw [← hn] at hbi
          exact ih _ hlt h rfl i hi ((hrest i hi e).trans hbi)

-- bitsAsc completeness, bounds, and strict ascending order
private theorem bitsAsc_mem (fuel s : Nat) (acc : List Nat) (hs : s < 2 ^ fuel) (x : Nat) :
    x ∈ bitsAsc fuel s acc ↔ s.testBit x = true ∨ x ∈ acc := by
  induction fuel generalizing s acc with
  | zero =>
    have hs0 : s = 0 := by omega
    subst hs0; simp [bitsAsc]
  | succ f ih =>
    unfold bitsAsc
    by_cases hs0 : s = 0
    · subst hs0; simp
    · simp only [beq_eq_false_iff_ne.mpr hs0, Bool.false_eq_true, ↓reduceIte]
      have hlog : s.log2 ≤ f := by
        have := Nat.log2_lt hs0 |>.mpr hs; omega
      have hmodLt : s % (1 <<< s.log2) < 2 ^ f := by
        rw [Nat.shiftLeft_eq, Nat.one_mul]
        exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.pow_le_pow_right (by omega) hlog)
      rw [ih _ (s.log2 :: acc) hmodLt]
      simp only [List.mem_cons]
      rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_mod_two_pow]
      constructor
      · rintro (h | rfl | h)
        · exact Or.inl (Bool.and_eq_true _ _ |>.mp h).2
        · have hlogbit : s.testBit s.log2 = true := by
            rw [Nat.testBit_eq_decide_div_mod_eq]
            have h1 := Nat.log2_self_le hs0
            have h2 : s < 2 ^ (s.log2 + 1) := (Nat.log2_lt hs0).mp (Nat.lt_succ_self _)
            rw [Nat.pow_succ] at h2
            have hdiv : s / 2 ^ s.log2 = 1 := by
              have hge1 : 1 ≤ s / 2 ^ s.log2 := (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr (by omega)
              have hlt2 : s / 2 ^ s.log2 < 2 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr (by omega)
              omega
            rw [hdiv]; rfl
          exact Or.inl hlogbit
        · exact Or.inr h
      · rintro (h | h)
        · have hle := (Nat.le_log2 hs0).mpr (Nat.ge_two_pow_of_testBit h)
          by_cases eq : x = s.log2
          · exact Or.inr (Or.inl eq)
          · exact Or.inl (by simp [show x < s.log2 by omega, h])
        · exact Or.inr (Or.inr h)

private theorem bitsAsc_pairwise (fuel s : Nat) (acc : List Nat)
    (hacc : acc.Pairwise (· < ·)) (hgt : ∀ z ∈ acc, s < 2 ^ z) :
    (bitsAsc fuel s acc).Pairwise (· < ·) := by
  induction fuel generalizing s acc with
  | zero => exact hacc
  | succ f ih =>
    unfold bitsAsc
    by_cases hs0 : s = 0
    · subst hs0; simpa using hacc
    · simp only [beq_eq_false_iff_ne.mpr hs0, Bool.false_eq_true, ↓reduceIte]
      apply ih
      · apply List.pairwise_cons.mpr
        refine ⟨?_, hacc⟩
        intro z hz
        have h1 : 2 ^ s.log2 ≤ s := Nat.log2_self_le hs0
        have h2 : s < 2 ^ z := hgt z hz
        have h3 : 2 ^ s.log2 < 2 ^ z := Nat.lt_of_le_of_lt h1 h2
        by_cases hlt : s.log2 < z
        · exact hlt
        · have : 2 ^ z ≤ 2 ^ s.log2 := Nat.pow_le_pow_right (by omega) (by omega)
          omega
      · intro z hz
        rw [Nat.shiftLeft_eq, Nat.one_mul]
        have hmod : s % 2 ^ s.log2 < 2 ^ s.log2 := Nat.mod_lt _ (Nat.two_pow_pos _)
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact hmod
        · have h1 : 2 ^ s.log2 ≤ s := Nat.log2_self_le hs0
          have h2 : s < 2 ^ z := hgt z hz'
          omega

private def pairOrder (a b : UInt32 × UInt32) : Prop :=
  b.2.toNat < a.2.toNat ∨ (a.2.toNat = b.2.toNat ∧ a.1.toNat < b.1.toNat)

private theorem byWeight_lt (d : Nat) (hd : d < 12) : byWeight.getD d 0 < 2 ^ 2048 := by
  simpa [byWeight, Array.getD, hd] using tabLt (fun m => (pop32 m.toUInt32).toNat == d)

private theorem extractCandsList_props (pool minD hi lo d : Nat) (hhi : hi ≤ 11) (hd : d ≤ hi) :
    (∀ p ∈ extractCandsList pool minD hi lo d, p.1.toNat < 2048 ∧ p.2.toNat ≤ d) ∧
    (extractCandsList pool minD hi lo d).Pairwise pairOrder := by
  induction d with
  | zero =>
    unfold extractCandsList
    split
    · exact ⟨by simp, List.Pairwise.nil⟩
    · refine ⟨?_, ?_⟩
      · intro p hp
        obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hp
        have hlt : (if 0 == hi && lo != 0 then (pool &&& byWeight.getD 0 0) &&& atLeast.getD lo 0 else pool &&& byWeight.getD 0 0) < 2 ^ 2048 := by
          have hw := byWeight_lt 0 (by omega)
          have h1 : pool &&& byWeight.getD 0 0 < 2 ^ 2048 := Nat.lt_of_le_of_lt Nat.and_le_right hw
          split
          · exact Nat.lt_of_le_of_lt Nat.and_le_left h1
          · exact h1
        have htb := (bitsAsc_mem 2048 _ [] hlt m).mp hm
        rcases htb with htb | hnil
        · have hm2048 : m < 2048 := by
            by_cases h : m < 2048
            · exact h
            · have hf := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 2048 ≤ m)))
              rw [hf] at htb; exact Bool.noConfusion htb
          have hmU : m.toUInt32.toNat = m := by simp [Nat.toUInt32, Nat.mod_eq_of_lt (show m < 2 ^ 32 by omega)]
          exact ⟨by rw [hmU]; exact hm2048, by simp⟩
        · simp at hnil
      · have hpw := bitsAsc_pairwise 2048
            (if 0 == hi && lo != 0 then (pool &&& byWeight.getD 0 0) &&& atLeast.getD lo 0 else pool &&& byWeight.getD 0 0)
            [] List.Pairwise.nil (by simp)
        have hlt : (if 0 == hi && lo != 0 then (pool &&& byWeight.getD 0 0) &&& atLeast.getD lo 0 else pool &&& byWeight.getD 0 0) < 2 ^ 2048 := by
          have hw := byWeight_lt 0 (by omega)
          have h1 : pool &&& byWeight.getD 0 0 < 2 ^ 2048 := Nat.lt_of_le_of_lt Nat.and_le_right hw
          split
          · exact Nat.lt_of_le_of_lt Nat.and_le_left h1
          · exact h1
        have hsub : ∀ m ∈ bitsAsc 2048 (if 0 == hi && lo != 0 then (pool &&& byWeight.getD 0 0) &&& atLeast.getD lo 0 else pool &&& byWeight.getD 0 0) [], m < 2048 := by
          intro m hm
          rcases (bitsAsc_mem 2048 _ [] hlt m).mp hm with htb | hnil
          · by_cases h : m < 2048
            · exact h
            · have hf := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 2048 ≤ m)))
              rw [hf] at htb; exact Bool.noConfusion htb
          · simp at hnil
        -- map preserves pairwise
        have aux : ∀ l : List Nat, l.Pairwise (· < ·) → (∀ m ∈ l, m < 2048) →
            (l.map fun m => (m.toUInt32, (0 : UInt32))).Pairwise pairOrder := by
          intro l hl hdom
          induction l with
          | nil => exact List.Pairwise.nil
          | cons a as ih =>
            rcases List.pairwise_cons.mp hl with ⟨ha, has⟩
            apply List.pairwise_cons.mpr
            refine ⟨?_, ih has (fun x hx => hdom x (by simp [hx]))⟩
            intro b hb
            obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hb
            have haLt : a < 2048 := hdom a (by simp)
            have hmLt : m < 2048 := hdom m (by simp [hm])
            have haU : a.toUInt32.toNat = a := by simp [Nat.toUInt32, Nat.mod_eq_of_lt (show a < 2 ^ 32 by omega)]
            have hmU : m.toUInt32.toNat = m := by simp [Nat.toUInt32, Nat.mod_eq_of_lt (show m < 2 ^ 32 by omega)]
            exact Or.inr ⟨rfl, by rw [haU, hmU]; exact ha m hm⟩
        exact aux _ hpw hsub
  | succ d ih =>
    unfold extractCandsList
    split
    · exact ⟨by simp, List.Pairwise.nil⟩
    · obtain ⟨ihBnd, ihPw⟩ := ih (by omega)
      have hlt : (if d + 1 == hi && lo != 0 then (pool &&& byWeight.getD (d + 1) 0) &&& atLeast.getD lo 0 else pool &&& byWeight.getD (d + 1) 0) < 2 ^ 2048 := by
        have hw := byWeight_lt (d + 1) (by omega)
        have h1 : pool &&& byWeight.getD (d + 1) 0 < 2 ^ 2048 := Nat.lt_of_le_of_lt Nat.and_le_right hw
        split
        · exact Nat.lt_of_le_of_lt Nat.and_le_left h1
        · exact h1
      have hsub : ∀ m ∈ bitsAsc 2048 (if d + 1 == hi && lo != 0 then (pool &&& byWeight.getD (d + 1) 0) &&& atLeast.getD lo 0 else pool &&& byWeight.getD (d + 1) 0) [], m < 2048 := by
        intro m hm
        rcases (bitsAsc_mem 2048 _ [] hlt m).mp hm with htb | hnil
        · by_cases h : m < 2048
          · exact h
          · have hf := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 2048 ≤ m)))
            rw [hf] at htb; exact Bool.noConfusion htb
        · simp at hnil
      have hd1U : (d + 1).toUInt32.toNat = d + 1 := by
        simp [Nat.toUInt32, Nat.mod_eq_of_lt (show d + 1 < 2 ^ 32 by omega)]
      refine ⟨?_, ?_⟩
      · intro p hp
        rcases List.mem_append.mp hp with hp1 | hp2
        · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hp1
          have hm2048 := hsub m hm
          have hmU : m.toUInt32.toNat = m := by simp [Nat.toUInt32, Nat.mod_eq_of_lt (show m < 2 ^ 32 by omega)]
          exact ⟨by rw [hmU]; exact hm2048, by rw [hd1U]; exact Nat.le_refl _⟩
        · have ⟨h1, h2⟩ := ihBnd p hp2
          exact ⟨h1, by omega⟩
      · apply List.pairwise_append.mpr
        refine ⟨?_, ihPw, ?_⟩
        · have hpw := bitsAsc_pairwise 2048
            (if d + 1 == hi && lo != 0 then (pool &&& byWeight.getD (d + 1) 0) &&& atLeast.getD lo 0 else pool &&& byWeight.getD (d + 1) 0)
            [] List.Pairwise.nil (by simp)
          have aux : ∀ l : List Nat, l.Pairwise (· < ·) → (∀ m ∈ l, m < 2048) →
              (l.map fun m => (m.toUInt32, (d + 1).toUInt32)).Pairwise pairOrder := by
            intro l hl hdom
            induction l with
            | nil => exact List.Pairwise.nil
            | cons a as ihL =>
              rcases List.pairwise_cons.mp hl with ⟨ha, has⟩
              apply List.pairwise_cons.mpr
              refine ⟨?_, ihL has (fun x hx => hdom x (by simp [hx]))⟩
              intro b hb
              obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hb
              have haLt := hdom a (by simp)
              have hmLt := hdom m (by simp [hm])
              have haU : a.toUInt32.toNat = a := by simp [Nat.toUInt32, Nat.mod_eq_of_lt (show a < 2 ^ 32 by omega)]
              have hmU : m.toUInt32.toNat = m := by simp [Nat.toUInt32, Nat.mod_eq_of_lt (show m < 2 ^ 32 by omega)]
              exact Or.inr ⟨rfl, by rw [haU, hmU]; exact ha m hm⟩
          exact aux _ hpw hsub
        · intro a ha b hb
          obtain ⟨m, _, rfl⟩ := List.mem_map.mp ha
          have ⟨_, hb2⟩ := ihBnd b hb
          exact Or.inl (by dsimp only; omega)

private theorem extractCandsList_complete (pool minD hi lo d y : Nat)
    (hhi : hi ≤ 11) (hd : d ≤ hi) (hyDom : y < 2048)
    (hpool : pool.testBit y = true)
    (hmin : minD ≤ bits 11 y) (hmax : bits 11 y ≤ d)
    (hlo : bits 11 y = hi → lo ≤ y) :
    (y.toUInt32, (bits 11 y).toUInt32) ∈ extractCandsList pool minD hi lo d := by
  induction d with
  | zero =>
    have hby0 : bits 11 y = 0 := by omega
    unfold extractCandsList
    simp only [show ¬(0 < minD) by omega, ↓reduceIte]
    rw [hby0]
    apply List.mem_map.mpr
    refine ⟨y, ?_, rfl⟩
    have hlt : (if 0 == hi && lo != 0 then (pool &&& byWeight.getD 0 0) &&& atLeast.getD lo 0 else pool &&& byWeight.getD 0 0) < 2 ^ 2048 := by
      have hw := byWeight_lt 0 (by omega)
      have h1 : pool &&& byWeight.getD 0 0 < 2 ^ 2048 := Nat.lt_of_le_of_lt Nat.and_le_right hw
      split
      · exact Nat.lt_of_le_of_lt Nat.and_le_left h1
      · exact h1
    apply (bitsAsc_mem 2048 _ [] hlt y).mpr
    left
    have hw : (byWeight.getD 0 0).testBit y = true :=
      tabGet (fun d m => (pop32 m.toUInt32).toNat == d) 12 0 y (by omega) hyDom
        (beq_iff_eq.mpr (by rw [pop32_bits (k := 11) (by decide) hyDom, hby0]))
    split
    · rename_i hcond
      have hhi0 : 0 = hi := by simpa using (Bool.and_eq_true _ _ |>.mp hcond).1
      have hle := hlo (by omega)
      have hlb : (atLeast.getD lo 0).testBit y = true :=
        tabGet (fun j m => decide (j ≤ m)) 2048 lo y (by omega) hyDom (decide_eq_true hle)
      simp only [Nat.testBit_and, hpool, hw, hlb, Bool.and_true]
    · simp only [Nat.testBit_and, hpool, hw, Bool.and_true]
  | succ d ih =>
    unfold extractCandsList
    simp only [show ¬(d + 1 < minD) by omega, ↓reduceIte]
    rw [List.mem_append]
    by_cases heq : bits 11 y = d + 1
    · left
      rw [heq]
      apply List.mem_map.mpr
      refine ⟨y, ?_, rfl⟩
      have hlt : (if d + 1 == hi && lo != 0 then (pool &&& byWeight.getD (d + 1) 0) &&& atLeast.getD lo 0 else pool &&& byWeight.getD (d + 1) 0) < 2 ^ 2048 := by
        have hw := byWeight_lt (d + 1) (by omega)
        have h1 : pool &&& byWeight.getD (d + 1) 0 < 2 ^ 2048 := Nat.lt_of_le_of_lt Nat.and_le_right hw
        split
        · exact Nat.lt_of_le_of_lt Nat.and_le_left h1
        · exact h1
      apply (bitsAsc_mem 2048 _ [] hlt y).mpr
      left
      have hw : (byWeight.getD (d + 1) 0).testBit y = true :=
        tabGet (fun d m => (pop32 m.toUInt32).toNat == d) 12 (d + 1) y (by omega) hyDom
          (beq_iff_eq.mpr (by rw [pop32_bits (k := 11) (by decide) hyDom, heq]))
      split
      · rename_i hcond
        have hhiEq : d + 1 = hi := by simpa using (Bool.and_eq_true _ _ |>.mp hcond).1
        have hle := hlo (by omega)
        have hlb : (atLeast.getD lo 0).testBit y = true :=
          tabGet (fun j m => decide (j ≤ m)) 2048 lo y (by omega) hyDom (decide_eq_true hle)
        simp only [Nat.testBit_and, hpool, hw, hlb, Bool.and_true]
      · simp only [Nat.testBit_and, hpool, hw, Bool.and_true]
    · right
      exact ih (by omega) (by omega)

-- Bitmask construction lemmas
private theorem testBit_pow64 (k t : Nat) (hk : k < 64) :
    ((1 : UInt64) <<< k.toUInt64).toNat.testBit t = decide (k = t) := by
  have hkU : k.toUInt64.toNat = k := by
    simp [Nat.toUInt64, Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega)]
  have hpow : ((1 : UInt64) <<< k.toUInt64).toNat = 2 ^ k := by
    rw [UInt64.toNat_shiftLeft, UInt64.toNat_one, hkU, Nat.mod_eq_of_lt hk,
      Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) hk)]
  rw [hpow, Nat.testBit_two_pow]

private theorem testBit_tailMask (i j : Nat) (hi : i < 64) (hj : j < 64) (hle : i ≤ j) :
    (((~~~(0 : UInt64)) <<< i.toUInt64).toNat).testBit j = true := by
  have hiU : i.toUInt64.toNat = i := by
    simp [Nat.toUInt64, Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega)]
  have hnot0 : (~~~(0 : UInt64)).toNat = 2 ^ 64 - 1 := by decide
  rw [UInt64.toNat_shiftLeft, hnot0, hiU, Nat.mod_eq_of_lt hi, Nat.shiftLeft_eq,
    Nat.testBit_mod_two_pow, Nat.testBit_mul_two_pow]
  simp only [hj, decide_true, Bool.true_and, hle]
  rw [Nat.testBit_two_pow_sub_one]
  exact decide_eq_true (by omega)

private theorem testBit_live0 (sz i : Nat) (hsz : sz ≤ 64) (hi : i < sz) :
    ((if sz == 64 then ~~~(0 : UInt64) else ((1 : UInt64) <<< sz.toUInt64) - 1) : UInt64).toNat.testBit i = true := by
  by_cases h64 : sz = 64
  · subst h64
    have hnot0 : (~~~(0 : UInt64)).toNat = 2 ^ 64 - 1 := by decide
    simp only [beq_self_eq_true, ↓reduceIte, hnot0, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hi
  · simp only [beq_eq_false_iff_ne.mpr h64, Bool.false_eq_true, ↓reduceIte]
    have hszU : sz.toUInt64.toNat = sz := by
      simp [Nat.toUInt64, Nat.mod_eq_of_lt (show sz < 2 ^ 64 by omega)]
    have hpow : ((1 : UInt64) <<< sz.toUInt64).toNat = 2 ^ sz := by
      rw [UInt64.toNat_shiftLeft, UInt64.toNat_one, hszU, Nat.mod_eq_of_lt (show sz < 64 by omega),
        Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega : 1 < 2) (show sz < 64 by omega))]
    have hsub : (((1 : UInt64) <<< sz.toUInt64) - 1).toNat = 2 ^ sz - 1 := by
      rw [UInt64.toNat_sub_of_le _ 1 (by rw [UInt64.le_iff_toNat_le, hpow, UInt64.toNat_one]; exact Nat.one_le_two_pow),
        hpow, UInt64.toNat_one]
    rw [hsub, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hi

private theorem buildCompatMask_bit (cands : Array UInt32) (prev : List UInt32) (mi : UInt32)
    (i j : Nat) (hsz : cands.size ≤ 64) (hij : i ≤ j) (hj : j < cands.size)
    (hok : (thin32 (mi &&& cands[j]) || prev.all (fun x => thin32 (x &&& (mi &&& cands[j])))) = true) :
    (buildCompatMask cands prev mi i).toNat.testBit j = true := by
  have aux : ∀ k mask, (∀ t, mask.toNat.testBit t = true → (buildCompatMask.go cands prev mi k mask).toNat.testBit t = true) ∧
      (k ≤ j → (buildCompatMask.go cands prev mi k mask).toNat.testBit j = true) := by
    intro k
    induction hn : cands.size - k using Nat.strongRecOn generalizing k with
    | ind n ih =>
      intro mask
      unfold buildCompatMask.go
      by_cases hk : k < cands.size
      · simp only [hk, ↓reduceDIte]
        have ⟨hmono, hset⟩ := ih (cands.size - (k + 1)) (by omega) (k + 1) rfl
          (if (thin32 (mi &&& cands[k]) || prev.all fun x => thin32 (x &&& (mi &&& cands[k]))) = true
           then mask ||| (1 : UInt64) <<< k.toUInt64 else mask)
        refine ⟨?_, ?_⟩
        · intro t ht
          apply hmono t
          split
          · rw [UInt64.toNat_or, Nat.testBit_or, ht, Bool.true_or]
          · exact ht
        · intro hkj
          by_cases heq : k = j
          · subst heq
            apply hmono k
            simp only [hok, ↓reduceIte, UInt64.toNat_or, Nat.testBit_or, testBit_pow64 k k (by omega),
              decide_true, Bool.or_true]
          · exact hset (by omega)
      · simp only [hk, ↓reduceDIte]
        exact ⟨fun _ h => h, fun hkj => by omega⟩
  exact (aux i 0).2 hij

private theorem buildCompatOld_bit (cands : Array UInt32) (prev : List UInt32)
    (i j : Nat) (hsz : cands.size ≤ 64) (hij : i ≤ j) (hj : j < cands.size)
    (hok : (thin32 (cands[i] &&& cands[j]) || prev.all (fun x => thin32 (x &&& (cands[i] &&& cands[j])))) = true) :
    ((buildCompatOld cands prev).getD i 0).toNat.testBit j = true := by
  have hi : i < cands.size := by omega
  have h1 : (buildCompatOld cands prev).getD i 0 = buildCompatMask cands prev cands[i] i := by
    simp [buildCompatOld, Array.getD, hi]
  rw [h1]
  exact buildCompatMask_bit cands prev cands[i] i j hsz hij hj hok

private theorem buildColMask_bit (cands : Array UInt32) (j i : Nat)
    (hsz : cands.size ≤ 64) (hi : i < cands.size)
    (hbit : (((cands[i] >>> j.toUInt32) &&& 1) != 0) = true) :
    (buildColMask cands j).toNat.testBit i = true := by
  have aux : ∀ k mask, (∀ t, mask.toNat.testBit t = true → (buildColMask.go cands j.toUInt32 k mask).toNat.testBit t = true) ∧
      (k ≤ i → (buildColMask.go cands j.toUInt32 k mask).toNat.testBit i = true) := by
    intro k
    induction hn : cands.size - k using Nat.strongRecOn generalizing k with
    | ind n ih =>
      intro mask
      unfold buildColMask.go
      by_cases hk : k < cands.size
      · simp only [hk, ↓reduceDIte]
        have ⟨hmono, hset⟩ := ih (cands.size - (k + 1)) (by omega) (k + 1) rfl
          (if (((cands[k] >>> j.toUInt32) &&& 1) != 0) = true
           then mask ||| (1 : UInt64) <<< k.toUInt64 else mask)
        refine ⟨?_, ?_⟩
        · intro t ht
          apply hmono t
          split
          · rw [UInt64.toNat_or, Nat.testBit_or, ht, Bool.true_or]
          · exact ht
        · intro hki
          by_cases heq : k = i
          · subst heq
            apply hmono k
            simp only [hbit, ↓reduceIte, UInt64.toNat_or, Nat.testBit_or, testBit_pow64 k k (by omega),
              decide_true, Bool.or_true]
          · exact hset (by omega)
      · simp only [hk, ↓reduceDIte]
        exact ⟨fun _ h => h, fun hki => by omega⟩
  exact (aux 0 0).2 (Nat.zero_le i)

private theorem buildColMasks_bit (cands : Array UInt32) (j i : Nat)
    (hj : j < 11) (hsz : cands.size ≤ 64) (hi : i < cands.size)
    (hbit : (((cands[i] >>> j.toUInt32) &&& 1) != 0) = true) :
    ((buildColMasks cands).getD j 0).toNat.testBit i = true := by
  have h1 : (buildColMasks cands).getD j 0 = buildColMask cands j := by
    simp [buildColMasks, Array.getD, hj]
  rw [h1]
  exact buildColMask_bit cands j i hsz hi hbit

private theorem filterByPair_bit (cands : Array UInt32) (t : UInt32) (bits acc : UInt64)
    (j : Nat) (hj : j < 64) (hacc : acc.toNat.testBit j = true)
    (hok : thin32 (cands.getD j 0 &&& t) = true) :
    (filterByPair cands t bits acc).toNat.testBit j = true := by
  induction hn : bits.toNat using Nat.strongRecOn generalizing bits acc with
  | ind n ih =>
    by_cases h0 : bits = 0
    · subst h0; simp [filterByPair, hacc]
    · have hne : (bits == 0) = false := beq_false_of_ne h0
      unfold filterByPair
      simp only [hne, Bool.false_eq_true, ↓reduceDIte]
      obtain ⟨b, hb64, hctz, _, _⟩ := lsb_eq_pow2 bits h0
      rw [hctz]
      have hpos : 0 < bits.toNat := by
        cases h0' : bits.toNat with
        | zero => exact False.elim (h0 (UInt64.toNat_inj.mp h0'))
        | succ _ => omega
      have hsub : (bits - 1).toNat = bits.toNat - 1 :=
        UInt64.toNat_sub_of_le bits 1 (by rw [UInt64.le_iff_toNat_le]; simp; omega)
      have hlt : (bits &&& (bits - 1)).toNat < n := by
        rw [← hn, UInt64.toNat_and, hsub]
        exact Nat.lt_of_le_of_lt Nat.and_le_right (by omega)
      apply ih _ hlt (bits &&& (bits - 1)) _ ?_ rfl
      by_cases e : b = j
      · subst e; simp only [hok, ↓reduceIte]; exact hacc
      · split
        · exact hacc
        · rw [UInt64.toNat_and, Nat.testBit_and, hacc, Bool.true_and]
          have hnotBit : (~~~((1 : UInt64) <<< b.toUInt64)).toNat.testBit j = true := by
            have hbv := BitVec.getLsbD_not (x := ((1 : UInt64) <<< b.toUInt64).toBitVec) (i := j)
            rw [← UInt64.toBitVec_not, ← BitVec.testBit_toNat, UInt64.toNat_toBitVec] at hbv
            have hget : ((1 : UInt64) <<< b.toUInt64).toBitVec.getLsbD j = ((1 : UInt64) <<< b.toUInt64).toNat.testBit j := by
              rw [← BitVec.testBit_toNat, UInt64.toNat_toBitVec]
            rw [hbv, hget, testBit_pow64 b j hb64]
            simp [hj, e]
          exact hnotBit

private theorem filterByNew_bit (cands : Array UInt32) (mi : UInt32) (live : UInt64) (newPrev : List UInt32)
    (j : Nat) (hj : j < 64) (hlive : live.toNat.testBit j = true)
    (hok : ∀ x ∈ newPrev, thin32 (cands.getD j 0 &&& (x &&& mi)) = true) :
    (filterByNew cands mi live newPrev).toNat.testBit j = true := by
  induction newPrev generalizing live with
  | nil => exact hlive
  | cons x xs ih =>
    unfold filterByNew
    apply ih _ _ (fun z hz => hok z (by simp [hz]))
    split
    · exact hlive
    · exact filterByPair_bit cands (x &&& mi) live live j hj hlive (hok x (by simp))

-- ============================================================
-- Column-count nibble invariant for colRem and applyColMasks
-- ============================================================

private def colCount (rows : List UInt32) (j : Nat) : Nat :=
  (rows.filter fun m => ((m >>> j.toUInt32) &&& 1) != 0).length

private theorem u32_bit_iff_testBit (m : UInt32) (j : Nat) (hj : j < 32) :
    (((m >>> j.toUInt32) &&& 1) != 0) = m.toNat.testBit j := by
  have hjU : j.toUInt32.toNat = j := by
    simp [Nat.toUInt32, Nat.mod_eq_of_lt (show j < 2 ^ 32 by omega)]
  have hval : ((m >>> j.toUInt32) &&& 1).toNat = (m.toNat / 2 ^ j) % 2 := by
    rw [UInt32.toNat_and, UInt32.toNat_shiftRight, UInt32.toNat_one, hjU,
      Nat.mod_eq_of_lt hj, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hmod : (m.toNat / 2 ^ j) % 2 < 2 := Nat.mod_lt _ (by omega)
  by_cases h1 : (m.toNat / 2 ^ j) % 2 = 1
  · have hne : ((m >>> j.toUInt32) &&& 1) ≠ 0 := by
      intro heq; have := congrArg UInt32.toNat heq; rw [hval, h1] at this; simp at this
    simp [bne_iff_ne, hne, h1]
  · have heq : ((m >>> j.toUInt32) &&& 1) = 0 := by
      apply UInt32.toNat_inj.mp; rw [hval]; simp; omega
    simp [heq, h1]

private def nibVal (x : UInt64) (j : Nat) : Nat :=
  ((x >>> (4 * j).toUInt64) &&& (0xf : UInt64)).toNat

private def colRemOk (rows : List UInt32) (colRem : UInt64) : Prop :=
  (∀ j < 11, nibVal colRem j = 8 - min 8 (colCount rows j)) ∧
  colRem.toNat < 2 ^ 44

private theorem nibVal_lt16 (x : UInt64) (j : Nat) : nibVal x j < 16 := by
  unfold nibVal
  rw [UInt64.toNat_and]
  have h15 : (0xf : UInt64).toNat = 15 := by decide
  rw [h15]
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by omega)

private theorem nibVal_eq_div_mod (x : UInt64) (j : Nat) (hj : j < 11) :
    nibVal x j = (x.toNat / 2 ^ (4 * j)) % 16 := by
  unfold nibVal
  have hjU : (4 * j).toUInt64.toNat = 4 * j := by
    simp [Nat.toUInt64, Nat.mod_eq_of_lt (show 4 * j < 2 ^ 64 by omega)]
  have h15 : (0xf : UInt64).toNat = 15 := by decide
  rw [UInt64.toNat_and, UInt64.toNat_shiftRight, hjU, Nat.mod_eq_of_lt (by omega),
    h15, Nat.shiftRight_eq_div_pow]
  have hmod16 : ∀ n : Nat, n &&& 15 = n % 16 := by
    intro n
    have : (15 : Nat) = 2 ^ 4 - 1 := by decide
    rw [this, Nat.and_two_pow_sub_one_eq_mod]
  exact hmod16 _

private theorem nat_eq_of_nibbles (a b : Nat) (k : Nat)
    (ha : a < 16 ^ k) (hb : b < 16 ^ k)
    (h : ∀ j < k, (a / 16 ^ j) % 16 = (b / 16 ^ j) % 16) : a = b := by
  induction k generalizing a b with
  | zero => simp at ha hb; omega
  | succ k ih =>
    have h0 := h 0 (by omega)
    simp only [Nat.pow_zero, Nat.div_one] at h0
    have hdiv : a / 16 = b / 16 := by
      apply ih (a / 16) (b / 16)
      · rw [Nat.pow_succ, Nat.mul_comm] at ha; exact Nat.div_lt_of_lt_mul ha
      · rw [Nat.pow_succ, Nat.mul_comm] at hb; exact Nat.div_lt_of_lt_mul hb
      · intro j hj
        have h1 := h (j + 1) (by omega)
        rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at h1
        exact h1
    omega

private theorem nat_sub_nibbles (a b k : Nat)
    (ha : a < 16 ^ k) (hb : b < 16 ^ k)
    (hle : ∀ j < k, (b / 16 ^ j) % 16 ≤ (a / 16 ^ j) % 16) :
    b ≤ a ∧ ∀ j < k, ((a - b) / 16 ^ j) % 16 = (a / 16 ^ j) % 16 - (b / 16 ^ j) % 16 := by
  induction k generalizing a b with
  | zero =>
    simp at ha hb
    exact ⟨by omega, fun j hj => by omega⟩
  | succ k ih =>
    have h0 := hle 0 (by omega)
    simp only [Nat.pow_zero, Nat.div_one] at h0
    have ⟨hdivLe, hdivNib⟩ := ih (a / 16) (b / 16)
      (by rw [Nat.pow_succ, Nat.mul_comm] at ha; exact Nat.div_lt_of_lt_mul ha)
      (by rw [Nat.pow_succ, Nat.mul_comm] at hb; exact Nat.div_lt_of_lt_mul hb)
      (fun j hj => by
        have := hle (j + 1) (by omega)
        rwa [Nat.pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at this)
    have hba : b ≤ a := by omega
    have hsubDiv : (a - b) / 16 = a / 16 - b / 16 := by omega
    have hsubMod : (a - b) % 16 = a % 16 - b % 16 := by omega
    refine ⟨hba, ?_⟩
    intro j hj
    cases j with
    | zero => simpa using hsubMod
    | succ j =>
      rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hsubDiv]
      exact hdivNib j (by omega)

private theorem pow16_eq_pow2 (j : Nat) : 16 ^ j = 2 ^ (4 * j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Nat.pow_succ, ih, show 4 * (j + 1) = 4 * j + 4 by omega, Nat.pow_add]

private theorem initColRem_ok (oldPrev : List UInt32) : colRemOk oldPrev (initColRem oldPrev) := by
  have aux : ∀ k ≤ 11,
      let v := (List.range k).foldl (fun cr j =>
        let cnt := (oldPrev.filter fun m => ((m >>> j.toUInt32) &&& 1) != 0).length
        let r := if cnt ≥ 8 then 0 else 8 - cnt
        cr ||| (r.toUInt64 <<< (4 * j).toUInt64)) (0 : UInt64)
      (∀ j < k, nibVal v j = 8 - min 8 (colCount oldPrev j)) ∧ v.toNat < 2 ^ (4 * k) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨ihNib, ihLt⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      let prev := (List.range k).foldl (fun cr j =>
        let cnt := (oldPrev.filter fun m => ((m >>> j.toUInt32) &&& 1) != 0).length
        let r := if cnt ≥ 8 then 0 else 8 - cnt
        cr ||| (r.toUInt64 <<< (4 * j).toUInt64)) (0 : UInt64)
      let cnt := (oldPrev.filter fun m => ((m >>> k.toUInt32) &&& 1) != 0).length
      let r := if cnt ≥ 8 then 0 else 8 - cnt
      have hrLe : r ≤ 8 := by dsimp only [r]; split <;> omega
      have hrU : r.toUInt64.toNat = r := by
        simp [Nat.toUInt64, Nat.mod_eq_of_lt (show r < 2 ^ 64 by omega)]
      have hk4U : (4 * k).toUInt64.toNat = 4 * k := by
        simp [Nat.toUInt64, Nat.mod_eq_of_lt (show 4 * k < 2 ^ 64 by omega)]
      have hshNat : (r.toUInt64 <<< (4 * k).toUInt64).toNat = r * 2 ^ (4 * k) := by
        rw [UInt64.toNat_shiftLeft, hrU, hk4U, Nat.mod_eq_of_lt (show 4 * k < 64 by omega), Nat.shiftLeft_eq]
        have hlt64 : r * 2 ^ (4 * k) < 2 ^ 64 := by
          have : r * 2 ^ (4 * k) < 16 * 2 ^ (4 * k) := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)
          have : 16 * 2 ^ (4 * k) = 2 ^ (4 * (k + 1)) := by
            rw [show 4 * (k + 1) = 4 * k + 4 by omega, Nat.pow_add, Nat.mul_comm]
          have : 2 ^ (4 * (k + 1)) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 4 * (k + 1) ≤ 64)
          omega
        exact Nat.mod_eq_of_lt hlt64
      have horAdd : (prev ||| (r.toUInt64 <<< (4 * k).toUInt64)).toNat = prev.toNat + r * 2 ^ (4 * k) := by
        rw [UInt64.toNat_or, hshNat]
        have h1 : prev.toNat < 2 ^ (4 * k) := ihLt
        have horEq : ∀ a b s : Nat, a < 2 ^ s → (a ||| (b * 2 ^ s)) = a + b * 2 ^ s := by
          intro a b s ha
          apply Nat.eq_of_testBit_eq
          intro t
          rw [Nat.testBit_or]
          by_cases ht : t < s
          · have hb0 : (b * 2 ^ s).testBit t = false := by
              rw [Nat.testBit_mul_two_pow]; simp [show ¬(s ≤ t) by omega]
            have hadd : (a + b * 2 ^ s).testBit t = a.testBit t := by
              rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
              have hsSplit : b * 2 ^ s = (b * 2 ^ (s - t)) * 2 ^ t := by
                rw [Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel (by omega)]
              have hdiv : (a + b * 2 ^ s) / 2 ^ t = a / 2 ^ t + b * 2 ^ (s - t) := by
                rw [hsSplit, Nat.add_mul_div_right _ _ (Nat.two_pow_pos t)]
              have heven : (b * 2 ^ (s - t)) % 2 = 0 := by
                obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s - t ≠ 0)
                rw [hm, Nat.pow_succ, ← Nat.mul_assoc]
                exact Nat.mul_mod_left _ 2
              rw [hdiv, Nat.add_mod, heven, Nat.add_zero, Nat.mod_mod]
            rw [hb0, Bool.or_false, hadd]
          · have ha0 : a.testBit t = false :=
              Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : s ≤ t)))
            have hadd : (a + b * 2 ^ s).testBit t = (b * 2 ^ s).testBit t := by
              rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
              have htSplit : 2 ^ t = 2 ^ s * 2 ^ (t - s) := by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
              rw [htSplit, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
              have hdiv1 : (a + b * 2 ^ s) / 2 ^ s = b := by
                rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos s), Nat.div_eq_of_lt ha, Nat.zero_add]
              have hdiv2 : (b * 2 ^ s) / 2 ^ s = b := Nat.mul_div_cancel _ (Nat.two_pow_pos s)
              rw [hdiv1, hdiv2]
            rw [ha0, Bool.false_or, hadd]
        exact horEq prev.toNat r (4 * k) h1
      refine ⟨?_, ?_⟩
      · intro j hj
        rw [nibVal_eq_div_mod _ j (by omega), horAdd]
        by_cases hjk : j < k
        · have hprevNib := ihNib j hjk
          rw [nibVal_eq_div_mod _ j (by omega)] at hprevNib
          have hsp : r * 2 ^ (4 * k) = (r * 2 ^ (4 * (k - j))) * 2 ^ (4 * j) := by
            rw [Nat.mul_assoc, ← Nat.pow_add, show 4 * (k - j) + 4 * j = 4 * k by omega]
          have hdiv : (prev.toNat + r * 2 ^ (4 * k)) / 2 ^ (4 * j) =
              prev.toNat / 2 ^ (4 * j) + r * 2 ^ (4 * (k - j)) := by
            rw [hsp, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)]
          have hmod0 : (r * 2 ^ (4 * (k - j))) % 16 = 0 := by
            obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k - j ≠ 0)
            rw [hm, show 4 * (m + 1) = 4 * m + 4 by omega, Nat.pow_add, ← Nat.mul_assoc]
            exact Nat.mul_mod_left _ 16
          rw [hdiv, Nat.add_mod, hmod0, Nat.add_zero, Nat.mod_mod, hprevNib]
        · have hjkEq : j = k := by omega
          subst hjkEq
          rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt ihLt, Nat.zero_add,
            Nat.mod_eq_of_lt (by omega)]
          dsimp only [r, cnt, colCount]
          split <;> omega
      · rw [horAdd]
        have h16 : 2 ^ (4 * (k + 1)) = 16 * 2 ^ (4 * k) := by
          rw [show 4 * (k + 1) = 4 * k + 4 by omega, Nat.pow_add, Nat.mul_comm]
        rw [h16]
        have hprevLt : prev.toNat < 2 ^ (4 * k) := ihLt
        have : r * 2 ^ (4 * k) ≤ 8 * 2 ^ (4 * k) := Nat.mul_le_mul_right _ hrLe
        omega
  exact aux 11 (Nat.le_refl 11)

private theorem nib11_spec_check :
    (List.range 2048).all (fun m =>
      let v := nib11.getD m 0
      (v >>> 44) == 0 &&
      (List.range 11).all fun j =>
        ((v >>> (4 * j).toUInt64) &&& (0xf : UInt64)) ==
          if ((m.toUInt32 >>> j.toUInt32) &&& 1) != 0 then 1 else 0) = true := by
  native_decide

private theorem nib11_props (mi : UInt32) (hmi : mi.toNat < 2048) :
    (nib11.getD mi.toNat 0).toNat < 2 ^ 44 ∧
    ∀ j < 11, nibVal (nib11.getD mi.toNat 0) j = if (((mi >>> j.toUInt32) &&& 1) != 0) then 1 else 0 := by
  have hspec := List.all_eq_true.mp nib11_spec_check mi.toNat (List.mem_range.mpr hmi)
  have hpair := Bool.and_eq_true _ _ |>.mp hspec
  have hhi0 := beq_iff_eq.mp hpair.1
  have hdiv0 : (nib11.getD mi.toNat 0).toNat / 2 ^ 44 = 0 := by
    have := congrArg UInt64.toNat hhi0
    rw [UInt64.toNat_shiftRight, UInt64.toNat_zero, Nat.shiftRight_eq_div_pow] at this
    simpa using this
  refine ⟨(Nat.div_eq_zero_iff_lt (Nat.two_pow_pos 44)).mp hdiv0, ?_⟩
  intro j hj
  have hjSpec := beq_iff_eq.mp (List.all_eq_true.mp hpair.2 j (List.mem_range.mpr hj))
  have hmiEq : mi.toNat.toUInt32 = mi := UInt32.ofNat_toNat
  rw [hmiEq] at hjSpec
  unfold nibVal
  rw [hjSpec]
  split <;> rfl

private theorem nibVal_nz (x : UInt64) (j : Nat) (hj : j < 11) :
    nibVal ((x ||| (x >>> 1) ||| (x >>> 2) ||| (x >>> 3)) &&& (0x1111111111111111 : UInt64)) j =
      if nibVal x j > 0 then 1 else 0 := by
  -- Bit 4j+k (k=1,2,3) of 0x1111111111111111 is 0, and bit 4j is 1.
  -- Bit 4j of (x ||| x>>>1 ||| x>>>2 ||| x>>>3) is 1 iff at least one of bits 4j..4j+3 of x is 1, iff nibVal x j > 0!
  have hmaskTab : (List.range 11).all (fun k =>
      (((0x1111111111111111 : UInt64) >>> (4 * k).toUInt64) &&& (0xf : UInt64)) == 1) = true := by
    native_decide
  have hmj : (((0x1111111111111111 : UInt64) >>> (4 * j).toUInt64) &&& (0xf : UInt64)) = 1 :=
    beq_iff_eq.mp (List.all_eq_true.mp hmaskTab j (List.mem_range.mpr hj))
  have hjU : (4 * j).toUInt64.toNat = 4 * j := by
    simp [Nat.toUInt64, Nat.mod_eq_of_lt (show 4 * j < 2 ^ 64 by omega)]
  have hbit0 : ∀ (y : UInt64), (((y &&& (0x1111111111111111 : UInt64)) >>> (4 * j).toUInt64) &&& (0xf : UInt64)).toNat =
      if y.toNat.testBit (4 * j) then 1 else 0 := by
    intro y
    have h1 : (((y &&& (0x1111111111111111 : UInt64)) >>> (4 * j).toUInt64) &&& (0xf : UInt64)) =
        ((y >>> (4 * j).toUInt64) &&& (((0x1111111111111111 : UInt64) >>> (4 * j).toUInt64) &&& (0xf : UInt64))) := by
      apply UInt64.toNat_inj.mp
      apply Nat.eq_of_testBit_eq
      intro t
      simp only [UInt64.toNat_and, UInt64.toNat_shiftRight, hjU, Nat.mod_eq_of_lt (show 4 * j < 64 by omega),
        Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_assoc]
    rw [h1, hmj, UInt64.toNat_and, UInt64.toNat_shiftRight, UInt64.toNat_one, hjU,
      Nat.mod_eq_of_lt (show 4 * j < 64 by omega), Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have hm : (y.toNat / 2 ^ (4 * j)) % 2 < 2 := Nat.mod_lt _ (by omega)
    by_cases h : (y.toNat / 2 ^ (4 * j)) % 2 = 1 <;> simp [h] <;> omega
  unfold nibVal
  rw [hbit0]
  have horBits : (x ||| (x >>> 1) ||| (x >>> 2) ||| (x >>> 3)).toNat.testBit (4 * j) =
      (x.toNat.testBit (4 * j) || x.toNat.testBit (4 * j + 1) ||
       x.toNat.testBit (4 * j + 2) || x.toNat.testBit (4 * j + 3)) := by
    simp only [UInt64.toNat_or, UInt64.toNat_shiftRight, Nat.testBit_or, Nat.testBit_shiftRight]
    have h1 : (1 : UInt64).toNat % 64 = 1 := by decide
    have h2 : (2 : UInt64).toNat % 64 = 2 := by decide
    have h3 : (3 : UInt64).toNat % 64 = 3 := by decide
    rw [h1, h2, h3, Nat.add_comm 1 (4 * j), Nat.add_comm 2 (4 * j), Nat.add_comm 3 (4 * j)]
  rw [horBits]
  have hnib := nibVal_eq_div_mod x j hj
  have hlt16 : nibVal x j < 16 := nibVal_lt16 x j
  have htb : ∀ k < 4, x.toNat.testBit (4 * j + k) = (nibVal x j).testBit k := by
    intro k hk
    rw [hnib, show (16 : Nat) = 2 ^ 4 by rfl, Nat.testBit_mod_two_pow]
    simp only [hk, decide_true, Bool.true_and]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
      Nat.div_div_eq_div_mul, ← Nat.pow_add]
  have htb0 := htb 0 (by omega)
  simp only [Nat.add_zero] at htb0
  rw [htb0, htb 1 (by omega), htb 2 (by omega), htb 3 (by omega)]
  have h16 : ∀ v < 16, (if (v.testBit 0 || v.testBit 1 || v.testBit 2 || v.testBit 3) = true then 1 else 0) =
      if v > 0 then 1 else 0 := by
    decide
  exact h16 (nibVal x j) hlt16

private theorem colRem_step (rows : List UInt32) (colRem : UInt64) (mi : UInt32)
    (hok : colRemOk rows colRem) (hmi : mi.toNat < 2048) :
    let nz := (colRem ||| (colRem >>> 1) ||| (colRem >>> 2) ||| (colRem >>> 3)) &&& (0x1111111111111111 : UInt64)
    colRemOk (mi :: rows) (colRem - (nz &&& nib11.getD mi.toNat 0)) := by
  intro nz
  obtain ⟨hcrNib, hcrLt⟩ := hok
  obtain ⟨hnibLt, hnibVal⟩ := nib11_props mi hmi
  let sub := nz &&& nib11.getD mi.toNat 0
  have hsubLt : sub.toNat < 2 ^ 44 := by
    rw [UInt64.toNat_and]
    exact Nat.lt_of_le_of_lt Nat.and_le_right hnibLt
  have hsubNib : ∀ j < 11, nibVal sub j =
      if nibVal colRem j > 0 ∧ (((mi >>> j.toUInt32) &&& 1) != 0) = true then 1 else 0 := by
    intro j hj
    have h1 : nibVal sub j = (nibVal nz j &&& nibVal (nib11.getD mi.toNat 0) j) := by
      unfold nibVal
      have hjU : (4 * j).toUInt64.toNat = 4 * j := by
        simp [Nat.toUInt64, Nat.mod_eq_of_lt (show 4 * j < 2 ^ 64 by omega)]
      apply Nat.eq_of_testBit_eq
      intro t
      simp only [sub, UInt64.toNat_and, UInt64.toNat_shiftRight, hjU, Nat.mod_eq_of_lt (show 4 * j < 64 by omega),
        Nat.testBit_and, Nat.testBit_shiftRight]
      cases (nz.toNat.testBit (4 * j + t)) <;> cases ((nib11.getD mi.toNat 0).toNat.testBit (4 * j + t)) <;>
        cases ((0xf : UInt64).toNat.testBit t) <;> rfl
    rw [h1, nibVal_nz colRem j hj, hnibVal j hj]
    by_cases h1' : nibVal colRem j > 0 <;> by_cases h2' : (((mi >>> j.toUInt32) &&& 1) != 0) = true <;>
      simp [h1', h2']
  have hle : ∀ j < 11, (sub.toNat / 16 ^ j) % 16 ≤ (colRem.toNat / 16 ^ j) % 16 := by
    intro j hj
    rw [pow16_eq_pow2, ← nibVal_eq_div_mod _ j hj, ← nibVal_eq_div_mod _ j hj, hsubNib j hj]
    split <;> omega
  have hcr16 : colRem.toNat < 16 ^ 11 := by rw [pow16_eq_pow2]; exact hcrLt
  have hsub16 : sub.toNat < 16 ^ 11 := by rw [pow16_eq_pow2]; exact hsubLt
  have ⟨hba, hdiff⟩ := nat_sub_nibbles colRem.toNat sub.toNat 11 hcr16 hsub16 hle
  have hsubToNat : (colRem - sub).toNat = colRem.toNat - sub.toNat :=
    UInt64.toNat_sub_of_le colRem sub (UInt64.le_iff_toNat_le.mpr hba)
  refine ⟨?_, ?_⟩
  · intro j hj
    rw [nibVal_eq_div_mod _ j hj, hsubToNat, ← pow16_eq_pow2, hdiff j hj, pow16_eq_pow2,
      ← nibVal_eq_div_mod _ j hj, ← nibVal_eq_div_mod _ j hj, hsubNib j hj, hcrNib j hj]
    have hcnt : colCount (mi :: rows) j = colCount rows j + if (((mi >>> j.toUInt32) &&& 1) != 0) = true then 1 else 0 := by
      unfold colCount; simp only [List.filter_cons]; split <;> simp <;> omega
    rw [hcnt]
    cases hbit : (((mi >>> j.toUInt32) &&& 1) != 0) with
    | true =>
      simp only [↓reduceIte, and_true, Nat.min_def]
      split <;> split <;> split <;> omega
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, and_false, Nat.add_zero, Nat.sub_zero]
  · rw [hsubToNat]; omega

private theorem colRem_zero_of_done (rows : List UInt32) (colRem : UInt64)
    (hok : colRemOk rows colRem) (hge : ∀ j < 11, 8 ≤ colCount rows j) :
    colRem = 0 := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_zero]
  apply nat_eq_of_nibbles colRem.toNat 0 11 (by rw [pow16_eq_pow2]; exact hok.2) (by decide)
  intro j hj
  rw [pow16_eq_pow2, ← nibVal_eq_div_mod _ j hj, hok.1 j hj]
  have := hge j hj
  simp; omega

private theorem colCount_append (a b : List UInt32) (j : Nat) :
    colCount (a ++ b) j = colCount a j + colCount b j := by
  unfold colCount; rw [List.filter_append, List.length_append]

private theorem colCount_reverse (a : List UInt32) (j : Nat) :
    colCount a.reverse j = colCount a j := by
  unfold colCount; rw [List.filter_reverse, List.length_reverse]

private theorem applyColMasks_preserves (cands weights : Array UInt32) (colMasks : Array UInt64)
    (hcm : colMasks = buildColMasks cands) (hsz : cands.size ≤ 64) (hwSz : weights.size = cands.size)
    (ms : List Nat) (rem : Nat) (hrem : rem = ms.length) (hrem8 : rem ≤ 8)
    (prev : List UInt32) (colRem live : UInt64)
    (hcr : colRemOk prev colRem)
    (hfinal : ∀ j < 11, 8 ≤ colCount (ms.map Nat.toUInt32 ++ prev) j)
    (hidx : ∀ y ∈ ms, ∃ i, ∃ hi : i < cands.size,
      cands[i]'hi = y.toUInt32 ∧ weights[i]'(by omega) = (bits 11 y).toUInt32 ∧ live.toNat.testBit i = true) :
    ∀ y ∈ ms, ∃ i, ∃ hi : i < cands.size,
      cands[i]'hi = y.toUInt32 ∧ weights[i]'(by omega) = (bits 11 y).toUInt32 ∧
      (applyColMasks colMasks rem.toUInt32 colRem live).toNat.testBit i = true := by
  unfold applyColMasks
  by_cases hcr0 : colRem = 0
  · subst hcr0; simpa using hidx
  · simp only [beq_eq_false_iff_ne.mpr hcr0, Bool.false_eq_true, ↓reduceIte]
    have hremU : rem.toUInt32.toNat = rem := by
      simp [Nat.toUInt32, Nat.mod_eq_of_lt (show rem < 2 ^ 32 by omega)]
    have aux : ∀ k ≤ 11, ∀ lv : UInt64,
        (∀ y ∈ ms, ∃ i, ∃ hi : i < cands.size,
          cands[i]'hi = y.toUInt32 ∧ weights[i]'(by omega) = (bits 11 y).toUInt32 ∧ lv.toNat.testBit i = true) →
        ∀ y ∈ ms, ∃ i, ∃ hi : i < cands.size,
          cands[i]'hi = y.toUInt32 ∧ weights[i]'(by omega) = (bits 11 y).toUInt32 ∧
          (applyColMasks.go colMasks rem.toUInt32 colRem k lv).toNat.testBit i = true := by
      intro k hk
      induction k with
      | zero => intro lv hlv; exact hlv
      | succ j' ih =>
        intro lv hlv
        unfold applyColMasks.go
        let r : UInt32 := ((colRem >>> (4 * j').toUInt64) &&& (0xf : UInt64)).toUInt32
        have hrNat : r.toNat = nibVal colRem j' := by
          dsimp only [r, nibVal]
          have hlt := nibVal_lt16 colRem j'
          unfold nibVal at hlt
          rw [UInt64.toNat_toUInt32, Nat.mod_eq_of_lt (by omega)]
        have hrVal : r.toNat = 8 - min 8 (colCount prev j') := by
          rw [hrNat, hcr.1 j' (by omega)]
        have hcntGe := hfinal j' (by omega)
        rw [colCount_append] at hcntGe
        have hmsCntLe : colCount (ms.map Nat.toUInt32) j' ≤ rem := by
          rw [hrem]; unfold colCount
          exact Nat.le_trans (List.length_filter_le _ _) (by simp)
        have hrLeRem : r.toNat ≤ rem := by omega
        have hnotGt : ¬(r > rem.toUInt32) := by
          simp only [GT.gt, UInt32.lt_iff_toNat_lt, hremU]; omega
        by_cases hr0 : r = 0
        · simp only [r] at hr0
          simp only [hr0, beq_self_eq_true, ↓reduceIte]
          exact ih (by omega) lv hlv
        · have hr0' : (((colRem >>> (4 * j').toUInt64) &&& (0xf : UInt64)).toUInt32 == 0) = false :=
            beq_eq_false_iff_ne.mpr hr0
          have hnotGt' : ¬(((colRem >>> (4 * j').toUInt64) &&& (0xf : UInt64)).toUInt32 > rem.toUInt32) := hnotGt
          simp only [hr0', Bool.false_eq_true, ↓reduceIte, hnotGt']
          by_cases hreq : r = rem.toUInt32
          · have hreq' : (((colRem >>> (4 * j').toUInt64) &&& (0xf : UInt64)).toUInt32 == rem.toUInt32) = true :=
              beq_iff_eq.mpr hreq
            simp only [hreq', ↓reduceIte]
            have hrEqRem : colCount (ms.map Nat.toUInt32) j' = (ms.map Nat.toUInt32).length := by
              have h1 : r.toNat = rem := by rw [← hremU]; exact congrArg UInt32.toNat hreq
              simp only [List.length_map]
              omega
            have hallBit : ∀ y ∈ ms, (((y.toUInt32 >>> j'.toUInt32) &&& 1) != 0) = true := by
              intro y hy
              have hfiltEq : ((ms.map Nat.toUInt32).filter fun m => ((m >>> j'.toUInt32) &&& 1) != 0).length =
                  (ms.map Nat.toUInt32).length := hrEqRem
              have hmem : y.toUInt32 ∈ ms.map Nat.toUInt32 := List.mem_map.mpr ⟨y, hy, rfl⟩
              have hlenEq : ∀ (l : List UInt32) (p : UInt32 → Bool),
                  (l.filter p).length = l.length → ∀ x ∈ l, p x = true := by
                intro l p hlen x hx
                induction l with
                | nil => simp at hx
                | cons a as ihL =>
                  have hle := List.length_filter_le p as
                  cases hpa : p a with
                  | false =>
                    simp only [List.filter_cons, hpa, Bool.false_eq_true, ↓reduceIte, List.length_cons] at hlen
                    omega
                  | true =>
                    simp only [List.filter_cons, hpa, ↓reduceIte, List.length_cons] at hlen
                    rcases List.mem_cons.mp hx with rfl | hx'
                    · exact hpa
                    · exact ihL (by omega) hx'
              exact hlenEq _ _ hfiltEq _ hmem
            have hnlv : ∀ y ∈ ms, ∃ i, ∃ hi : i < cands.size,
                cands[i]'hi = y.toUInt32 ∧ weights[i]'(by omega) = (bits 11 y).toUInt32 ∧
                (lv &&& colMasks.getD j' 0).toNat.testBit i = true := by
              intro y hy
              obtain ⟨i, hi, hci, hwi, hlvi⟩ := hlv y hy
              refine ⟨i, hi, hci, hwi, ?_⟩
              rw [UInt64.toNat_and, Nat.testBit_and, hlvi, Bool.true_and, hcm]
              exact buildColMasks_bit cands j' i (by omega) hsz hi (by rw [hci]; exact hallBit y hy)
            have hnlvNe : (lv &&& colMasks.getD j' 0) ≠ 0 := by
              intro heq
              cases ms with
              | nil =>
                have : rem = 0 := by simpa using hrem
                have : r.toNat = 0 := by omega
                exact hr0 (UInt32.toNat_inj.mp this)
              | cons m0 _ =>
                obtain ⟨i, _, _, _, hbi⟩ := hnlv m0 (by simp)
                rw [heq] at hbi; simp at hbi
            simp only [beq_eq_false_iff_ne.mpr hnlvNe, Bool.false_eq_true, ↓reduceIte]
            exact ih (by omega) (lv &&& colMasks.getD j' 0) hnlv
          · have hreq' : (((colRem >>> (4 * j').toUInt64) &&& (0xf : UInt64)).toUInt32 == rem.toUInt32) = false :=
              beq_eq_false_iff_ne.mpr hreq
            simp only [hreq', Bool.false_eq_true, ↓reduceIte]
            have hrPos : 0 < r.toNat := by
              cases h0 : r.toNat with
              | zero => exact False.elim (hr0 (UInt32.toNat_inj.mp h0))
              | succ _ => omega
            have hmsPos : 0 < colCount (ms.map Nat.toUInt32) j' := by omega
            have hex : ∃ y ∈ ms, (((y.toUInt32 >>> j'.toUInt32) &&& 1) != 0) = true := by
              unfold colCount at hmsPos
              have hneNil : ((ms.map Nat.toUInt32).filter fun m => ((m >>> j'.toUInt32) &&& 1) != 0) ≠ [] := by
                intro heq; rw [heq] at hmsPos; simp at hmsPos
              cases hfl : ((ms.map Nat.toUInt32).filter fun m => ((m >>> j'.toUInt32) &&& 1) != 0) with
              | nil => exact False.elim (hneNil hfl)
              | cons u _ =>
                have hu : u ∈ (ms.map Nat.toUInt32).filter fun m => ((m >>> j'.toUInt32) &&& 1) != 0 := by
                  rw [hfl]; simp
                have ⟨huMem, huBit⟩ := List.mem_filter.mp hu
                obtain ⟨y, hy, rfl⟩ := List.mem_map.mp huMem
                exact ⟨y, hy, huBit⟩
            obtain ⟨y0, hy0, hbit0⟩ := hex
            obtain ⟨i0, hi0, hci0, _, hlvi0⟩ := hlv y0 hy0
            have hne0 : (lv &&& colMasks.getD j' 0) ≠ 0 := by
              intro heq
              have hbi : (lv &&& colMasks.getD j' 0).toNat.testBit i0 = true := by
                rw [UInt64.toNat_and, Nat.testBit_and, hlvi0, Bool.true_and, hcm]
                exact buildColMasks_bit cands j' i0 (by omega) hsz hi0 (by rw [hci0]; exact hbit0)
              rw [heq] at hbi; simp at hbi
            simp only [beq_eq_false_iff_ne.mpr hne0, Bool.false_eq_true, ↓reduceIte]
            exact ih (by omega) lv hlv
    exact aux 11 (Nat.le_refl 11) live hidx

-- ============================================================
-- Main dfsSmall soundness theorem
-- ============================================================

private theorem list_sum_append (a b : List Nat) : (a ++ b).sum = a.sum + b.sum := by
  induction a with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_assoc]

private theorem dfsSmall_sound (start : Nat) (cands weights : Array UInt32)
    (compatOld colMasks : Array UInt64) (oldPrev : List UInt32)
    (hsz : cands.size ≤ 64) (hwSz : weights.size = cands.size)
    (hcompat : compatOld = buildCompatOld cands oldPrev)
    (hcm : colMasks = buildColMasks cands)
    (hpairOrd : ∀ i j, (hij : i < j) → (hj : j < cands.size) →
      pairOrder (cands[i]'(by omega), weights[i]'(by omega)) (cands[j]'hj, weights[j]'(by omega)))
    (ms : List Nat) (hms8 : ms.length ≤ 8)
    (pre oldList newList : List Nat)
    (holdEq : oldPrev = oldList.reverse.map Nat.toUInt32)
    (hpreEq : pre = oldList ++ newList)
    (all : Form 11 (pre ++ ms))
    (u : Uncut (pruned start) (pre ++ ms))
    (need : Nat) (hneed : need ≤ 110)
    (colRem live : UInt64)
    (hcr : colRemOk (newList.reverse.map Nat.toUInt32 ++ oldPrev) colRem)
    (hlive : ∀ y ∈ ms, ∃ i, ∃ hi : i < cands.size,
      cands[i]'hi = y.toUInt32 ∧ weights[i]'(by omega) = (bits 11 y).toUInt32 ∧ live.toNat.testBit i = true)
    (pass : dfsSmall start cands weights compatOld colMasks oldPrev ms.length need.toUInt32 colRem live
      (newList.reverse.map Nat.toUInt32) = true) :
    (ms.map (bits 11)).sum < need := by
  induction ms generalizing newList pre need colRem live with
  | nil =>
    have nc := u pre [] rfl
    simp only [pruned, Bool.or_eq_false_iff, List.length_nil] at nc
    have hpreRev : newList.reverse.map Nat.toUInt32 ++ oldPrev = pre.reverse.map Nat.toUInt32 := by
      rw [hpreEq, holdEq, List.reverse_append, List.map_append]
    have hcutF : cut11 start (newList.reverse.map Nat.toUInt32 ++ oldPrev) 0 = false := by
      rw [hpreRev]; exact nc.1
    have hcolGe : ∀ j < 11, 8 ≤ colCount (newList.reverse.map Nat.toUInt32 ++ oldPrev) j := by
      have hcf : colFails (newList.reverse.map Nat.toUInt32 ++ oldPrev) 0 = false := by
        unfold cut11 at hcutF
        simp only [show ((0 : Nat) == 16) = false by decide, show ¬((0 : Nat) > 9) by decide,
          Bool.false_eq_true, ↓reduceIte] at hcutF
        cases h : colFails (newList.reverse.map Nat.toUInt32 ++ oldPrev) 0 with
        | false => rfl
        | true => rw [h] at hcutF; simp at hcutF
      intro j hj
      have hnot := (List.any_eq_false.mp hcf) j (List.mem_range.mpr hj)
      have hfiltEq : ((newList.reverse.map Nat.toUInt32 ++ oldPrev).filter fun m => ((m >>> j.toUInt32) &&& 1) != 0) =
          ((newList.reverse.map Nat.toUInt32 ++ oldPrev).filter fun m => m.toNat.testBit j) := by
        apply List.filter_congr
        intro m _
        exact u32_bit_iff_testBit m j (by omega)
      unfold colCount; rw [hfiltEq]
      simp only [Nat.add_zero, decide_eq_true_eq] at hnot
      omega
    have hcr0 : colRem = 0 := colRem_zero_of_done _ colRem hcr hcolGe
    unfold dfsSmall at pass
    simp only [List.length_nil, hcr0, bne_self_eq_false, Bool.or_false, hcutF] at pass
    by_cases hn0 : need = 0
    · subst hn0; simp at pass
    · simp; omega
  | cons m rest ih =>
    have dm : m < 2048 := all.domain m (by simp)
    have dom (y : Nat) (hy : y ∈ rest) : y < 2048 := all.domain y (by simp [hy])
    let d := bits 11 m
    have hd11 : d ≤ 11 := bits_le 11 m
    have ord := List.pairwise_cons.mp (List.pairwise_append.mp all.sorted).2.1
    have ord' (y : Nat) (hy : y ∈ rest) := key_le_unpack (k:=11) dm (dom y hy) (ord.1 y hy)
    have ub := maxBitsSum 11 d rest (fun y h => (ord' y h).1)
    by_cases low : d * (rest.length + 1) < need
    · simp only [List.map_cons, List.sum_cons]; rw [Nat.mul_add, Nat.mul_one] at low; omega
    have hfinalGe : ∀ j < 11, 8 ≤ colCount ((m :: rest).map Nat.toUInt32 ++ (newList.reverse.map Nat.toUInt32 ++ oldPrev)) j := by
      have nc := u (pre ++ m :: rest) [] (by simp)
      simp only [pruned, Bool.or_eq_false_iff, List.length_nil] at nc
      have hcutF := nc.1
      have hcf : colFails ((pre ++ m :: rest).reverse.map Nat.toUInt32) 0 = false := by
        unfold cut11 at hcutF
        simp only [show ((0 : Nat) == 16) = false by decide, show ¬((0 : Nat) > 9) by decide,
          Bool.false_eq_true, ↓reduceIte] at hcutF
        cases h : colFails ((pre ++ m :: rest).reverse.map Nat.toUInt32) 0 with
        | false => rfl
        | true => rw [h] at hcutF; simp at hcutF
      intro j hj
      have hnot := (List.any_eq_false.mp hcf) j (List.mem_range.mpr hj)
      have hrevEq : ((pre ++ m :: rest).reverse.map Nat.toUInt32) =
          (m :: rest).reverse.map Nat.toUInt32 ++ (newList.reverse.map Nat.toUInt32 ++ oldPrev) := by
        rw [hpreEq, holdEq, List.reverse_append, List.reverse_append, List.map_append, List.map_append]
      rw [hrevEq] at hnot
      have hfiltEq : ∀ l : List UInt32,
          (l.filter fun x => ((x >>> j.toUInt32) &&& 1) != 0) = (l.filter fun x => x.toNat.testBit j) := by
        intro l; apply List.filter_congr; intro x _; exact u32_bit_iff_testBit x j (by omega)
      have hcntEq : colCount ((m :: rest).map Nat.toUInt32 ++ (newList.reverse.map Nat.toUInt32 ++ oldPrev)) j =
          colCount ((m :: rest).reverse.map Nat.toUInt32 ++ (newList.reverse.map Nat.toUInt32 ++ oldPrev)) j := by
        have h1 : colCount ((m :: rest).reverse.map Nat.toUInt32) j = colCount ((m :: rest).map Nat.toUInt32) j := by
          rw [List.map_reverse, colCount_reverse]
        simp only [colCount_append, h1]
      rw [hcntEq]; unfold colCount; rw [hfiltEq]
      simp only [Nat.add_zero, decide_eq_true_eq] at hnot
      omega
    have hlv := applyColMasks_preserves cands weights colMasks hcm hsz hwSz (m :: rest) (rest.length + 1) rfl hms8
      (newList.reverse.map Nat.toUInt32 ++ oldPrev) colRem live hcr hfinalGe hlive
    obtain ⟨im, him, hcm_eq, hwm_eq, hlvm⟩ := hlv m (by simp)
    have hlvNe : applyColMasks colMasks (rest.length + 1).toUInt32 colRem live ≠ 0 := by
      intro heq; rw [heq, UInt64.toNat_zero, Nat.zero_testBit] at hlvm; exact Bool.noConfusion hlvm
    unfold dfsSmall at pass
    simp only [List.length_cons, beq_eq_false_iff_ne.mpr hlvNe, Bool.false_eq_true, ↓reduceIte] at pass
    have hstep := allBits64_true pass im (by omega) hlvm
    have hwGet : weights.getD im 0 = d.toUInt32 := by
      simp [Array.getD, hwSz, him, hwm_eq, d]
    have hcGet : cands.getD im 0 = m.toUInt32 := by
      simp [Array.getD, him, hcm_eq]
    have hrest7 : rest.length ≤ 7 := by simp only [List.length_cons] at hms8; omega
    have hmulNotLt : ¬(d.toUInt32 * (rest.length + 1).toUInt32 < need.toUInt32) := by
      have hdU : d.toUInt32.toNat = d := by simp [Nat.toUInt32, Nat.mod_eq_of_lt (show d < 2 ^ 32 by omega)]
      have hrU : (rest.length + 1).toUInt32.toNat = rest.length + 1 := by
        simp [Nat.toUInt32, Nat.mod_eq_of_lt (show rest.length + 1 < 2 ^ 32 by omega)]
      have hnU : need.toUInt32.toNat = need := by
        simp [Nat.toUInt32, Nat.mod_eq_of_lt (show need < 2 ^ 32 by omega)]
      have hmulU : (d.toUInt32 * (rest.length + 1).toUInt32).toNat = d * (rest.length + 1) := by
        rw [UInt32.toNat_mul, hdU, hrU, Nat.mod_eq_of_lt (show d * (rest.length + 1) < 2 ^ 32 by
          have : d * (rest.length + 1) ≤ 11 * 8 := Nat.mul_le_mul hd11 (by omega)
          omega)]
      simp only [UInt32.lt_iff_toNat_lt, hmulU, hnU]; omega
    simp only [hwGet, hcGet, hmulNotLt, ↓reduceIte] at hstep
    have hnneedEq : (if d.toUInt32 ≥ need.toUInt32 then (0 : UInt32) else need.toUInt32 - d.toUInt32) = (need - d).toUInt32 := by
      have hdU : d.toUInt32.toNat = d := by simp [Nat.toUInt32, Nat.mod_eq_of_lt (show d < 2 ^ 32 by omega)]
      have hnU : need.toUInt32.toNat = need := by simp [Nat.toUInt32, Nat.mod_eq_of_lt (show need < 2 ^ 32 by omega)]
      apply UInt32.toNat_inj.mp
      by_cases hge : d ≥ need
      · have hgeU : d.toUInt32 ≥ need.toUInt32 := by simp [UInt32.le_iff_toNat_le, hdU, hnU, hge]
        simp [hgeU, show need - d = 0 by omega]
      · have hnotGe : ¬(d.toUInt32 ≥ need.toUInt32) := by simp [UInt32.le_iff_toNat_le, hdU, hnU]; omega
        simp only [hnotGe, ↓reduceIte]
        rw [UInt32.toNat_sub_of_le _ _ (by simp [UInt32.le_iff_toNat_le, hdU, hnU]; omega), hnU, hdU]
        simp [Nat.toUInt32, Nat.mod_eq_of_lt (show need - d < 2 ^ 32 by omega)]
    rw [hnneedEq] at hstep
    have hmU : m.toUInt32.toNat = m := by simp [Nat.toUInt32, Nat.mod_eq_of_lt (show m < 2 ^ 32 by omega)]
    have hcrNext : colRemOk ((newList ++ [m]).reverse.map Nat.toUInt32 ++ oldPrev)
        (colRem - (((colRem ||| (colRem >>> 1) ||| (colRem >>> 2) ||| (colRem >>> 3)) &&& (0x1111111111111111 : UInt64)) &&& nib11.getD m.toUInt32.toNat 0)) := by
      have h1 := colRem_step (newList.reverse.map Nat.toUInt32 ++ oldPrev) colRem m.toUInt32 hcr (by omega)
      simpa [List.reverse_append, List.map_append] using h1
    have hnextLive : ∀ y ∈ rest, ∃ i, ∃ hi : i < cands.size,
        cands[i]'hi = y.toUInt32 ∧ weights[i]'(by omega) = (bits 11 y).toUInt32 ∧
        (filterByNew cands m.toUInt32
          (applyColMasks colMasks (rest.length + 1).toUInt32 colRem live &&& ((~~~(0 : UInt64)) <<< im.toUInt64) &&& compatOld.getD im 0)
          (newList.reverse.map Nat.toUInt32)).toNat.testBit i = true := by
      intro y hy
      obtain ⟨iy, hiy, hcy, hwy, hlvy⟩ := hlv y (by simp [hy])
      refine ⟨iy, hiy, hcy, hwy, ?_⟩
      -- Show im ≤ iy using hpairOrd and ord' y hy
      have himLe : im ≤ iy := by
        by_cases hgt : iy < im
        · have hp := hpairOrd iy im hgt him
          rw [hcy, hwy, hcm_eq, hwm_eq] at hp
          have hyDom := dom y hy
          have hbyU : (bits 11 y).toUInt32.toNat = bits 11 y := by
            simp [Nat.toUInt32, Nat.mod_eq_of_lt (show bits 11 y < 2 ^ 32 by have := bits_le 11 y; omega)]
          have hbmU : (bits 11 m).toUInt32.toNat = bits 11 m := by
            simp [Nat.toUInt32, Nat.mod_eq_of_lt (show bits 11 m < 2 ^ 32 by omega)]
          have hyU : y.toUInt32.toNat = y := by
            simp [Nat.toUInt32, Nat.mod_eq_of_lt (show y < 2 ^ 32 by omega)]
          unfold pairOrder at hp
          dsimp only at hp
          rw [hbyU, hbmU, hyU, hmU] at hp
          have hord := ord' y hy
          rcases hp with h1 | ⟨h1, h2⟩
          · omega
          · have := hord.2 h1; omega
        · omega
      -- Helper to prove thin32 (z &&& (x &&& m)) for any x ∈ pre
      have hsafe3 : ∀ x ∈ pre, thin32 (y.toUInt32 &&& (x.toUInt32 &&& m.toUInt32)) = true := by
        intro x hx
        have hdomX : x < 2048 := all.domain x (by simp [hx])
        have hdomY : y < 2048 := dom y hy
        obtain ⟨l, r, eq1⟩ := List.mem_iff_append.mp hx
        obtain ⟨s, v, eq2⟩ := List.mem_iff_append.mp hy
        have hsub : [x, m, y].Sublist (pre ++ m :: rest) := by
          rw [eq1, eq2]
          have h1 : [x].Sublist (l ++ x :: r) :=
            (List.nil_sublist l).append (List.Sublist.cons₂ x (List.nil_sublist r))
          have h2 : [y].Sublist (s ++ y :: v) :=
            (List.nil_sublist s).append (List.Sublist.cons₂ y (List.nil_sublist v))
          exact h1.append (h2.cons₂ m)
        have hb3 := all.safe x m y hsub
        have hcommN : y &&& (x &&& m) = x &&& m &&& y := by
          rw [Nat.and_comm y (x &&& m)]
        have hnatEq : (y.toUInt32 &&& (x.toUInt32 &&& m.toUInt32)) = (y &&& (x &&& m)).toUInt32 := by
          apply UInt32.toNat_inj.mp
          have hlt2 : y &&& (x &&& m) < 2 ^ 32 := Nat.lt_of_le_of_lt Nat.and_le_left (by omega)
          simp [UInt32.toNat_and, Nat.toUInt32, Nat.mod_eq_of_lt (show x < 2 ^ 32 by omega),
            Nat.mod_eq_of_lt (show m < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show y < 2 ^ 32 by omega),
            Nat.mod_eq_of_lt hlt2]
        rw [hnatEq]
        have hlt2 : y &&& (x &&& m) < 2048 := Nat.lt_of_le_of_lt Nat.and_le_left hdomY
        exact thin32_bits (k:=11) (by decide) hlt2 (by rw [hcommN]; exact hb3)
      apply filterByNew_bit cands m.toUInt32 _ _ iy (by omega)
      · rw [UInt64.toNat_and, UInt64.toNat_and, Nat.testBit_and, Nat.testBit_and, hlvy,
          testBit_tailMask im iy (by omega) (by omega) himLe, Bool.true_and, Bool.true_and, hcompat]
        apply buildCompatOld_bit cands oldPrev im iy hsz himLe hiy
        rw [Bool.or_eq_true]; right
        rw [List.all_eq_true]
        intro xu hxu
        rw [holdEq] at hxu
        obtain ⟨x, hxRev, rfl⟩ := List.mem_map.mp hxu
        have hxOld : x ∈ oldList := List.mem_reverse.mp hxRev
        have hxPre : x ∈ pre := by rw [hpreEq]; exact List.mem_append_left _ hxOld
        have h3 := hsafe3 x hxPre
        rw [hcm_eq, hcy]
        have hcomm : (x.toUInt32 &&& (m.toUInt32 &&& y.toUInt32)) = (y.toUInt32 &&& (x.toUInt32 &&& m.toUInt32)) := by
          apply UInt32.toNat_inj.mp
          simp only [UInt32.toNat_and]
          rw [Nat.and_comm m.toUInt32.toNat y.toUInt32.toNat, ← Nat.and_assoc, Nat.and_comm x.toUInt32.toNat y.toUInt32.toNat, Nat.and_assoc]
        rw [hcomm]; exact h3
      · intro xu hxu
        obtain ⟨x, hxRev, rfl⟩ := List.mem_map.mp hxu
        have hxNew : x ∈ newList := List.mem_reverse.mp hxRev
        have hxPre : x ∈ pre := by rw [hpreEq]; exact List.mem_append_right _ hxNew
        have hgetY : cands.getD iy 0 = y.toUInt32 := by simp [Array.getD, hiy, hcy]
        rw [hgetY]
        exact hsafe3 x hxPre
    have hrec := ih (by omega) (pre ++ [m]) (newList ++ [m])
      (by rw [hpreEq, List.append_assoc]) (by simpa using all) (by simpa using u)
      (need - d) (by omega) _ _ hcrNext hnextLive
      (by simpa [List.reverse_append, List.map_append] using hstep)
    rw [List.map_cons, List.sum_cons]
    omega

-- ============================================================
-- Main tree soundness theorem
-- ============================================================

private theorem visitSound (start s n : Nat) (ms pre : List Nat) (need hi lo : Nat)
    (hneed : need ≤ 110) (hhi : hi ≤ 11)
    (ties : UInt32) (pool : Nat)
    (all : Form 11 (pre ++ ms))
    (order : ∀ x ∈ ms, bits 11 x ≤ hi ∧ (bits 11 x = hi → lo ≤ x))
    (limit : ties.toNat < 1024)
    (align : ∀ j, j+1 < 11 → ties.toNat.testBit j = true → cols j ms = true)
    (live : ∀ y ∈ ms, pool.testBit y = true)
    (u : Uncut (pruned start) (pre ++ ms))
    (hs : ∀ a b : List Nat, a ++ b = pre ++ ms → skip s n b.length a.reverse = false)
    (pass : tree start s n ms.length need hi lo ties pre.reverse pool = true) :
    (ms.map (bits 11)).sum < need := by
  induction ms generalizing pre need hi lo ties pool with
  | nil =>
    have nc := u pre [] rfl
    simp only [pruned, Bool.or_eq_false_iff, List.length_nil] at nc
    simp only [List.length_nil, tree,nc.1,Bool.or_false,decide_eq_true_eq] at pass
    exact pass
  | cons m rest ih =>
    have nc := u pre (m::rest) rfl
    have keepShard := hs pre (m::rest) rfl
    rw [List.length_cons] at keepShard
    rw [List.length_cons] at nc
    have dm : m < 2048 := all.domain m (by simp)
    have dom (y : Nat) (h : y ∈ rest) : y < 2^11 := all.domain y (by simp [h])
    let d := bits 11 m
    have ord := List.pairwise_cons.mp (List.pairwise_append.mp all.sorted).2.1
    have ord' (y : Nat) (h : y ∈ rest) := key_le_unpack (k:=11) dm (dom y h) (ord.1 y h)
    have ub := maxBitsSum 11 d rest (fun y h => (ord' y h).1)
    by_cases low : d * (rest.length + 1) < need
    · simp only [List.map_cons,List.sum_cons]; rw [Nat.mul_add,Nat.mul_one] at low; omega
    simp only [List.length_cons, tree, nc, keepShard, Bool.false_or, ite_self, Bool.false_eq_true, ↓reduceIte] at pass
    -- Helper for the standard allDown branch (shared between the two non-SmallPool cases)
    have handleStandard : ∀ (allowed : Nat) (nextTiesVal : UInt32),
        (allowed = if ties == 0 then pool else pool &&& byTie.getD ties.toNat 0) →
        (nextTiesVal = nextTies ties m.toUInt32) →
        (allDown hi fun d' =>
          if d' * (rest.length + 1) < need then true else
          let avail := allowed &&& byWeight.getD d' 0
          let usable := if d' == hi && lo != 0 then avail &&& atLeast.getD lo 0 else avail
          schedule (rest.length + 1) (fun m' =>
            let next := shrink m' pool pre.reverse
            tree start s n rest.length (need - d') d' m' (if ties == 0 then 0 else nextTies ties m'.toUInt32) (m' :: pre.reverse) next)
            usable) = true →
        ((m :: rest).map (bits 11)).sum < need := by
      intro allowed _ hall _ hpass
      have t := allDown_true hpass d (order m (by simp)).1
      simp only [low, ↓reduceIte] at t
      obtain ⟨ha, lt, al⟩ := aligned32_of_cols (k:=11) (by decide) (m:=m) dm limit align
      have w : (byWeight.getD d 0).testBit m = true :=
        tabGet (fun d m => (pop32 m.toUInt32).toNat == d) 12 d m
          (Nat.lt_succ_of_le (bits_le 11 m)) dm (beq_iff_eq.mpr (pop32_bits (by decide) dm))
      have a : (byTie.getD ties.toNat 0).testBit m = true :=
        tabGet (fun j m => aligned32 j.toUInt32 m.toUInt32) 1024 _ m limit dm (by simpa using ha)
      have step := scheduled _ _ _ m t (by
        have mb := live m (by simp)
        have lb (eq : d = hi) : (atLeast.getD lo 0).testBit m = true := by
          have le := (order m (by simp)).2 eq
          exact tabGet (fun j m => decide (j ≤ m)) 2048 lo m (by omega) dm (decide_eq_true le)
        rw [hall]
        split
        · rename_i h
          have e : d = hi := by simpa using (Bool.and_eq_true _ _ |>.mp h).1
          simp only [Nat.testBit_and, lb e, w, Bool.and_true]
          split <;> simp only [Nat.testBit_and, mb, a, Bool.and_true]
        · simp only [Nat.testBit_and, w, Bool.and_true]
          split <;> simp only [Nat.testBit_and, mb, a, Bool.and_true])
      have next : ∀ y ∈ rest, (shrink m pool pre.reverse).testBit y = true := by
        intro y hy
        apply keep m pool y _ (live y (by simp [hy])) (dom y hy) dm
        intro x hx
        obtain ⟨l, r, eq⟩ := List.mem_iff_append.mp (List.mem_reverse.mp hx)
        obtain ⟨s', v, eq2⟩ := List.mem_iff_append.mp hy
        rw [Nat.and_comm y]
        apply all.safe x m y
        rw [eq, eq2]
        have h1 : [x].Sublist (l ++ x :: r) :=
          (List.nil_sublist l).append (List.Sublist.cons₂ x (List.nil_sublist r))
        have h2 : [y].Sublist (s' ++ y :: v) :=
          (List.nil_sublist s').append (List.Sublist.cons₂ y (List.nil_sublist v))
        exact h1.append (h2.cons₂ m)
      have hntEq : (if ties == 0 then (0 : UInt32) else nextTies ties m.toUInt32) = nextTies ties m.toUInt32 := by
        split
        · rename_i ht0
          have : ties = 0 := beq_iff_eq.mp ht0
          subst this; simp [nextTies]
        · rfl
      rw [hntEq] at step
      have recstep := ih (pre ++ [m]) (need - d) d m (by omega) (bits_le 11 m) _ _ (by simpa using all)
        (fun y hy => ⟨(ord' y hy).1, (ord' y hy).2⟩) lt al next
        (by simpa using u) (by simpa using hs) (by simpa using step)
      rw [List.map_cons, List.sum_cons]
      omega
    -- Now split on the SmallPool condition in `tree`
    let minRow := if need > hi * rest.length then need - hi * rest.length else 0
    by_cases hsp : (rest.length + 1 ≤ 8 && ties == 0 && minRow ≥ 4) = true
    · simp only [minRow] at hsp
      simp only [hsp, ↓reduceIte] at pass
      have hsp1 := Bool.and_eq_true _ _ |>.mp hsp
      have hsp2 := Bool.and_eq_true _ _ |>.mp hsp1.1
      have hrem8 : rest.length + 1 ≤ 8 := of_decide_eq_true hsp2.1
      have hties0 : ties = 0 := beq_iff_eq.mp hsp2.2
      let pairs := extractCandsList pool minRow hi lo hi
      by_cases hlen64 : pairs.length ≤ 64
      · simp only [pairs, minRow] at hlen64
        simp only [hlen64, ↓reduceIte] at pass
        by_cases hsumLt : ((m :: rest).map (bits 11)).sum < need
        · exact hsumLt
        · -- Every y ∈ m :: rest has minRow ≤ bits 11 y ≤ hi, so it is in pairs!
          have hmemPairs : ∀ y ∈ m :: rest, (y.toUInt32, (bits 11 y).toUInt32) ∈ pairs := by
            intro y hy
            have hyDom : y < 2048 := all.domain y (by simp [hy])
            have hyOrd := order y hy
            have hyMin : minRow ≤ bits 11 y := by
              obtain ⟨a, b, hab⟩ := List.mem_iff_append.mp hy
              have hlenEq : a.length + b.length = rest.length := by
                have := congrArg List.length hab
                simp only [List.length_cons, List.length_append] at this; omega
              have hsumA : (a.map (bits 11)).sum ≤ a.length * hi := by
                have := maxBitsSum 11 hi a (fun z hz => (order z (by rw [hab]; simp [hz])).1)
                rw [Nat.mul_comm]; exact this
              have hsumB : (b.map (bits 11)).sum ≤ b.length * hi := by
                have := maxBitsSum 11 hi b (fun z hz => (order z (by rw [hab]; simp [hz])).1)
                rw [Nat.mul_comm]; exact this
              have hsumSplit : ((m :: rest).map (bits 11)).sum = (a.map (bits 11)).sum + bits 11 y + (b.map (bits 11)).sum := by
                rw [hab, List.map_append, List.map_cons, list_sum_append, List.sum_cons]; omega
              have hmulAdd : a.length * hi + b.length * hi = rest.length * hi := by
                rw [← Nat.add_mul, hlenEq]
              have hcomm : hi * rest.length = rest.length * hi := Nat.mul_comm _ _
              dsimp only [minRow]
              split <;> omega
            exact extractCandsList_complete pool minRow hi lo hi y hhi (Nat.le_refl hi) hyDom
              (live y hy) hyMin hyOrd.1 hyOrd.2
          have hnotEmpty : pairs.isEmpty = false := by
            have hmIn := hmemPairs m (by simp)
            cases hp : pairs with
            | nil => rw [hp] at hmIn; simp at hmIn
            | cons _ _ => rfl
          have hlen64' : pairs.length ≤ 64 := hlen64
          simp only [pairs, minRow] at hnotEmpty
          simp only [hnotEmpty, Bool.false_eq_true, ↓reduceIte] at pass
          let cands := (pairs.map Prod.fst).toArray
          let weights := (pairs.map Prod.snd).toArray
          have hcSz : cands.size = pairs.length := by simp [cands]
          have hwSz : weights.size = cands.size := by simp [cands, weights]
          have hsz64 : cands.size ≤ 64 := by rw [hcSz]; exact hlen64'
          have ⟨_, hpw⟩ := extractCandsList_props pool minRow hi lo hi hhi (Nat.le_refl hi)
          have hpairOrd : ∀ i j, (hij : i < j) → (hj : j < cands.size) →
              pairOrder (cands[i]'(by omega), weights[i]'(by omega)) (cands[j]'hj, weights[j]'(by omega)) := by
            intro i j hij hj
            have hiP : i < pairs.length := by rw [← hcSz]; omega
            have hjP : j < pairs.length := by rw [← hcSz]; omega
            have hpGet : ∀ k (hk : k < pairs.length), (cands[k]'(by rw [hcSz]; exact hk), weights[k]'(by rw [hwSz, hcSz]; exact hk)) = pairs[k]'hk := by
              intro k hk
              simp [cands, weights]
            rw [hpGet i hiP, hpGet j hjP]
            exact List.pairwise_iff_getElem.mp hpw i j hiP hjP hij
          have hlive0 : ∀ y ∈ m :: rest, ∃ i, ∃ hi' : i < cands.size,
              cands[i]'hi' = y.toUInt32 ∧ weights[i]'(by omega) = (bits 11 y).toUInt32 ∧
              (if cands.size == 64 then ~~~(0 : UInt64) else ((1 : UInt64) <<< cands.size.toUInt64) - 1).toNat.testBit i = true := by
            intro y hy
            obtain ⟨i, hi', hget⟩ := List.mem_iff_getElem.mp (hmemPairs y hy)
            refine ⟨i, by rw [hcSz]; exact hi', ?_, ?_, ?_⟩
            · simp [cands, hget]
            · simp [weights, hget]
            · exact testBit_live0 cands.size i hsz64 (by rw [hcSz]; exact hi')
          exact dfsSmall_sound start cands weights (buildCompatOld cands (pre.reverse.map Nat.toUInt32))
            (buildColMasks cands) (pre.reverse.map Nat.toUInt32) hsz64 hwSz rfl rfl hpairOrd
            (m :: rest) (by simpa using hrem8) pre pre [] rfl (by simp) all u need hneed
            (initColRem (pre.reverse.map Nat.toUInt32)) _
            (by simpa using initColRem_ok (pre.reverse.map Nat.toUInt32)) hlive0 pass
      · simp only [pairs, minRow] at hlen64
        simp only [hlen64, ↓reduceIte] at pass
        apply handleStandard pool 0 (by simp [hties0]) (by simp [hties0, nextTies])
        have hEq : (fun d' =>
          if d' * (rest.length + 1) < need then true else
          let avail := pool &&& byWeight.getD d' 0
          let usable := if d' == hi && lo != 0 then avail &&& atLeast.getD lo 0 else avail
          schedule (rest.length + 1) (fun m' =>
            let next := shrink m' pool pre.reverse
            tree start s n rest.length (need - d') d' m' (if ties == 0 then 0 else nextTies ties m'.toUInt32) (m' :: pre.reverse) next)
            usable) = (fun d' =>
          if d' * (rest.length + 1) < need then true else
          let avail := pool &&& byWeight.getD d' 0
          let usable := if d' == hi && lo != 0 then avail &&& atLeast.getD lo 0 else avail
          schedule (rest.length + 1) (fun m' =>
            let next := shrink m' pool pre.reverse
            tree start s n rest.length (need - d') d' m' 0 (m' :: pre.reverse) next)
            usable) := by
          funext d'; simp only [hties0, beq_self_eq_true, ↓reduceIte]
        rw [hEq]; exact pass
    · simp only [minRow] at hsp
      simp only [hsp, Bool.false_eq_true, ↓reduceIte] at pass
      apply handleStandard (if ties == 0 then pool else pool &&& byTie.getD ties.toNat 0) (nextTies ties m.toUInt32) rfl rfl
      have hnt : ∀ m', (if ties == 0 then (0 : UInt32) else nextTies ties m') = nextTies ties m' := by
        intro m'; split
        · rename_i ht0; have : ties = 0 := beq_iff_eq.mp ht0; subst this; simp [nextTies]
        · rfl
      have hEq : (fun d' =>
        if d' * (rest.length + 1) < need then true else
        let avail := (if ties == 0 then pool else pool &&& byTie.getD ties.toNat 0) &&& byWeight.getD d' 0
        let usable := if d' == hi && lo != 0 then avail &&& atLeast.getD lo 0 else avail
        schedule (rest.length + 1) (fun m' =>
          let next := shrink m' pool pre.reverse
          tree start s n rest.length (need - d') d' m' (if ties == 0 then 0 else nextTies ties m'.toUInt32) (m' :: pre.reverse) next)
          usable) = (fun d' =>
        if d' * (rest.length + 1) < need then true else
        let avail := (if ties == 0 then pool else pool &&& byTie.getD ties.toNat 0) &&& byWeight.getD d' 0
        let usable := if d' == hi && lo != 0 then avail &&& atLeast.getD lo 0 else avail
        schedule (rest.length + 1) (fun m' =>
          let next := shrink m' pool pre.reverse
          tree start s n rest.length (need - d') d' m' (nextTies ties m'.toUInt32) (m' :: pre.reverse) next)
          usable) := by
        funext d'; simp only [hnt]
      rw [hEq]; exact pass


theorem pooled_sound {d : Nat} (pass : pooled d = true)
    {ms : List Nat} (form : Form 11 ms) (len : ms.length = 17)
    (u : Uncut (pruned d) ms) : (ms.map (bits 11)).sum < 110 := by
  apply visitSound d 0 1 ms [] 110 11 0 (Nat.le_refl 110) (Nat.le_refl 11) (initTies 11) ((1 <<< 2048)-1) form
    (fun m _ => ⟨bits_le _ _,fun _ => Nat.zero_le _⟩) (by decide)
    (fun j hj _ => form.aligned j hj) _ u (by simp [skip]) (by rw [len]; exact pass)
  intro m hm
  have lt : m < 2048 := form.domain m hm
  rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow_sub_one]
  exact decide_eq_true lt


theorem shards_sound {d n : Nat} (hn : 0 < n)
    (pass : ∀ s < n, shard d s n = true)
    {ms : List Nat} (form : Form 11 ms) (len : ms.length = 17)
    (u : Uncut (pruned d) ms) : (ms.map (bits 11)).sum < 110 := by
  let s := bucket n (ms.take 6).reverse
  have lt : s < n := Nat.mod_lt _ hn
  apply visitSound d s n ms [] 110 11 0 (Nat.le_refl 110) (Nat.le_refl 11) (initTies 11) ((1 <<< 2048)-1) form
    (fun m _ => ⟨bits_le _ _,fun _ => Nat.zero_le _⟩) (by decide)
    (fun j hj _ => form.aligned j hj) _ u _ (by rw [len]; exact pass s lt)
  · intro m hm
    have bound : m < 2048 := form.domain m hm
    rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow_sub_one]
    exact decide_eq_true bound
  · intro a b e
    simp only [List.nil_append] at e
    by_cases h : b.length = 11
    · have := congrArg List.length e
      rw [List.length_append,len] at this
      have t : ms.take 6 = a := by
        rw [← e,show 6 = a.length by omega,List.take_left]
      simp [skip,s,t]
    · simp [skip,h]
end Z18Eq196.RectSearch
