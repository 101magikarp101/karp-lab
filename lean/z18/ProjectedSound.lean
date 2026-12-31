import Projected
import Fast10Sound

namespace Z18Eq196.Fast10Sound
open Fast10

private theorem projectColumn (ms : List Nat) (j : Nat) (hj : j < 10) :
    Pack.column ((project ms).toList.map UInt32.toNat) j = Pack.column ms j := by
  have bit (x : Nat) : ((x % 1024).toUInt32.toNat >>> j) &&& 1 = (x >>> j) &&& 1 := by
    have t : (x % 1024).toUInt32.toNat = x % 1024 := Nat.mod_eq_of_lt (by omega)
    rw [t, show 1024 = 2^10 by decide]
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero => simp; rw [show 1024 = 2^10 by decide, Nat.testBit_mod_two_pow]; simp [hj]
    | succ n => simp [Nat.testBit_succ]
  induction ms with
  | nil => rfl
  | cons x xs ih =>
    simp only [Pack.column, project, List.toList_toArray, List.map_cons, List.foldr_cons] at *
    rw [bit, ih]

private theorem tripleSub (ms : List Nat) :
    (Pack.rules ((project ms).toList.map UInt32.toNat) 10).three ⊆ (Pack.rules ms 11).three := by
  have e : (List.range 10).map (Pack.column ((project ms).toList.map UInt32.toNat)) =
      (List.range 10).map (Pack.column ms) :=
    List.map_congr_left (fun j hj => projectColumn ms j (List.mem_range.mp hj))
  have p (l : List Nat) (x : Nat) : Pack.pairs l ⊆ Pack.pairs (l ++ [x]) := by
    induction l with
    | nil => simp [Pack.pairs]
    | cons a l ih =>
      intro t ht
      simp only [List.cons_append, Pack.pairs, List.map_append, List.mem_append] at ht ⊢
      exact ht.elim (fun h => .inl (.inl h)) (fun h => .inr (ih h))
  have tr (l : List Nat) (x : Nat) : Pack.triples l ⊆ Pack.triples (l ++ [x]) := by
    induction l with
    | nil => simp [Pack.triples]
    | cons a l ih =>
      intro t ht
      simp only [List.cons_append, Pack.triples, List.mem_append, List.mem_map] at ht ⊢
      rcases ht with ⟨u, hu, rfl⟩ | h
      · exact .inl ⟨u, p l x hu, rfl⟩
      · exact .inr (ih h)
  simp only [Pack.rules, e, show List.range 11 = List.range 10 ++ [10] from List.range_succ,
    List.map_append, List.map_cons, List.map_nil]
  exact tr _ _

/-! ### Bit-level helpers for 18-bit UInt32 masks -/

private theorem pop32_u32 (x : UInt32) (hx : x.toNat < 262144) :
    (pop32 x).toNat = Pack.size x.toNat := by
  have h1 : x = x.toNat.toUInt32 := by
    apply UInt32.toNat_inj.mp; simp [Nat.toUInt32]
  have h2 : pop32 x = pop32 x.toNat.toUInt32 := congrArg pop32 h1
  rw [h2, pop32_eq_pack]
  exact Pack.pop32_eq x.toNat hx

private theorem u32_not_testBit (a : UInt32) (i : Nat) :
    (~~~a).toNat.testBit i = (decide (i < 32) && !(a.toNat.testBit i)) := by
  change (~~~a).toBitVec.getLsbD i = (decide (i < 32) && !(a.toBitVec.getLsbD i))
  rw [UInt32.toBitVec_not, BitVec.getLsbD_not]

private theorem u32_testBit_ge32 (a : UInt32) (i : Nat) (hi : ¬ i < 32) :
    a.toNat.testBit i = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a.toNat_lt (Nat.pow_le_pow_right (by omega) (by omega)))

private theorem bits_zero (n : Nat) : Pack.bits n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [Pack.bits, ih]

private theorem bits_le_n (n x : Nat) : Pack.bits n x ≤ n := by
  induction n generalizing x with
  | zero => simp [Pack.bits]
  | succ k ih =>
    simp only [Pack.bits]
    have h1 : x &&& 1 ≤ 1 := by rw [Nat.and_one_is_mod]; omega
    have h2 := ih (x >>> 1)
    omega

private theorem nat_add_eq_or_of_and_zero (a b : Nat) (h : a &&& b = 0) :
    a + b = a ||| b := by
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
    by_cases ha0 : a = 0
    · subst ha0; simp
    · have haDivLt : a / 2 < a := Nat.div_lt_self (by omega) (by omega)
      have h0 : (a &&& b) % 2 = 0 := by rw [h]
      have hmod0 : (a % 2) &&& (b % 2) = 0 := by
        have := congrArg (fun z => z.testBit 0) h
        simp only [Nat.testBit_and, Nat.testBit_zero, Nat.zero_testBit] at this
        have ha2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
        have hb2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
        rcases ha2 with ha2 | ha2 <;> rcases hb2 with hb2 | hb2 <;> simp [ha2, hb2] at this ⊢
      have hdivAnd : (a / 2) &&& (b / 2) = 0 := by
        apply Nat.eq_of_testBit_eq; intro i
        have := congrArg (fun z => z.testBit (i + 1)) h
        simp only [Nat.testBit_and, Nat.zero_testBit] at this ⊢
        simpa [Nat.testBit_succ] using this
      have hrec := ih (a / 2) haDivLt (b / 2) hdivAnd
      have horDiv : (a ||| b) / 2 = (a / 2) ||| (b / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [← Nat.testBit_succ, Nat.testBit_or, Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ]
      have horMod : (a ||| b) % 2 = a % 2 + b % 2 := by
        have htb := Nat.testBit_or a b 0
        simp only [Nat.testBit_zero] at htb
        have ha2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
        have hb2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
        have hab2 : (a ||| b) % 2 = 0 ∨ (a ||| b) % 2 = 1 := by omega
        rcases ha2 with ha2 | ha2 <;> rcases hb2 with hb2 | hb2 <;> rcases hab2 with hab2 | hab2 <;>
          simp [ha2, hb2, hab2] at hmod0 htb ⊢
      have h1 := Nat.div_add_mod a 2
      have h2 := Nat.div_add_mod b 2
      have h3 := Nat.div_add_mod (a ||| b) 2
      omega

private theorem bits_disj_or (n a b : Nat) (hdisj : a &&& b = 0) :
    Pack.bits n (a ||| b) = Pack.bits n a + Pack.bits n b := by
  induction n generalizing a b with
  | zero => rfl
  | succ k ih =>
    have hlow : (a &&& 1) + (b &&& 1) = ((a ||| b) &&& 1) := by
      have htb0 := congrArg (fun z => z.testBit 0) hdisj
      have htbOr := Nat.testBit_or a b 0
      simp only [Nat.testBit_and, Nat.testBit_zero, Nat.zero_testBit] at htb0 htbOr
      rw [Nat.and_one_is_mod, Nat.and_one_is_mod, Nat.and_one_is_mod]
      have ha2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
      have hb2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
      have hab2 : (a ||| b) % 2 = 0 ∨ (a ||| b) % 2 = 1 := by omega
      rcases ha2 with ha2 | ha2 <;> rcases hb2 with hb2 | hb2 <;> rcases hab2 with hab2 | hab2 <;>
        simp [ha2, hb2, hab2] at htb0 htbOr ⊢
    have hhi : (a >>> 1) &&& (b >>> 1) = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.zero_testBit]
      have := congrArg (fun z => z.testBit (1 + i)) hdisj
      simpa [Nat.testBit_and] using this
    have hsh : (a ||| b) >>> 1 = (a >>> 1) ||| (b >>> 1) := by
      apply Nat.eq_of_testBit_eq; intro i
      simp [Nat.testBit_shiftRight, Nat.testBit_or]
    simp only [Pack.bits, hsh, ih _ _ hhi]
    omega

private theorem bits_sub_eq (n a b : Nat) (hsub : a &&& b = a) :
    Pack.bits n b = Pack.bits n a + Pack.bits n (b - a) := by
  have hle : a ≤ b := by
    have := Nat.and_le_right (n := a) (m := b); omega
  have hdisjX : a &&& (b ^^^ a) = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    have hi := congrArg (fun z => z.testBit i) hsub
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at hi ⊢
    cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp [ha, hb] at hi ⊢
  have horX : a ||| (b ^^^ a) = b := by
    apply Nat.eq_of_testBit_eq; intro i
    have hi := congrArg (fun z => z.testBit i) hsub
    simp only [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and] at hi ⊢
    cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp [ha, hb] at hi ⊢
  have hxor : b ^^^ a = b - a := by
    have hadd := nat_add_eq_or_of_and_zero a (b ^^^ a) hdisjX
    rw [horX] at hadd; omega
  rw [← hxor]
  have h := bits_disj_or n a (b ^^^ a) hdisjX
  rw [horX] at h; exact h

private theorem bits_eq_zero_of_lt (n x : Nat) (hx : x < 2 ^ n) (h0 : Pack.bits n x = 0) : x = 0 := by
  induction n generalizing x with
  | zero => omega
  | succ k ih =>
    simp only [Pack.bits] at h0
    have h1 : x &&& 1 = 0 := by omega
    have h2 : Pack.bits k (x >>> 1) = 0 := by omega
    have hlt : x >>> 1 < 2 ^ k := by
      rw [Nat.shiftRight_eq_div_pow, Nat.pow_one]
      have : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
      omega
    have hdiv0 := ih (x >>> 1) hlt h2
    rw [Nat.shiftRight_eq_div_pow, Nat.pow_one] at hdiv0
    rw [Nat.and_one_is_mod] at h1
    omega

private theorem u32_and_not_eq_sub (a b : UInt32) (hsub : (a &&& b) = a) :
    (b &&& (~~~a)).toNat = b.toNat - a.toNat := by
  have hsubN : a.toNat &&& b.toNat = a.toNat := by
    have := congrArg UInt32.toNat hsub; simpa [UInt32.toNat_and] using this
  have hle : a.toNat ≤ b.toNat := by
    have := Nat.and_le_right (n := a.toNat) (m := b.toNat); omega
  have hdisj : a.toNat &&& (b &&& (~~~a)).toNat = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, UInt32.toNat_and, Nat.zero_testBit, u32_not_testBit]
    by_cases hi : i < 32
    · cases a.toNat.testBit i <;> simp [hi]
    · simp [u32_testBit_ge32 a i hi]
  have hor : a.toNat ||| (b &&& (~~~a)).toNat = b.toNat := by
    apply Nat.eq_of_testBit_eq; intro i
    have hbi := congrArg (fun z => z.testBit i) hsubN
    simp only [Nat.testBit_or, UInt32.toNat_and, Nat.testBit_and, u32_not_testBit] at hbi ⊢
    by_cases hi : i < 32
    · cases ha : a.toNat.testBit i <;> cases hb : b.toNat.testBit i <;> simp [hi, ha, hb] at hbi ⊢
    · simp [u32_testBit_ge32 a i hi, u32_testBit_ge32 b i hi]
  have hadd := nat_add_eq_or_of_and_zero a.toNat (b &&& (~~~a)).toNat hdisj
  rw [hor] at hadd; omega

private theorem nat_and_pred_lsb (x : Nat) (hx : 0 < x) :
    ∃ b, x.testBit b = true ∧ (x &&& (x - 1)) = x - 2 ^ b ∧ (x ^^^ (x &&& (x - 1))) = 2 ^ b := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases hodd : x % 2 = 1
    · refine ⟨0, by rw [Nat.testBit_zero]; simp [hodd], ?_, ?_⟩
      · apply Nat.eq_of_testBit_eq; intro i
        cases i with
        | zero => simp [Nat.testBit_and, Nat.testBit_zero]; omega
        | succ k =>
          rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ]
          have : (x - 1) / 2 = x / 2 := by omega
          rw [this, Bool.and_self]
      · apply Nat.eq_of_testBit_eq; intro i
        cases i with
        | zero => simp [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_zero]; omega
        | succ k =>
          rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_two_pow]
          have : (x - 1) / 2 = x / 2 := by omega
          rw [this, Bool.and_self, Bool.xor_self]; simp
    · have hdivPos : 0 < x / 2 := by omega
      have hdivLt : x / 2 < x := Nat.div_lt_self hx (by omega)
      obtain ⟨b, hbit, hand, hxor⟩ := ih (x / 2) hdivLt hdivPos
      refine ⟨b + 1, by rw [Nat.testBit_succ]; exact hbit, ?_, ?_⟩
      · apply Nat.eq_of_testBit_eq; intro i
        cases i with
        | zero =>
          simp only [Nat.testBit_and, Nat.testBit_zero]
          have h2 : 2 ^ (b + 1) % 2 = 0 := by rw [Nat.pow_succ]; omega
          have hsub : (x - 2 ^ (b + 1)) % 2 = 0 := by
            have hge : 2 ^ b ≤ x / 2 := Nat.ge_two_pow_of_testBit hbit
            have : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [Nat.pow_succ, Nat.mul_comm]
            omega
          simp [hodd, hsub]
        | succ k =>
          rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
          have h1 : (x - 1) / 2 = x / 2 - 1 := by omega
          have h2 : (x - 2 ^ (b + 1)) / 2 = x / 2 - 2 ^ b := by
            have hge : 2 ^ b ≤ x / 2 := Nat.ge_two_pow_of_testBit hbit
            have : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [Nat.pow_succ, Nat.mul_comm]
            omega
          rw [h1, h2, ← Nat.testBit_and, hand]
      · apply Nat.eq_of_testBit_eq; intro i
        cases i with
        | zero =>
          simp only [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_zero, Nat.testBit_two_pow]
          simp [hodd]
        | succ k =>
          rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
          have h1 : (x - 1) / 2 = x / 2 - 1 := by omega
          rw [h1, ← Nat.testBit_and, ← Nat.testBit_xor, hxor, Nat.testBit_two_pow]
          have hpowDiv : 2 ^ (b + 1) / 2 = 2 ^ b := by rw [Nat.pow_succ]; omega
          rw [hpowDiv, Nat.testBit_two_pow]

private theorem bits_two_pow (n j : Nat) (hj : j < n) : Pack.bits n (2 ^ j) = 1 := by
  induction n generalizing j with
  | zero => omega
  | succ k ih =>
    cases j with
    | zero => simp [Pack.bits, bits_zero]
    | succ j' =>
      simp only [Pack.bits, Nat.pow_succ, Nat.mul_comm _ 2]
      have h1 : (2 * 2 ^ j') &&& 1 = 0 := by rw [Nat.and_one_is_mod]; omega
      have h2 : (2 * 2 ^ j') >>> 1 = 2 ^ j' := by rw [Nat.shiftRight_eq_div_pow, Nat.pow_one]; omega
      rw [h1, h2, ih j' (by omega)]

private theorem u32_lsb_props (f : UInt32) (hne : f ≠ 0) (hf : f.toNat < 262144) :
    let f' := f &&& (f - 1)
    let lsb := f ^^^ f'
    (f' &&& lsb) = 0 ∧ (f' ||| lsb) = f ∧
    f'.toNat < 262144 ∧ lsb.toNat < 262144 ∧
    Pack.size lsb.toNat = 1 ∧ Pack.size f'.toNat + 1 = Pack.size f.toNat ∧
    (∃ b < 18, lsb.toNat = 2 ^ b ∧ f.toNat.testBit b = true) := by
  have hpos : 0 < f.toNat := by
    cases h0 : f.toNat with
    | zero => exact False.elim (hne (UInt32.toNat_inj.mp h0))
    | succ _ => omega
  obtain ⟨b, hfb, hand, hxor⟩ := nat_and_pred_lsb f.toNat hpos
  have hb18 : b < 18 := by
    have hpow : 2 ^ b ≤ f.toNat := Nat.ge_two_pow_of_testBit hfb
    apply Classical.byContradiction
    intro hge
    have hle : 18 ≤ b := Nat.le_of_not_lt hge
    have : 2 ^ 18 ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hle
    omega
  have hsub : (f - 1).toNat = f.toNat - 1 :=
    UInt32.toNat_sub_of_le f 1 (by rw [UInt32.le_iff_toNat_le]; simp; omega)
  have hf'eq : (f &&& (f - 1)).toNat = f.toNat - 2 ^ b := by
    rw [UInt32.toNat_and, hsub, hand]
  have hlsbEq : (f ^^^ (f &&& (f - 1))).toNat = 2 ^ b := by
    rw [UInt32.toNat_xor, UInt32.toNat_and, hsub, hxor]
  have hdisj : (f &&& (f - 1)) &&& (f ^^^ (f &&& (f - 1))) = 0 := by
    apply UInt32.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro k
    simp only [UInt32.toNat_and, UInt32.toNat_xor, Nat.testBit_and, Nat.testBit_xor, UInt32.toNat_zero, Nat.zero_testBit]
    cases f.toNat.testBit k <;> cases (f - 1).toNat.testBit k <;> rfl
  have hor : (f &&& (f - 1)) ||| (f ^^^ (f &&& (f - 1))) = f := by
    apply UInt32.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro k
    simp only [UInt32.toNat_or, UInt32.toNat_xor, UInt32.toNat_and, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and]
    cases f.toNat.testBit k <;> cases (f - 1).toNat.testBit k <;> rfl
  have hsz1 : Pack.size (f ^^^ (f &&& (f - 1))).toNat = 1 := by
    rw [hlsbEq]; exact bits_two_pow 18 b hb18
  have hszAdd : Pack.size (f &&& (f - 1)).toNat + 1 = Pack.size f.toNat := by
    have hdisjN : (f &&& (f - 1)).toNat &&& (f ^^^ (f &&& (f - 1))).toNat = 0 := by
      have := congrArg UInt32.toNat hdisj; simpa [UInt32.toNat_and] using this
    have horN : (f &&& (f - 1)).toNat ||| (f ^^^ (f &&& (f - 1))).toNat = f.toNat := by
      have := congrArg UInt32.toNat hor; simpa [UInt32.toNat_or] using this
    have h1 := bits_disj_or 18 (f &&& (f - 1)).toNat (f ^^^ (f &&& (f - 1))).toNat hdisjN
    rw [horN] at h1
    change Pack.size f.toNat = Pack.size (f &&& (f - 1)).toNat + Pack.size (f ^^^ (f &&& (f - 1))).toNat at h1
    rw [hsz1] at h1; omega
  have hpowLt : 2 ^ b < 262144 := Nat.pow_lt_pow_right (by omega) hb18
  refine ⟨hdisj, hor, by omega, by omega, hsz1, hszAdd, ⟨b, hb18, hlsbEq, hfb⟩⟩

private theorem thin32_iff_size_le3 (x : UInt32) (hx : x.toNat < 262144) :
    thin32 x = true ↔ Pack.size x.toNat ≤ 3 := by
  constructor
  · intro h
    by_cases h0 : x = 0
    · subst h0; simp [Pack.size, bits_zero]
    · have p1 := u32_lsb_props x h0 hx
      by_cases h1 : clear32 x = 0
      · have hsz0 : Pack.size (clear32 x).toNat = 0 := by rw [h1]; simp [Pack.size, bits_zero]
        have hp1 := p1.2.2.2.2.2.1; change Pack.size (clear32 x).toNat + 1 = Pack.size x.toNat at hp1; omega
      · have p2 := u32_lsb_props (clear32 x) h1 p1.2.2.1
        by_cases h2 : clear32 (clear32 x) = 0
        · have hsz0 : Pack.size (clear32 (clear32 x)).toNat = 0 := by rw [h2]; simp [Pack.size, bits_zero]
          have hp1 := p1.2.2.2.2.2.1; have hp2 := p2.2.2.2.2.2.1
          change Pack.size (clear32 x).toNat + 1 = Pack.size x.toNat at hp1
          change Pack.size (clear32 (clear32 x)).toNat + 1 = Pack.size (clear32 x).toNat at hp2
          omega
        · have p3 := u32_lsb_props (clear32 (clear32 x)) h2 p2.2.2.1
          have h3 : clear32 (clear32 (clear32 x)) = 0 := beq_iff_eq.mp h
          have hsz0 : Pack.size (clear32 (clear32 (clear32 x))).toNat = 0 := by rw [h3]; simp [Pack.size, bits_zero]
          have hp1 := p1.2.2.2.2.2.1; have hp2 := p2.2.2.2.2.2.1; have hp3 := p3.2.2.2.2.2.1
          change Pack.size (clear32 x).toNat + 1 = Pack.size x.toNat at hp1
          change Pack.size (clear32 (clear32 x)).toNat + 1 = Pack.size (clear32 x).toNat at hp2
          change Pack.size (clear32 (clear32 (clear32 x))).toNat + 1 = Pack.size (clear32 (clear32 x)).toNat at hp3
          omega
  · intro hle
    have h1 : x = x.toNat.toUInt32 := by apply UInt32.toNat_inj.mp; simp [Nat.toUInt32]
    have h2 : thin32 x = thin32 x.toNat.toUInt32 := congrArg thin32 h1
    rw [h2, thin32_eq_pack]
    exact Pack.thin32_correct x.toNat hx hle

/-! ### Completeness of `emitSubsets` and `collectHit` -/

private theorem emitSubsets_go_mem_acc (minSz : UInt32) (n : Nat) (f s sz : UInt32) (a : Array UInt32)
    (x : UInt32) (hle : f.toNat ≤ n) (hx : x ∈ a.toList) :
    x ∈ (emitSubsets.go minSz f s sz a).toList := by
  induction n generalizing f s sz a with
  | zero =>
    have hf0 : f = 0 := UInt32.toNat_inj.mp (by change f.toNat = 0; omega)
    rw [emitSubsets.go]; simp only [hf0, beq_self_eq_true, ↓reduceDIte]
    split <;> simp [hx]
  | succ k ih =>
    rw [emitSubsets.go]
    by_cases hf0 : f == 0
    · simp only [hf0, ↓reduceDIte]; split <;> simp [hx]
    · simp only [hf0, Bool.false_eq_true, ↓reduceDIte]
      split
      · exact hx
      · have hne : f ≠ 0 := by simpa using hf0
        have hpos : 0 < f.toNat := by cases h0 : f.toNat with | zero => exact False.elim (hne (UInt32.toNat_inj.mp h0)) | succ _ => omega
        have hsub : (f - 1).toNat = f.toNat - 1 := UInt32.toNat_sub_of_le f 1 (by rw [UInt32.le_iff_toNat_le]; change 1 ≤ f.toNat; omega)
        have hlt : (f &&& (f - 1)).toNat ≤ k := by rw [UInt32.toNat_and, hsub]; have := Nat.and_le_right (n := f.toNat) (m := f.toNat - 1); omega
        exact ih _ _ _ _ hlt (ih _ _ _ _ hlt hx)

private theorem emitSubsets_mem_acc (cur locked minSz : UInt32) (acc : Array UInt32) (x : UInt32)
    (hx : x ∈ acc.toList) : x ∈ (emitSubsets cur locked minSz acc).toList :=
  emitSubsets_go_mem_acc minSz _ _ _ _ acc x (Nat.le_refl _) hx

private theorem emitSubsets_complete (cur locked minSz : UInt32) (acc : Array UInt32) (m : UInt32)
    (hcur : cur.toNat < 262144) (hlock : (locked &&& m) = locked) (hsub : (m &&& cur) = m)
    (hsz : minSz.toNat ≤ Pack.size m.toNat) :
    m ∈ (emitSubsets cur locked minSz acc).toList := by
  have hmLt : m.toNat < 262144 := by
    have := congrArg UInt32.toNat hsub; rw [UInt32.toNat_and] at this
    have := Nat.and_le_right (n := m.toNat) (m := cur.toNat); omega
  have hlockSubCur : (locked &&& cur) = locked := by
    apply UInt32.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro i
    have h1 := congrArg (fun z => z.toNat.testBit i) hlock
    have h2 := congrArg (fun z => z.toNat.testBit i) hsub
    simp only [UInt32.toNat_and, Nat.testBit_and] at h1 h2 ⊢
    cases hl : locked.toNat.testBit i <;> cases hm : m.toNat.testBit i <;> cases hc : cur.toNat.testBit i <;> simp [hl, hm, hc] at h1 h2 ⊢
  have hlockLt : locked.toNat < 262144 := by
    have := congrArg UInt32.toNat hlockSubCur; rw [UInt32.toNat_and] at this
    have := Nat.and_le_right (n := locked.toNat) (m := cur.toNat); omega
  unfold emitSubsets
  have hgo : ∀ (n : Nat) (f s sz : UInt32) (a : Array UInt32),
      f.toNat ≤ n → f.toNat < 262144 → s.toNat < 262144 →
      (f &&& s) = 0 → sz.toNat = Pack.size s.toNat →
      (s &&& m) = s → (m &&& (s ||| f)) = m →
      m ∈ (emitSubsets.go minSz f s sz a).toList := by
    intro n; induction n with
    | zero =>
      intro f s sz a hle _ _ _ hszs hsm hmsf
      have hf0 : f = 0 := UInt32.toNat_inj.mp (by change f.toNat = 0; omega)
      have heq : s = m := by
        rw [hf0, UInt32.or_zero] at hmsf
        rw [← hsm, UInt32.and_comm, hmsf]
      rw [emitSubsets.go]; simp only [hf0, beq_self_eq_true, ↓reduceDIte]
      have hge : minSz ≤ sz := by rw [UInt32.le_iff_toNat_le, hszs, heq]; exact hsz
      simp [hge, heq]
    | succ k ih =>
      intro f s sz a hle hfLt hsLt hfs hszs hsm hmsf
      rw [emitSubsets.go]
      by_cases hf0 : f == 0
      · have hf0' : f = 0 := beq_iff_eq.mp hf0
        have heq : s = m := by rw [hf0', UInt32.or_zero] at hmsf; rw [← hsm, UInt32.and_comm, hmsf]
        simp only [hf0, ↓reduceDIte]
        have hge : minSz ≤ sz := by rw [UInt32.le_iff_toNat_le, hszs, heq]; exact hsz
        simp [hge, heq]
      · simp only [hf0, Bool.false_eq_true, ↓reduceDIte]
        have hne : f ≠ 0 := by simpa using hf0
        have hsfDisjN : s.toNat &&& f.toNat = 0 := by
          have := congrArg UInt32.toNat hfs; rw [UInt32.toNat_and, Nat.and_comm] at this; simpa using this
        have hmsfN : m.toNat &&& (s ||| f).toNat = m.toNat := by
          have := congrArg UInt32.toNat hmsf; simpa [UInt32.toNat_and] using this
        have hszLe : Pack.size m.toNat ≤ Pack.size s.toNat + Pack.size f.toNat := by
          have h1 := bits_sub_eq 18 m.toNat (s ||| f).toNat hmsfN
          have h2 : Pack.size (s ||| f).toNat = Pack.size s.toNat + Pack.size f.toNat := by
            rw [Pack.size, UInt32.toNat_or]; exact bits_disj_or 18 s.toNat f.toNat hsfDisjN
          change Pack.size (s ||| f).toNat = Pack.size m.toNat + _ at h1; omega
        have hszF : (pop32 f).toNat = Pack.size f.toNat := pop32_u32 f hfLt
        have hszSum : (sz + pop32 f).toNat = sz.toNat + (pop32 f).toNat := by
          have h1 := bits_le_n 18 s.toNat
          have h2 := bits_le_n 18 f.toNat
          rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by rw [hszs, hszF]; change Pack.bits 18 s.toNat + Pack.bits 18 f.toNat < 2 ^ 32; omega)]
        have hnotLt : ¬(sz + pop32 f < minSz) := by
          rw [UInt32.lt_iff_toNat_lt, hszSum, hszs, hszF]; omega
        simp only [hnotLt, ↓reduceIte]
        have lp := u32_lsb_props f hne hfLt
        obtain ⟨hdisjFL, horFL, hf'Lt, hlsbLt, hlsbSz, hf'Sz, ⟨b, hb18, hlsbPow, _⟩⟩ := lp
        let f' := f &&& (f - 1)
        let lsb := f ^^^ f'
        have hf'Le : f'.toNat ≤ k := by
          have hpos : 0 < f.toNat := by cases h0 : f.toNat with | zero => exact False.elim (hne (UInt32.toNat_inj.mp h0)) | succ _ => omega
          have hsub1 : (f - 1).toNat = f.toNat - 1 := UInt32.toNat_sub_of_le f 1 (by rw [UInt32.le_iff_toNat_le]; simp; omega)
          have h1 : f'.toNat = f.toNat &&& (f.toNat - 1) := by simp [f', UInt32.toNat_and, hsub1]
          have := Nat.and_le_right (n := f.toNat) (m := f.toNat - 1); omega
        have hf's : (f' &&& s) = 0 := by
          apply UInt32.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro i
          have h1 := congrArg (fun z => z.toNat.testBit i) hfs
          have h2 := congrArg (fun z => z.toNat.testBit i) horFL
          simp only [f', lsb, UInt32.toNat_and, UInt32.toNat_or, UInt32.toNat_xor, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, UInt32.toNat_zero, Nat.zero_testBit] at h1 h2 ⊢
          revert h1; cases f.toNat.testBit i <;> cases (f - 1).toNat.testBit i <;> cases s.toNat.testBit i <;> decide
        have hlsbs : (lsb &&& s) = 0 := by
          apply UInt32.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro i
          have h1 := congrArg (fun z => z.toNat.testBit i) hfs
          have h2 := congrArg (fun z => z.toNat.testBit i) horFL
          simp only [f', lsb, UInt32.toNat_and, UInt32.toNat_or, UInt32.toNat_xor, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, UInt32.toNat_zero, Nat.zero_testBit] at h1 h2 ⊢
          revert h1; cases f.toNat.testBit i <;> cases (f - 1).toNat.testBit i <;> cases s.toNat.testBit i <;> decide
        by_cases hmb : m.toNat.testBit b = true
        · have hm1 : m ∈ (emitSubsets.go minSz f' (s ||| lsb) (sz + 1) a).toList := by
            apply ih f' (s ||| lsb) (sz + 1) a hf'Le hf'Lt
            · rw [UInt32.toNat_or]; exact Nat.or_lt_two_pow (n := 18) hsLt hlsbLt
            · apply UInt32.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro i
              have h1 := congrArg (fun z => z.toNat.testBit i) hf's
              have h2 := congrArg (fun z => z.toNat.testBit i) hdisjFL
              simp only [f', lsb, UInt32.toNat_and, UInt32.toNat_or, UInt32.toNat_xor, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, UInt32.toNat_zero, Nat.zero_testBit] at h1 h2 ⊢
              revert h1 h2; cases f.toNat.testBit i <;> cases (f - 1).toNat.testBit i <;> cases s.toNat.testBit i <;> decide
            · have hszSL : Pack.size (s ||| lsb).toNat = Pack.size s.toNat + 1 := by
                have hdisjSL : s.toNat &&& lsb.toNat = 0 := by
                  have := congrArg UInt32.toNat hlsbs; rw [UInt32.toNat_and, Nat.and_comm] at this; simpa using this
                rw [Pack.size, UInt32.toNat_or, bits_disj_or 18 _ _ hdisjSL]
                change Pack.size s.toNat + Pack.size lsb.toNat = _; rw [hlsbSz]
              have hszLt := bits_le_n 18 s.toNat
              rw [hszSL, UInt32.toNat_add, Nat.mod_eq_of_lt (by rw [hszs]; change Pack.bits 18 s.toNat + 1 < 2 ^ 32; omega), hszs]; rfl
            · apply UInt32.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro i
              have h1 := congrArg (fun z => z.toNat.testBit i) hsm
              simp only [UInt32.toNat_and, UInt32.toNat_or, Nat.testBit_and, Nat.testBit_or] at h1 ⊢
              rw [hlsbPow, Nat.testBit_two_pow]
              by_cases hi : b = i
              · subst hi; simp [hmb]
              · simp [hi, h1]
            · apply UInt32.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro i
              have h1 := congrArg (fun z => z.toNat.testBit i) hmsf
              simp only [f', lsb, UInt32.toNat_and, UInt32.toNat_or, UInt32.toNat_xor, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor] at h1 ⊢
              revert h1; cases m.toNat.testBit i <;> cases s.toNat.testBit i <;> cases f.toNat.testBit i <;> cases (f - 1).toNat.testBit i <;> decide
          exact emitSubsets_go_mem_acc minSz _ _ _ _ _ m (Nat.le_refl _) hm1
        · have hmb0 : m.toNat.testBit b = false := by cases hv : m.toNat.testBit b <;> simp [hv] at hmb ⊢
          apply ih f' s sz _ hf'Le hf'Lt hsLt hf's hszs hsm
          apply UInt32.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro i
          have h1 := congrArg (fun z => z.toNat.testBit i) hmsf
          have h2 := congrArg (fun z => z.toNat.testBit i) horFL
          simp only [UInt32.toNat_and, UInt32.toNat_or, Nat.testBit_and, Nat.testBit_or] at h1 h2 ⊢
          by_cases hi : b = i
          · subst hi; simp [hmb0]
          · have hli : lsb.toNat.testBit i = false := by rw [hlsbPow, Nat.testBit_two_pow]; simp [hi]
            have hfi : f'.toNat.testBit i = f.toNat.testBit i := by
              rw [hli, Bool.or_false] at h2; simpa [f', UInt32.toNat_and, Nat.testBit_and] using h2
            rw [hfi]; exact h1
  apply hgo (cur &&& ~~~locked).toNat (cur &&& ~~~locked) locked (pop32 locked) acc (Nat.le_refl _)
  · rw [UInt32.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_left hcur
  · exact hlockLt
  · apply UInt32.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro i
    simp only [UInt32.toNat_and, Nat.testBit_and, UInt32.toNat_zero, Nat.zero_testBit, u32_not_testBit]
    by_cases hi : i < 32
    · cases locked.toNat.testBit i <;> simp [hi]
    · simp [u32_testBit_ge32 locked i hi]
  · exact pop32_u32 locked hlockLt
  · exact hlock
  · apply UInt32.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro i
    have h1 := congrArg (fun z => z.toNat.testBit i) hlock
    have h2 := congrArg (fun z => z.toNat.testBit i) hsub
    simp only [UInt32.toNat_and, UInt32.toNat_or, Nat.testBit_and, Nat.testBit_or, u32_not_testBit] at h1 h2 ⊢
    by_cases hi : i < 32
    · cases hl : locked.toNat.testBit i <;> cases hm : m.toNat.testBit i <;> cases hc : cur.toNat.testBit i <;> simp [hi, hl, hm, hc] at h1 h2 ⊢
    · simp [u32_testBit_ge32 m i hi]

private theorem okFromTris_true (tris : Array UInt32) (cur : UInt32) (idx : Nat)
    (h : ∀ j, idx ≤ j → (hj : j < tris.size) → thin32 (cur &&& tris[j]) = true) :
    okFromTris tris cur idx = true := by
  unfold okFromTris
  split
  · rename_i hlt
    rw [h idx (Nat.le_refl _) hlt]; simp only [↓reduceIte]
    exact okFromTris_true tris cur (idx + 1) (fun j hj hjl => h j (by omega) hjl)
  · rfl
termination_by tris.size - idx

private theorem findBadTri_some (tris : Array UInt32) (cur : UInt32) (startIdx idx : Nat) (bm : UInt32)
    (h : findBadTri tris cur startIdx = some (idx, bm)) :
    startIdx ≤ idx ∧ ∃ (hlt : idx < tris.size), bm = cur &&& tris[idx] ∧ thin32 bm = false := by
  unfold findBadTri at h
  by_cases hlt : startIdx < tris.size
  · simp only [hlt, ↓reduceDIte] at h
    by_cases hbad : (!thin32 (cur &&& tris[startIdx])) = true
    · simp only [hbad, ↓reduceIte] at h
      injection h with hpair; injection hpair with h1 h2
      subst h1; subst h2
      exact ⟨Nat.le_refl _, hlt, rfl, by simpa using hbad⟩
    · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨hge, hlt2, heq, hbad2⟩ := findBadTri_some tris cur (startIdx + 1) idx bm h
      exact ⟨by omega, hlt2, heq, hbad2⟩
  · simp only [hlt, ↓reduceDIte] at h; cases h
termination_by tris.size - startIdx

private theorem collectHit_mem_acc (tris : Array UInt32) (minSz : UInt32)
    (budget startIdx : Nat) (cur locked : UInt32) (acc : Array UInt32) (x : UInt32)
    (hx : x ∈ acc.toList) : x ∈ (collectHit tris minSz budget startIdx cur locked acc).toList := by
  induction budget generalizing startIdx cur locked acc with
  | zero =>
    unfold collectHit; split
    · exact emitSubsets_mem_acc _ _ _ _ _ hx
    · exact hx
  | succ b ih =>
    unfold collectHit
    cases hfind : findBadTri tris cur startIdx with
    | none => exact emitSubsets_mem_acc _ _ _ _ _ hx
    | some p =>
      dsimp only
      split
      · exact hx
      · have hbr : ∀ (tries : Nat) (rf lk : UInt32) (a : Array UInt32), x ∈ a.toList →
            x ∈ (collectHit.branch tris minSz b cur p.1 rf lk tries a).toList := by
          intro tries; induction tries with
          | zero => intro _ _ _ h; unfold collectHit.branch; exact h
          | succ k ihk =>
            intro rf lk a h; unfold collectHit.branch
            split
            · exact h
            · exact ihk _ _ _ (ih _ _ _ _ h)
        exact hbr _ _ _ _ hx

private theorem collectHit_complete (tris : Array UInt32) (minSz : UInt32)
    (budget startIdx : Nat) (cur locked : UInt32) (acc : Array UInt32) (m : UInt32)
    (hcur : cur.toNat < 262144)
    (hlock : (locked &&& m) = locked) (hsub : (m &&& cur) = m)
    (hsz : minSz.toNat ≤ Pack.size m.toNat)
    (hbud : Pack.size cur.toNat ≤ Pack.size m.toNat + budget)
    (hvalid : ∀ j (hj : j < tris.size), thin32 (m &&& tris[j]) = true) :
    m ∈ (collectHit tris minSz budget startIdx cur locked acc).toList := by
  have hmLt : m.toNat < 262144 := by
    have := congrArg UInt32.toNat hsub; rw [UInt32.toNat_and] at this
    have := Nat.and_le_right (n := m.toNat) (m := cur.toNat); omega
  induction budget generalizing startIdx cur locked acc with
  | zero =>
    unfold collectHit
    have hcurEq : cur = m := by
      have hsubN : m.toNat &&& cur.toNat = m.toNat := by
        have := congrArg UInt32.toNat hsub; simpa [UInt32.toNat_and] using this
      have hdiff := bits_sub_eq 18 m.toNat cur.toNat hsubN
      change Pack.size cur.toNat = Pack.size m.toNat + Pack.bits 18 (cur.toNat - m.toNat) at hdiff
      have h0 : Pack.bits 18 (cur.toNat - m.toNat) = 0 := by omega
      have heq0 := bits_eq_zero_of_lt 18 (cur.toNat - m.toNat) (by omega) h0
      have hle : m.toNat ≤ cur.toNat := by have := Nat.and_le_right (n := m.toNat) (m := cur.toNat); omega
      exact UInt32.toNat_inj.mp (by omega)
    subst hcurEq
    rw [okFromTris_true tris cur startIdx (fun j _ hj => hvalid j hj)]
    simp only [↓reduceIte]
    exact emitSubsets_complete cur locked minSz acc cur hcur hlock hsub hsz
  | succ b ih =>
    unfold collectHit
    cases hfind : findBadTri tris cur startIdx with
    | none =>
      exact emitSubsets_complete cur locked minSz acc m hcur hlock hsub hsz
    | some p =>
      rcases p with ⟨idx, bm0⟩
      obtain ⟨_, hidxLt, rfl, hbad⟩ := findBadTri_some tris cur startIdx idx bm0 hfind
      dsimp only
      let t := tris[idx]
      let bm := cur &&& t
      let free := bm &&& (~~~locked)
      have hbmLt : bm.toNat < 262144 := by rw [UInt32.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_left hcur
      have hfreeLt : free.toNat < 262144 := by rw [UInt32.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_left hbmLt
      have hbmGe4 : 4 ≤ Pack.size bm.toNat := by
        apply Classical.byContradiction; intro hlt
        have hle3 : Pack.size bm.toNat ≤ 3 := by omega
        have hth := (thin32_iff_size_le3 bm hbmLt).mpr hle3
        rw [hbad] at hth; exact Bool.noConfusion hth
      have hmtLe3 : Pack.size (m &&& t).toNat ≤ 3 := by
        have hmtLt : (m &&& t).toNat < 262144 := by rw [UInt32.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_left hmLt
        exact (thin32_iff_size_le3 (m &&& t) hmtLt).mp (hvalid idx hidxLt)
      let omitted := bm &&& (~~~m)
      have homSubFree : (omitted &&& free) = omitted := by
        apply UInt32.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro i
        have h1 := congrArg (fun z => z.toNat.testBit i) hlock
        simp only [omitted, free, UInt32.toNat_and, Nat.testBit_and, u32_not_testBit] at h1 ⊢
        by_cases hi : i < 32
        · cases hbm : bm.toNat.testBit i <;> cases hmi : m.toNat.testBit i <;> cases hli : locked.toNat.testBit i <;> simp [hi, hbm, hmi, hli] at h1 ⊢
        · simp [u32_testBit_ge32 bm i hi]
      have homSubDiff : (omitted &&& (cur &&& ~~~m)) = omitted := by
        apply UInt32.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro i
        simp only [omitted, bm, UInt32.toNat_and, Nat.testBit_and]
        cases cur.toNat.testBit i <;> cases t.toNat.testBit i <;> cases (~~~m).toNat.testBit i <;> simp
      have hmtEq : (m &&& bm) = (m &&& t) := by
        apply UInt32.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro i
        have h1 := congrArg (fun z => z.toNat.testBit i) hsub
        simp only [bm, UInt32.toNat_and, Nat.testBit_and] at h1 ⊢
        cases hmi : m.toNat.testBit i <;> cases hci : cur.toNat.testBit i <;> cases hti : t.toNat.testBit i <;> simp [hmi, hci, hti] at h1 ⊢
      have homSize : Pack.size omitted.toNat = Pack.size bm.toNat - Pack.size (m &&& t).toNat := by
        have hsubM : ((m &&& bm) &&& bm) = (m &&& bm) := by
          apply UInt32.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro i
          simp [UInt32.toNat_and, Nat.testBit_and]
        have hsubMN : (m &&& bm).toNat &&& bm.toNat = (m &&& bm).toNat := by
          have := congrArg UInt32.toNat hsubM; simpa [UInt32.toNat_and] using this
        have hdiff := bits_sub_eq 18 (m &&& bm).toNat bm.toNat hsubMN
        have homEqSub : omitted.toNat = bm.toNat - (m &&& bm).toNat := by
          have h1 : (bm &&& ~~~(m &&& bm)) = omitted := by
            apply UInt32.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro i
            simp only [omitted, UInt32.toNat_and, Nat.testBit_and, u32_not_testBit]
            by_cases hi : i < 32
            · cases bm.toNat.testBit i <;> cases m.toNat.testBit i <;> simp [hi]
            · simp [u32_testBit_ge32 bm i hi]
          rw [← h1]; exact u32_and_not_eq_sub (m &&& bm) bm hsubM
        rw [homEqSub, hmtEq] at *
        change Pack.size bm.toNat = Pack.size (m &&& t).toNat + Pack.size (bm.toNat - (m &&& t).toNat) at hdiff
        omega
      have homGeNeed : Pack.size bm.toNat - 3 ≤ Pack.size omitted.toNat := by omega
      have hfreeGeOm : Pack.size omitted.toNat ≤ Pack.size free.toNat := by
        have h1 : omitted.toNat &&& free.toNat = omitted.toNat := by
          have := congrArg UInt32.toNat homSubFree; simpa [UInt32.toNat_and] using this
        have h2 := bits_sub_eq 18 omitted.toNat free.toNat h1
        change Pack.size free.toNat = Pack.size omitted.toNat + _ at h2; omega
      have hdiffGeOm : Pack.size omitted.toNat ≤ Pack.size cur.toNat - Pack.size m.toNat := by
        have h1 : omitted.toNat &&& (cur &&& ~~~m).toNat = omitted.toNat := by
          have := congrArg UInt32.toNat homSubDiff; simpa [UInt32.toNat_and] using this
        have h2 := bits_sub_eq 18 omitted.toNat (cur &&& ~~~m).toNat h1
        have h3 := u32_and_not_eq_sub m cur hsub
        have hsubN : m.toNat &&& cur.toNat = m.toNat := by
          have := congrArg UInt32.toNat hsub; simpa [UInt32.toNat_and] using this
        have h4 := bits_sub_eq 18 m.toNat cur.toNat hsubN
        rw [h3] at h2
        change Pack.size (cur.toNat - m.toNat) = Pack.size omitted.toNat + _ at h2
        change Pack.size cur.toNat = Pack.size m.toNat + Pack.size (cur.toNat - m.toNat) at h4
        omega
      have hpopBm : (pop32 bm).toNat = Pack.size bm.toNat := pop32_u32 bm hbmLt
      have hpopFree : (pop32 free).toNat = Pack.size free.toNat := pop32_u32 free hfreeLt
      have hnotPrune : (decide ((pop32 free).toNat < (pop32 bm).toNat - 3) ||
          decide ((pop32 bm).toNat - 3 > b + 1)) = false := by
        rw [hpopBm, hpopFree]; simp; omega
      rw [show (decide ((pop32 (cur &&& tris[idx]'hidxLt &&& ~~~locked)).toNat < (pop32 (cur &&& tris[idx]'hidxLt)).toNat - 3) ||
          decide ((pop32 (cur &&& tris[idx]'hidxLt)).toNat - 3 > b + 1)) = false from hnotPrune]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hbr : ∀ (tries : Nat) (rf lk : UInt32) (a : Array UInt32),
          rf.toNat < 262144 →
          (lk &&& m) = lk →
          (rf &&& cur) = rf →
          Pack.size (rf &&& ~~~m).toNat ≥ Pack.size bm.toNat - 3 →
          tries = Pack.size rf.toNat - (Pack.size bm.toNat - 3) + 1 →
          m ∈ (collectHit.branch tris minSz b cur idx rf lk tries a).toList := by
        intro tries; induction tries with
        | zero => intro _ _ _ _ _ _ _ ht; omega
        | succ k ihk =>
          intro rf lk a hrfLt hlkM hrfCur hrfOm ht
          unfold collectHit.branch
          have hrfNe : rf ≠ 0 := by
            intro h0; subst h0
            have : (0 &&& ~~~m : UInt32).toNat = 0 := by simp
            rw [this, Pack.size, bits_zero] at hrfOm; omega
          simp only [beq_eq_false_iff_ne.mpr hrfNe, Bool.false_eq_true, ↓reduceIte]
          have lp := u32_lsb_props rf hrfNe hrfLt
          obtain ⟨hdisjR, horR, hrf'Lt, hlsbLt, hlsbSz, hrf'Sz, ⟨bitIdx, hbit18, hlsbPow, hrfBit⟩⟩ := lp
          let rf' := rf &&& (rf - 1)
          let lsb := rf ^^^ rf'
          by_cases hmb : m.toNat.testBit bitIdx = true
          · have hlk' : ((lk ||| lsb) &&& m) = (lk ||| lsb) := by
              apply UInt32.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro i
              have h1 := congrArg (fun z => z.toNat.testBit i) hlkM
              simp only [UInt32.toNat_and, UInt32.toNat_or, Nat.testBit_and, Nat.testBit_or] at h1 ⊢
              rw [hlsbPow, Nat.testBit_two_pow]
              by_cases hi : bitIdx = i
              · subst hi; simp [hmb]
              · simp [hi, h1]
            have hrf'Cur : (rf' &&& cur) = rf' := by
              apply UInt32.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro i
              have h1 := congrArg (fun z => z.toNat.testBit i) hrfCur
              simp only [rf', UInt32.toNat_and, Nat.testBit_and] at h1 ⊢
              revert h1; cases rf.toNat.testBit i <;> cases (rf - 1).toNat.testBit i <;> cases cur.toNat.testBit i <;> decide
            have hrf'OmEq : (rf' &&& ~~~m) = (rf &&& ~~~m) := by
              apply UInt32.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro i
              have h2 := congrArg (fun z => z.toNat.testBit i) horR
              simp only [UInt32.toNat_and, UInt32.toNat_or, Nat.testBit_and, Nat.testBit_or, u32_not_testBit] at h2 ⊢
              rw [← h2]
              by_cases hi : i < 32
              · rw [hlsbPow, Nat.testBit_two_pow]
                by_cases hbi : bitIdx = i
                · subst hbi; simp [hi, hmb]
                · simp [rf', hi, hbi, UInt32.toNat_and, Nat.testBit_and]
              · simp [hi]
            have hrf'Om : Pack.size (rf' &&& ~~~m).toNat ≥ Pack.size bm.toNat - 3 := by rw [hrf'OmEq]; exact hrfOm
            have hrf'Ge : Pack.size rf'.toNat ≥ Pack.size bm.toNat - 3 := by
              have hsub1 : ((rf' &&& ~~~m) &&& rf') = (rf' &&& ~~~m) := by
                apply UInt32.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro i
                simp [UInt32.toNat_and, Nat.testBit_and]; cases rf'.toNat.testBit i <;> cases (~~~m).toNat.testBit i <;> simp
              have hsub1N : (rf' &&& ~~~m).toNat &&& rf'.toNat = (rf' &&& ~~~m).toNat := by
                have := congrArg UInt32.toNat hsub1; simpa [UInt32.toNat_and] using this
              have := bits_sub_eq 18 _ _ hsub1N
              change Pack.size rf'.toNat = Pack.size (rf' &&& ~~~m).toNat + _ at this; omega
            have hrf'Sz' : Pack.size rf'.toNat + 1 = Pack.size rf.toNat := hrf'Sz
            exact ihk rf' (lk ||| lsb) _ hrf'Lt hlk' hrf'Cur hrf'Om (by omega)
          · have hmb0 : m.toNat.testBit bitIdx = false := by cases hv : m.toNat.testBit bitIdx <;> simp [hv] at hmb ⊢
            have hcurBit : cur.toNat.testBit bitIdx = true := by
              have h1 := congrArg (fun z => z.toNat.testBit bitIdx) hrfCur
              simp only [UInt32.toNat_and, Nat.testBit_and, hrfBit, Bool.true_and] at h1; exact h1
            have hlsbSubCur : (lsb &&& cur) = lsb := by
              apply UInt32.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro i
              simp only [lsb, rf', UInt32.toNat_and, Nat.testBit_and, hlsbPow, Nat.testBit_two_pow]
              by_cases hi : bitIdx = i
              · subst hi; simp [hcurBit]
              · simp [hi]
            have hcur'Lt : (cur &&& ~~~lsb).toNat < 262144 := by
              rw [UInt32.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_left hcur
            have hmSubCur' : (m &&& (cur &&& ~~~lsb)) = m := by
              apply UInt32.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro i
              have h1 := congrArg (fun z => z.toNat.testBit i) hsub
              simp only [UInt32.toNat_and, Nat.testBit_and, u32_not_testBit] at h1 ⊢
              by_cases hi : i < 32
              · rw [hlsbPow, Nat.testBit_two_pow]
                by_cases hbi : bitIdx = i
                · subst hbi; simp [hi, hmb0]
                · simp [hi, hbi, h1]
              · simp [u32_testBit_ge32 m i hi]
            have hcur'Sz : Pack.size (cur &&& ~~~lsb).toNat + 1 = Pack.size cur.toNat := by
              rw [u32_and_not_eq_sub lsb cur hlsbSubCur]
              have hsubN : lsb.toNat &&& cur.toNat = lsb.toNat := by
                have := congrArg UInt32.toNat hlsbSubCur; simpa [UInt32.toNat_and] using this
              have hdiff := bits_sub_eq 18 lsb.toNat cur.toNat hsubN
              change Pack.size cur.toNat = Pack.size lsb.toNat + Pack.size (cur.toNat - lsb.toNat) at hdiff
              rw [hlsbSz] at hdiff; omega
            have hmFound := ih idx (cur &&& ~~~lsb) lk a hcur'Lt hlkM hmSubCur' (by omega)
            have hpresBr : ∀ (k2 : Nat) (rf2 lk2 : UInt32) (a2 : Array UInt32), m ∈ a2.toList →
                m ∈ (collectHit.branch tris minSz b cur idx rf2 lk2 k2 a2).toList := by
              intro k2; induction k2 with
              | zero => intro _ _ _ h; unfold collectHit.branch; exact h
              | succ k3 ih3 =>
                intro rf2 lk2 a2 h; unfold collectHit.branch
                split
                · exact h
                · exact ih3 _ _ _ (collectHit_mem_acc _ _ _ _ _ _ _ _ h)
            exact hpresBr k rf' (lk ||| lsb) _ hmFound
      have hfreeCur : (free &&& cur) = free := by
        apply UInt32.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro i
        simp only [free, bm, UInt32.toNat_and, Nat.testBit_and]
        cases cur.toNat.testBit i <;> cases t.toNat.testBit i <;> cases (~~~locked).toNat.testBit i <;> simp
      have hfreeOmEq : (free &&& ~~~m) = omitted := by
        apply UInt32.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro i
        have h1 := congrArg (fun z => z.toNat.testBit i) hlock
        simp only [free, omitted, UInt32.toNat_and, Nat.testBit_and, u32_not_testBit] at h1 ⊢
        by_cases hi : i < 32
        · cases bm.toNat.testBit i <;> cases hmi : m.toNat.testBit i <;> cases hli : locked.toNat.testBit i <;> simp [hi, hmi, hli] at h1 ⊢
        · simp [u32_testBit_ge32 bm i hi]
      rw [hpopFree, hpopBm]
      exact hbr _ free locked acc hfreeLt hlock hfreeCur (by rw [hfreeOmEq]; exact homGeNeed) rfl

/-! ### Linking `violatedTriples11`, `fastTwo11`, `high11`, and `noExcessFast` -/

private theorem violatedTriples11_sub (ms : List Nat) (t : UInt32)
    (ht : t ∈ (violatedTriples11 ms).toList) :
    ∃ t0 ∈ (Pack.rules ms 11).three, t = t0.toUInt32 &&& (((1 : UInt32) <<< 17) - 1) := by
  let all17 : UInt32 := ((1 : UInt32) <<< 17) - 1
  have hfold : ∀ (qs : List Nat) (ab : Nat) (ac : Array UInt32),
      t ∈ ((qs.map fun c => c.toUInt32 &&& all17).foldl (fun (a : Array UInt32) (c : UInt32) =>
        let abc := (ab.toUInt32 &&& all17) &&& c
        if thin32 abc then a else a.push abc) ac).toList →
      t ∈ ac.toList ∨ ∃ c ∈ qs, t = (ab &&& c).toUInt32 &&& all17 := by
    intro qs; induction qs with
    | nil => intro _ _ h; exact .inl h
    | cons c cs ih =>
      intro ab ac h
      simp only [List.map_cons, List.foldl_cons] at h
      rcases ih ab _ h with h1 | ⟨c', hc', rfl⟩
      · split at h1
        · exact .inl h1
        · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at h1
          rcases h1 with h1 | rfl
          · exact .inl h1
          · right; refine ⟨c, by simp, ?_⟩
            apply UInt32.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro i
            simp only [UInt32.toNat_and, Nat.toUInt32, UInt32.toNat_ofNat', Nat.testBit_and, Nat.testBit_mod_two_pow]
            by_cases hi : i < 32 <;> simp [hi]
            cases ab.testBit i <;> cases c.testBit i <;> cases all17.toNat.testBit i <;> simp
      · exact .inr ⟨c', by simp [hc'], rfl⟩
  have hpair : ∀ (rs : List Nat) (a : Nat) (ac : Array UInt32),
      t ∈ (violatedTriples11Pair (a.toUInt32 &&& all17) (rs.map fun x => x.toUInt32 &&& all17) ac).toList →
      t ∈ ac.toList ∨ ∃ u ∈ Pack.pairs rs, t = (a &&& u).toUInt32 &&& all17 := by
    intro rs; induction rs with
    | nil => intro _ _ h; exact .inl h
    | cons b qs ih =>
      intro a ac h
      simp only [List.map_cons, violatedTriples11Pair] at h
      split at h
      · rcases ih a ac h with h1 | ⟨u, hu, rfl⟩
        · exact .inl h1
        · exact .inr ⟨u, by simp [Pack.pairs, hu], rfl⟩
      · have hab : (a.toUInt32 &&& all17) &&& (b.toUInt32 &&& all17) = (a &&& b).toUInt32 &&& all17 := by
          apply UInt32.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro i
          simp only [UInt32.toNat_and, Nat.toUInt32, UInt32.toNat_ofNat', Nat.testBit_and, Nat.testBit_mod_two_pow]
          by_cases hi : i < 32 <;> simp [hi]
          cases a.testBit i <;> cases b.testBit i <;> cases all17.toNat.testBit i <;> simp
        rcases ih a _ h with h1 | ⟨u, hu, rfl⟩
        · rw [hab] at h1
          rcases hfold qs (a &&& b) ac h1 with h2 | ⟨c, hc, rfl⟩
          · exact .inl h2
          · right; refine ⟨b &&& c, by simp [Pack.pairs]; exact .inl ⟨c, hc, rfl⟩, ?_⟩
            apply UInt32.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro i
            simp only [UInt32.toNat_and, Nat.toUInt32, UInt32.toNat_ofNat', Nat.testBit_and, Nat.testBit_mod_two_pow]
            by_cases hi : i < 32 <;> simp [hi]
            cases a.testBit i <;> cases b.testBit i <;> cases c.testBit i <;> cases all17.toNat.testBit i <;> simp
        · exact .inr ⟨u, by simp [Pack.pairs, hu], rfl⟩
  have htri : ∀ (cs : List Nat) (ac : Array UInt32),
      t ∈ (violatedTriples11.goTri (cs.map fun x => x.toUInt32 &&& all17) ac).toList →
      t ∈ ac.toList ∨ ∃ u ∈ Pack.triples cs, t = u.toUInt32 &&& all17 := by
    intro cs; induction cs with
    | nil => intro _ h; exact .inl h
    | cons a rs ih =>
      intro ac h
      simp only [List.map_cons, violatedTriples11.goTri] at h
      rcases ih _ h with h1 | ⟨u, hu, rfl⟩
      · rcases hpair rs a ac h1 with h2 | ⟨u, hu, rfl⟩
        · exact .inl h2
        · exact .inr ⟨a &&& u, by simp [Pack.triples]; exact .inl ⟨u, hu, rfl⟩, rfl⟩
      · exact .inr ⟨u, by simp [Pack.triples, hu], rfl⟩
  unfold violatedTriples11 at ht
  dsimp only at ht
  have hmap : (List.range 11).map (fun j => (Pack.column ms j).toUInt32 &&& all17) =
      ((List.range 11).map (Pack.column ms)).map (fun x => x.toUInt32 &&& all17) := by
    simp [List.map_map]
  rw [hmap] at ht
  rcases htri _ #[] ht with h0 | ⟨u, hu, rfl⟩
  · simp at h0
  · exact ⟨u, hu, rfl⟩

private theorem fastTwo11_sub (ms : List Nat) (t : UInt32)
    (ht : t ∈ (fastTwo11 ms).toList) :
    ∃ t0 ∈ (Pack.rules ms 11).two, t = t0.toUInt32 := by
  have hfold : ∀ (rs : List Nat) (a : Nat) (ac : Array UInt32),
      t ∈ ((rs.map Nat.toUInt32).foldl (fun (ac : Array UInt32) (b : UInt32) =>
        let ab := a.toUInt32 &&& b
        if thin32 ab then ac else ac.push ab) ac).toList →
      t ∈ ac.toList ∨ ∃ b ∈ rs, t = (a &&& b).toUInt32 := by
    intro rs; induction rs with
    | nil => intro _ _ h; exact .inl h
    | cons b qs ih =>
      intro a ac h
      simp only [List.map_cons, List.foldl_cons] at h
      rcases ih a _ h with h1 | ⟨c, hc, rfl⟩
      · split at h1
        · exact .inl h1
        · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at h1
          rcases h1 with h1 | rfl
          · exact .inl h1
          · right; refine ⟨b, by simp, ?_⟩
            apply UInt32.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro i
            simp only [UInt32.toNat_and, Nat.toUInt32, UInt32.toNat_ofNat', Nat.testBit_and, Nat.testBit_mod_two_pow]
            by_cases hi : i < 32 <;> simp [hi]
      · exact .inr ⟨c, by simp [hc], rfl⟩
  have hgo : ∀ (cs : List Nat) (ac : Array UInt32),
      t ∈ (fastTwo11.go (cs.map Nat.toUInt32) ac).toList →
      t ∈ ac.toList ∨ ∃ u ∈ Pack.pairs cs, t = u.toUInt32 := by
    intro cs; induction cs with
    | nil => intro _ h; exact .inl h
    | cons a rs ih =>
      intro ac h
      simp only [List.map_cons, fastTwo11.go] at h
      rcases ih _ h with h1 | ⟨u, hu, rfl⟩
      · rcases hfold rs a ac h1 with h2 | ⟨b, hb, rfl⟩
        · exact .inl h2
        · exact .inr ⟨a &&& b, by simp [Pack.pairs]; exact .inl ⟨b, hb, rfl⟩, rfl⟩
      · exact .inr ⟨u, by simp [Pack.pairs, hu], rfl⟩
  unfold fastTwo11 at ht
  have hmap : (List.range 11).map (fun j => (Pack.column ms j).toUInt32) =
      ((List.range 11).map (Pack.column ms)).map Nat.toUInt32 := by
    simp [List.map_map]
  rw [hmap] at ht
  rcases hgo _ #[] ht with h0 | ⟨u, hu, rfl⟩
  · simp at h0
  · exact ⟨u, hu, rfl⟩

private theorem complete (ms : List Nat) (len : ms.length = 17)
    (m : Nat) (hm : m < 262144)
    (v : ∀ t ∈ (Pack.rules ms 11).three, Pack.size (m &&& t) ≤ 3)
    (k : Nat) (hk : k ≤ Pack.size m) (lo : 1 ≤ k) (hi : k ≤ 18) :
    m.toUInt32 ∈ (screened ms k).toList := by
  rw [screened, Array.toList_filter, List.mem_filter]
  constructor
  · apply collectRows10_complete _ (by simp [project, len]) _ m hm _ k hk lo hi
    · intro i h
      have lt : i < (project ms).size := by simp [project, len, h]
      rw [show (project ms).getD i 0 = (project ms)[i] from by simp [Array.getD, lt]]
      simp [project, Nat.toUInt32]; omega
    · exact fun t ht => v t (tripleSub ms ht)
  · unfold Pack.valid32
    rw [← Array.all_toList, List.all_eq_true]
    intro t ht
    obtain ⟨x, hx, rfl⟩ := Pack.fastList_sub _ _ ht
    have e : m.toUInt32 &&& x.toUInt32 = (m &&& x).toUInt32 := by
      apply UInt32.eq_of_toBitVec_eq
      simp [Nat.toUInt32, UInt32.toBitVec_and]
    rw [e]
    exact Pack.thin32_correct _ (Nat.lt_of_le_of_lt Nat.and_le_left hm) (v x hx)

private theorem high11_complete (ms : List Nat) (len : ms.length = 17)
    (m : Nat) (hm : m < 262144)
    (v : ∀ t ∈ (Pack.rules ms 11).three, Pack.size (m &&& t) ≤ 3)
    (hk : 11 ≤ Pack.size m) :
    m.toUInt32 ∈ (high11 ms).toList := by
  unfold high11
  dsimp only
  let all17 : UInt32 := ((1 : UInt32) <<< 17) - 1
  let tris := violatedTriples11 ms
  let hU := collectHit tris 11 6 0 all17 0 #[]
  let hA := anchoredSupports (project ms) 11
  have hfoldMem : ∀ (xs : List UInt32) (init : Array UInt32) (three : Array UInt32) (u : UInt32),
      u ∈ init.toList → u ∈ (xs.foldl (fun acc x => if Pack.valid32 three x then acc.push x else acc) init).toList := by
    intro xs; induction xs with
    | nil => intro _ _ _ h; exact h
    | cons x xs ih =>
      intro init three u hu
      simp only [List.foldl_cons]
      apply ih; split <;> simp [hu]
  by_cases hbit17 : m.testBit 17 = false
  · have hm17 : m < 131072 := by
      apply Classical.byContradiction; intro hge
      have hge' : 131072 ≤ m := Nat.le_of_not_lt hge
      have : m.testBit 17 = true := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have : m / 2 ^ 17 = 1 := by omega
        simp [this]
      rw [hbit17] at this; exact Bool.noConfusion this
    have hmuNat : m.toUInt32.toNat = m := Nat.mod_eq_of_lt (by omega)
    have hall17Bit : ∀ i < 17, all17.toNat.testBit i = true := by decide
    have hsub : (m.toUInt32 &&& all17) = m.toUInt32 := by
      apply UInt32.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro i
      rw [UInt32.toNat_and, hmuNat, Nat.testBit_and]
      by_cases hi : i < 17
      · simp [hall17Bit i hi]
      · have hm0 : m.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show m < 2 ^ 17 by omega) (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hi)))
        simp [hm0]
    have hall17Nat : all17.toNat = 131071 := by decide
    have hszAll17 : Pack.size all17.toNat = 17 := by rw [hall17Nat]; decide
    have hall17Lt : all17.toNat < 262144 := by rw [hall17Nat]; omega
    have hmInU : m.toUInt32 ∈ hU.toList := by
      apply collectHit_complete tris 11 6 0 all17 0 #[] m.toUInt32 hall17Lt (by simp) hsub
      · simp [hmuNat]; exact hk
      · rw [hszAll17, hmuNat]; omega
      · intro j hj
        have hmemT : tris[j]'hj ∈ tris.toList := Array.getElem_mem_toList hj
        obtain ⟨t0, ht0, heq⟩ := violatedTriples11_sub ms (tris[j]'hj) hmemT
        rw [heq]
        have hand : m.toUInt32 &&& (t0.toUInt32 &&& all17) = (m &&& t0).toUInt32 := by
          apply UInt32.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro i
          simp only [UInt32.toNat_and, Nat.toUInt32, UInt32.toNat_ofNat', Nat.testBit_and, Nat.testBit_mod_two_pow]
          by_cases hi : i < 17
          · have hi32 : i < 32 := by omega
            simp [hi32, hall17Bit i hi]
          · have hm0 : m.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show m < 2 ^ 17 by omega) (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hi)))
            by_cases hi32 : i < 32 <;> simp [hi32, hm0]
        rw [hand, thin32_eq_pack]
        exact Pack.thin32_correct _ (Nat.lt_of_le_of_lt Nat.and_le_left hm) (v t0 ht0)
    split
    · exact hmInU
    · rw [← Array.foldl_toList]
      exact hfoldMem hA.toList hU _ _ hmInU
  · have hbit17T : m.testBit 17 = true := by cases hv : m.testBit 17 <;> simp [hv] at hbit17 ⊢
    have hmInA : m.toUInt32 ∈ hA.toList := by
      have hInSup : m.toUInt32 ∈ (supports (project ms) 11).toList := by
        apply collectRows10_complete _ (by simp [project, len]) _ m hm _ 11 hk (by decide) (by decide)
        · intro i h
          have lt : i < (project ms).size := by simp [project, len, h]
          rw [show (project ms).getD i 0 = (project ms)[i] from by simp [Array.getD, lt]]
          simp [project, Nat.toUInt32]; omega
        · exact fun t ht => v t (tripleSub ms ht)
      have hNoUnanc : ∀ (i : Nat), i ≤ 17 → ∀ (sz cur : UInt32) (c1a c2a c3a c1b c2b c3b : UInt64) (ac : Array UInt32),
          cur.toNat < 131072 → m.toUInt32 ∈ (collectRows10 (project ms) 11 0 i sz cur c1a c2a c3a c1b c2b c3b ac).toList →
          m.toUInt32 ∈ ac.toList := by
        intro i; induction i with
        | zero =>
          intro _ sz cur _ _ _ _ _ _ ac hcurLt hmem
          unfold collectRows10 at hmem
          split at hmem
          · simp only [Array.toList_push, List.mem_append, List.mem_singleton, UInt32.or_zero] at hmem
            rcases hmem with hmem | heq
            · exact hmem
            · exfalso
              have h1 : m.toUInt32.toNat = m := Nat.mod_eq_of_lt (by omega)
              have h2 : cur.toNat = m := by rw [← heq, h1]
              have hge : 131072 ≤ m := Nat.ge_two_pow_of_testBit hbit17T
              omega
          · exact hmem
        | succ i' ih =>
          intro hiLe sz cur c1a c2a c3a c1b c2b c3b ac hcurLt hmem
          unfold collectRows10 at hmem
          split at hmem
          · exact hmem
          · dsimp only at hmem
            have hcur1Lt : (cur ||| ((1 : UInt32) <<< i'.toUInt32)).toNat < 131072 := by
              rw [UInt32.toNat_or]
              have hsh : ((1 : UInt32) <<< i'.toUInt32).toNat < 131072 := by
                have hlt17 : i' < 17 := by omega
                have h32 : i'.toUInt32.toNat = i' := Nat.mod_eq_of_lt (by omega)
                rw [UInt32.toNat_shiftLeft, h32, show i' % 32 = i' by omega]
                simp [Nat.shiftLeft_eq]
                have : 2 ^ i' < 2 ^ 17 := Nat.pow_lt_pow_right (by omega) hlt17
                exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) this
              exact Nat.or_lt_two_pow (n := 17) hcurLt hsh
            split at hmem
            · split at hmem
              · exact hmem
              · exact ih (by omega) _ _ _ _ _ _ _ _ _ hcur1Lt hmem
            · have h1 := ih (by omega) _ _ _ _ _ _ _ _ _ hcurLt hmem
              split at h1
              · exact h1
              · exact ih (by omega) _ _ _ _ _ _ _ _ _ hcur1Lt h1
      exact hNoUnanc 17 (Nat.le_refl _) 0 0 0 0 0 0 0 0 hA (by decide) hInSup
    have hnotEmpty : (anchoredSupports (project ms) 11).isEmpty = false := by
      cases he : (anchoredSupports (project ms) 11).isEmpty with
      | false => rfl
      | true =>
        have hsz0 : hA.size = 0 := by simpa [Array.isEmpty, hA] using he
        have : hA.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using hsz0)
        rw [this] at hmInA; simp at hmInA
    simp only [hnotEmpty, Bool.false_eq_true, ↓reduceIte]
    have hvalM : Pack.valid32 (Pack.fastList (Pack.rules ms 11).three) m.toUInt32 = true := by
      unfold Pack.valid32
      rw [← Array.all_toList, List.all_eq_true]
      intro t ht
      obtain ⟨x, hx, rfl⟩ := Pack.fastList_sub _ _ ht
      have e : m.toUInt32 &&& x.toUInt32 = (m &&& x).toUInt32 := by
        apply UInt32.eq_of_toBitVec_eq; simp [Nat.toUInt32, UInt32.toBitVec_and]
      rw [e]
      exact Pack.thin32_correct _ (Nat.lt_of_le_of_lt Nat.and_le_left hm) (v x hx)
    have hfoldIn : ∀ (xs : List UInt32) (init : Array UInt32) (three : Array UInt32),
        m.toUInt32 ∈ xs → Pack.valid32 three m.toUInt32 = true →
        m.toUInt32 ∈ (xs.foldl (fun acc x => if Pack.valid32 three x then acc.push x else acc) init).toList := by
      intro xs; induction xs with
      | nil => intro _ _ h; simp at h
      | cons x xs ih =>
        intro init three hmxs hv
        simp only [List.foldl_cons]
        rcases List.mem_cons.mp hmxs with rfl | htail
        · simp only [hv, ↓reduceIte]
          exact hfoldMem xs (init.push m.toUInt32) three m.toUInt32 (by simp)
        · exact ih _ three htail hv
    rw [← Array.foldl_toList]
    exact hfoldIn hA.toList hU _ hmInA hvalM

/-! ### Soundness of `noExcessFast` -/

private theorem okSplit_go4_true (a4 : Array UInt32) (n : UInt32) (k : Nat)
    (h : ∀ j (hj : j < a4.size), (n &&& a4[j]) ≠ a4[j]) :
    okSplit.go4 a4 n k = true := by
  unfold okSplit.go4
  split
  · rename_i hlt
    dsimp only
    have hne : ((n &&& a4[k]) == a4[k]) = false := beq_eq_false_iff_ne.mpr (h k hlt)
    rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
    exact okSplit_go4_true a4 n (k + 1) h
  · rfl
termination_by a4.size - k

private theorem okSplit_go5_true (a5 : Array UInt32) (n : UInt32) (k : Nat)
    (h : ∀ j (hj : j < a5.size), thin32 (n &&& a5[j]) = true) :
    okSplit.go5 a5 n k = true := by
  unfold okSplit.go5
  split
  · rename_i hlt
    rw [h k hlt]; simp only [↓reduceIte]
    exact okSplit_go5_true a5 n (k + 1) h
  · rfl
termination_by a5.size - k

private theorem filterActiveSplit_eq_fold (m : UInt32) (two : Array UInt32) :
    filterActiveSplit m two = two.toList.foldl (fun (p : Array UInt32 × Array UInt32) t =>
      let mt := m &&& t
      if !thin32 mt then
        let b4 := clear32 (clear32 (clear32 (clear32 mt)))
        if b4 == 0 then (p.1.push mt, p.2) else (p.1, p.2.push mt)
      else p) (Array.mkEmpty 16, Array.mkEmpty 8) := by
  unfold filterActiveSplit; rw [← Array.foldl_toList]

private theorem okSplit_of_compat (m n : UInt32) (two : Array UInt32)
    (hcompat : two.all (fun t => thin32 ((m &&& n) &&& t)) = true) :
    let (a4, a5) := filterActiveSplit m two
    okSplit a4 a5 n = true := by
  have hfold : ∀ (ts : List UInt32) (a4 a5 : Array UInt32),
      (∀ y ∈ a4.toList, ∃ t ∈ two.toList, y = m &&& t ∧ thin32 y = false) →
      (∀ y ∈ a5.toList, ∃ t ∈ two.toList, y = m &&& t) →
      (∀ t ∈ ts, t ∈ two.toList) →
      let res := ts.foldl (fun (p : Array UInt32 × Array UInt32) t =>
        let mt := m &&& t
        if !thin32 mt then
          let b4 := clear32 (clear32 (clear32 (clear32 mt)))
          if b4 == 0 then (p.1.push mt, p.2) else (p.1, p.2.push mt)
        else p) (a4, a5)
      (∀ y ∈ res.1.toList, ∃ t ∈ two.toList, y = m &&& t ∧ thin32 y = false) ∧
      (∀ y ∈ res.2.toList, ∃ t ∈ two.toList, y = m &&& t) := by
    intro ts; induction ts with
    | nil => intro _ _ h4 h5 _; exact ⟨h4, h5⟩
    | cons t ts ih =>
      intro a4 a5 h4 h5 hts
      simp only [List.foldl_cons]
      by_cases hnt : (!thin32 (m &&& t)) = true
      · simp only [hnt, ↓reduceIte]
        by_cases hb4 : (clear32 (clear32 (clear32 (clear32 (m &&& t)))) == 0) = true
        · simp only [hb4, ↓reduceIte]
          apply ih
          · intro y hy
            simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hy
            rcases hy with hy | rfl
            · exact h4 y hy
            · exact ⟨t, hts t (by simp), rfl, by simpa using hnt⟩
          · exact h5
          · intro t' ht'; exact hts t' (by simp [ht'])
        · simp only [hb4, Bool.false_eq_true, ↓reduceIte]
          apply ih
          · exact h4
          · intro y hy
            simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hy
            rcases hy with hy | rfl
            · exact h5 y hy
            · exact ⟨t, hts t (by simp), rfl⟩
          · intro t' ht'; exact hts t' (by simp [ht'])
      · simp only [hnt, Bool.false_eq_true, ↓reduceIte]
        exact ih a4 a5 h4 h5 (fun t' ht' => hts t' (by simp [ht']))
  have hres := hfold two.toList (Array.mkEmpty 16) (Array.mkEmpty 8) (by simp) (by simp) (fun _ h => h)
  rw [← filterActiveSplit_eq_fold] at hres
  have hcompAll : ∀ t ∈ two.toList, thin32 ((m &&& n) &&& t) = true := by
    rw [← Array.all_toList, List.all_eq_true] at hcompat; exact hcompat
  have handEq : ∀ t : UInt32, n &&& (m &&& t) = (m &&& n) &&& t := by
    intro t; apply UInt32.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro i
    simp [UInt32.toNat_and, Nat.testBit_and]; cases n.toNat.testBit i <;> cases m.toNat.testBit i <;> cases t.toNat.testBit i <;> simp
  dsimp only [okSplit]
  rw [Bool.and_eq_true]
  constructor
  · apply okSplit_go4_true
    intro j hj heq
    have hmem : (filterActiveSplit m two).1[j]'hj ∈ (filterActiveSplit m two).1.toList := Array.getElem_mem_toList hj
    obtain ⟨t, ht, hqEq, hqBad⟩ := hres.1 _ hmem
    have heq' : n &&& (m &&& t) = m &&& t := by rw [← hqEq]; exact heq
    have hth := hcompAll t ht
    rw [← handEq, heq', ← hqEq, hqBad] at hth; contradiction
  · apply okSplit_go5_true
    intro j hj
    have hmem : (filterActiveSplit m two).2[j]'hj ∈ (filterActiveSplit m two).2.toList := Array.getElem_mem_toList hj
    obtain ⟨t, ht, hqEq⟩ := hres.2 _ hmem
    rw [hqEq, handEq]; exact hcompAll t ht

private theorem self_compat_of_empty (m : UInt32) (two : Array UInt32)
    (hself : two.all (fun t => thin32 ((m &&& m) &&& t)) = true) :
    (filterActiveSplit m two).1.isEmpty = true ∧ (filterActiveSplit m two).2.isEmpty = true := by
  have hcompAll : ∀ t ∈ two.toList, thin32 (m &&& t) = true := by
    rw [← Array.all_toList, List.all_eq_true] at hself
    intro t ht; have h := hself t ht
    have hmm : m &&& m = m := by apply UInt32.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro i; simp [UInt32.toNat_and, Nat.testBit_and]
    rw [hmm] at h; exact h
  have hfold : ∀ (ts : List UInt32), (∀ t ∈ ts, thin32 (m &&& t) = true) →
      ts.foldl (fun (p : Array UInt32 × Array UInt32) t =>
        let mt := m &&& t
        if !thin32 mt then
          let b4 := clear32 (clear32 (clear32 (clear32 mt)))
          if b4 == 0 then (p.1.push mt, p.2) else (p.1, p.2.push mt)
        else p) (Array.mkEmpty 16, Array.mkEmpty 8) = (Array.mkEmpty 16, Array.mkEmpty 8) := by
    intro ts; induction ts with
    | nil => intro _; rfl
    | cons t ts ih =>
      intro h; simp only [List.foldl_cons, h t (by simp), Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact ih (fun t' ht' => h t' (by simp [ht']))
  rw [filterActiveSplit_eq_fold, hfold two.toList hcompAll]; simp [Array.isEmpty]

private theorem allIdxHigh_go_true (a : Array UInt32) (f : Nat → UInt32 → Bool) (k i : Nat)
    (hki : k ≤ i) (hi : i < a.size) (hg : allIdxHigh.go a f k = true) : f i a[i] = true := by
  unfold allIdxHigh.go at hg
  have hklt : k < a.size := by omega
  simp only [hklt, ↓reduceDIte] at hg
  by_cases hfk : f k a[k] = true
  · simp only [hfk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hg
    by_cases heq : k = i
    · subst heq; exact hfk
    · exact allIdxHigh_go_true a f (k + 1) i (by omega) hi hg
  · have hfkF : f k a[k] = false := by cases hv : f k a[k] <;> simp [hv] at hfk ⊢
    simp [hfkF] at hg
termination_by a.size - k

private theorem allIdxHigh_true (a : Array UInt32) (f : Nat → UInt32 → Bool)
    (h : allIdxHigh a f = true) (i : Nat) (hi : i < a.size) : f i a[i] = true :=
  allIdxHigh_go_true a f 0 i (Nat.zero_le _) hi h

private theorem filterNextFast_go_props (a4 a5 high : Array UInt32) (k : Nat) (arr : Array UInt32) (mx : Nat)
    (hmx : ∀ u ∈ arr.toList, (pop32 u).toNat - 10 ≤ mx)
    (hmem : ∀ u ∈ arr.toList, u ∈ high.toList) :
    (∀ u ∈ arr.toList, u ∈ (filterNextFast.go a4 a5 high k arr mx).1.toList) ∧
    (∀ j, k ≤ j → (hj : j < high.size) → okSplit a4 a5 high[j] = true →
      high[j] ∈ (filterNextFast.go a4 a5 high k arr mx).1.toList) ∧
    (∀ u ∈ (filterNextFast.go a4 a5 high k arr mx).1.toList,
      (pop32 u).toNat - 10 ≤ (filterNextFast.go a4 a5 high k arr mx).2) ∧
    (∀ u ∈ (filterNextFast.go a4 a5 high k arr mx).1.toList, u ∈ high.toList) := by
  unfold filterNextFast.go
  by_cases hlt : k < high.size
  · simp only [hlt, ↓reduceDIte]
    by_cases hok : okSplit a4 a5 high[k] = true
    · simp only [hok, ↓reduceIte]
      have hstep := filterNextFast_go_props a4 a5 high (k + 1) (arr.push high[k]) (max mx ((pop32 high[k]).toNat - 10))
        (by intro u hu; simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hu
            rcases hu with hu | rfl; exact Nat.le_trans (hmx u hu) (Nat.le_max_left _ _); exact Nat.le_max_right _ _)
        (by intro u hu; simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hu
            rcases hu with hu | rfl; exact hmem u hu; exact Array.getElem_mem_toList hlt)
      refine ⟨fun u hu => hstep.1 u (by simp [hu]), ?_, hstep.2.2.1, hstep.2.2.2⟩
      intro j hkj hj hokj
      by_cases heq : j = k
      · subst heq; exact hstep.1 high[j] (by simp)
      · exact hstep.2.1 j (by omega) hj hokj
    · have hnok : okSplit a4 a5 high[k] = false := by cases hv : okSplit a4 a5 high[k] <;> simp [hv] at hok ⊢
      simp only [hnok, Bool.false_eq_true, ↓reduceIte]
      have hstep := filterNextFast_go_props a4 a5 high (k + 1) arr mx hmx hmem
      refine ⟨hstep.1, ?_, hstep.2.2.1, hstep.2.2.2⟩
      intro j hkj hj hokj
      by_cases heq : j = k
      · subst heq; rw [hokj] at hnok; contradiction
      · exact hstep.2.1 j (by omega) hj hokj
  · simp only [hlt, ↓reduceDIte]
    exact ⟨fun _ h => h, fun j hkj hj _ => by omega, hmx, hmem⟩
termination_by high.size - k

private theorem filterNextFast_props (a4 a5 high : Array UInt32) (startJ : Nat) :
    (∀ j, startJ ≤ j → (hj : j < high.size) → okSplit a4 a5 high[j] = true →
      high[j] ∈ (filterNextFast a4 a5 high startJ).1.toList) ∧
    (∀ u ∈ (filterNextFast a4 a5 high startJ).1.toList,
      (pop32 u).toNat - 10 ≤ (filterNextFast a4 a5 high startJ).2) ∧
    (∀ u ∈ (filterNextFast a4 a5 high startJ).1.toList, u ∈ high.toList) := by
  have h := filterNextFast_go_props a4 a5 high startJ (Array.mkEmpty 16) 0 (by simp) (by simp)
  exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩

private theorem noExcessFast_sound (two : Array UInt32) (rem needExc : Nat) (high : Array UInt32)
    (hpass : noExcessFast two rem needExc high = true)
    (xs : List UInt32) (hlen : xs.length ≤ rem)
    (hmem : ∀ x ∈ xs, x ∈ high.toList)
    (hpw : xs.Pairwise (fun u v => two.all (fun t => thin32 ((u &&& v) &&& t)) = true)) :
    (xs.map fun u => (pop32 u).toNat - 10).sum < needExc := by
  induction rem generalizing needExc high xs with
  | zero =>
    cases needExc with
    | zero => simp [noExcessFast] at hpass
    | succ k =>
      have hnil : xs = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
      subst hnil; simp
  | succ r ih =>
    cases needExc with
    | zero => simp [noExcessFast] at hpass
    | succ k =>
      cases xs with
      | nil => simp
      | cons x rest =>
        have hidxEx : ∀ y ∈ (x :: rest), ∃ (i : Nat) (hi : i < high.size), high[i]'hi = y := by
          intro y hy
          obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp (hmem y hy)
          exact ⟨i, by simpa using hi, by simpa using heq⟩
        have hmin : ∀ l : List UInt32, l ≠ [] → (∀ y ∈ l, ∃ (i : Nat) (hi : i < high.size), high[i]'hi = y) →
            ∃ (i : Nat) (hi : i < high.size) (pre suf : List UInt32),
              l = pre ++ high[i]'hi :: suf ∧
              ∀ y ∈ pre ++ suf, ∃ (j : Nat) (hj : j < high.size), i ≤ j ∧ high[j]'hj = y := by
          intro l; induction l with
          | nil => intro h; exact False.elim (h rfl)
          | cons a as ihl =>
            intro _ hall
            obtain ⟨ia, hia, haeq⟩ := hall a (by simp)
            cases as with
            | nil => exact ⟨ia, hia, [], [], by simp [haeq], by simp⟩
            | cons b bs =>
              obtain ⟨ib, hib, pre, suf, heq, hle⟩ := ihl (by simp) (fun y hy => hall y (by simp [hy]))
              by_cases hcmp : ia ≤ ib
              · refine ⟨ia, hia, [], b :: bs, by simp [haeq], ?_⟩
                intro y hy; rw [heq] at hy
                simp only [List.nil_append, List.mem_append, List.mem_cons] at hy
                rcases hy with hy | rfl | hy
                · obtain ⟨j, hj, hjb, hjy⟩ := hle y (by simp [hy]); exact ⟨j, hj, by omega, hjy⟩
                · exact ⟨ib, hib, hcmp, rfl⟩
                · obtain ⟨j, hj, hjb, hjy⟩ := hle y (by simp [hy]); exact ⟨j, hj, by omega, hjy⟩
              · refine ⟨ib, hib, a :: pre, suf, by simp [heq], ?_⟩
                intro y hy
                simp only [List.cons_append, List.mem_cons] at hy
                rcases hy with rfl | hy
                · exact ⟨ia, hia, by omega, haeq⟩
                · exact hle y hy
        obtain ⟨i, hi, pre, suf, hsplit, hgeI⟩ := hmin (x :: rest) (by simp) hidxEx
        have hnotEmpty : high.isEmpty = false := by
          cases he : high.isEmpty with
          | false => rfl
          | true =>
            have : high.size = 0 := by simpa [Array.isEmpty] using he
            omega
        simp only [noExcessFast, hnotEmpty, Bool.false_eq_true, ↓reduceIte] at hpass
        have hstep := allIdxHigh_true high _ hpass i hi
        by_cases hexGe : (pop32 (high[i]'hi)).toNat - 10 ≥ k + 1
        · simp [hexGe] at hstep
        · simp only [hexGe, ↓reduceIte] at hstep
          have hsumApp : ∀ a b : List Nat, (a ++ b).sum = a.sum + b.sum := by
            intro a; induction a with | nil => intro b; simp | cons u us ihu => intro b; simp [ihu]; omega
          have hsubsum : ((x :: rest).map fun u => (pop32 u).toNat - 10).sum =
              ((pop32 (high[i]'hi)).toNat - 10) + ((pre ++ suf).map fun u => (pop32 u).toNat - 10).sum := by
            rw [hsplit, List.map_append, List.map_cons, hsumApp, List.sum_cons, List.map_append, hsumApp]
            omega
          rw [hsplit] at hpw
          have hpwMid := List.pairwise_append.mp hpw
          have hpwSuf := List.pairwise_cons.mp hpwMid.2.1
          have hpwRest : (pre ++ suf).Pairwise (fun u v => two.all (fun t => thin32 ((u &&& v) &&& t)) = true) :=
            List.pairwise_append.mpr ⟨hpwMid.1, hpwSuf.2, fun a ha b hb => hpwMid.2.2 a ha b (by simp [hb])⟩
          have hcompatM : ∀ y ∈ pre ++ suf, two.all (fun t => thin32 ((high[i]'hi &&& y) &&& t)) = true := by
            intro y hy
            rcases List.mem_append.mp hy with hyP | hyS
            · have h1 := hpwMid.2.2 y hyP (high[i]'hi) (by simp)
              rw [← Array.all_toList, List.all_eq_true] at h1 ⊢
              intro t ht; rw [UInt32.and_comm (high[i]'hi) y]; exact h1 t ht
            · exact hpwSuf.1 y hyS
          have hfn := filterNextFast_props (filterActiveSplit (high[i]'hi) two).1 (filterActiveSplit (high[i]'hi) two).2 high
            (if (filterActiveSplit (high[i]'hi) two).1.isEmpty && (filterActiveSplit (high[i]'hi) two).2.isEmpty then i else i + 1)
          have hrestMem : ∀ y ∈ pre ++ suf, y ∈ (filterNextFast (filterActiveSplit (high[i]'hi) two).1 (filterActiveSplit (high[i]'hi) two).2 high
              (if (filterActiveSplit (high[i]'hi) two).1.isEmpty && (filterActiveSplit (high[i]'hi) two).2.isEmpty then i else i + 1)).1.toList := by
            intro y hy
            obtain ⟨j, hj, hij, rfl⟩ := hgeI y hy
            have hok := okSplit_of_compat (high[i]'hi) (high[j]'hj) two (hcompatM (high[j]'hj) hy)
            by_cases heq : j = i
            · subst heq
              have hself := self_compat_of_empty (high[j]'hj) two (hcompatM (high[j]'hj) hy)
              have hstartLe : (if (filterActiveSplit (high[j]'hj) two).1.isEmpty && (filterActiveSplit (high[j]'hj) two).2.isEmpty then j else j + 1) ≤ j := by
                simp [hself.1, hself.2]
              exact hfn.1 j hstartLe hj hok
            · have hstartLe : (if (filterActiveSplit (high[i]'hi) two).1.isEmpty && (filterActiveSplit (high[i]'hi) two).2.isEmpty then i else i + 1) ≤ j := by
                split <;> omega
              exact hfn.1 j hstartLe hj hok
          have hrestLen : (pre ++ suf).length ≤ r := by
            have := congrArg List.length hsplit
            simp only [List.length_cons, List.length_append] at this hlen ⊢; omega
          by_cases hmaxPrune : r * (filterNextFast (filterActiveSplit (high[i]'hi) two).1 (filterActiveSplit (high[i]'hi) two).2 high
              (if (filterActiveSplit (high[i]'hi) two).1.isEmpty && (filterActiveSplit (high[i]'hi) two).2.isEmpty then i else i + 1)).2 <
              k + 1 - ((pop32 (high[i]'hi)).toNat - 10)
          · have hsumLe : ((pre ++ suf).map fun u => (pop32 u).toNat - 10).sum ≤
                (pre ++ suf).length * (filterNextFast (filterActiveSplit (high[i]'hi) two).1 (filterActiveSplit (high[i]'hi) two).2 high
                  (if (filterActiveSplit (high[i]'hi) two).1.isEmpty && (filterActiveSplit (high[i]'hi) two).2.isEmpty then i else i + 1)).2 := by
              have aux : ∀ (l : List UInt32) (B : Nat), (∀ u ∈ l, (pop32 u).toNat - 10 ≤ B) →
                  (l.map fun u => (pop32 u).toNat - 10).sum ≤ l.length * B := by
                intro l B; induction l with
                | nil => intro _; simp
                | cons a as iha =>
                  intro h; simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
                  have := h a (by simp); have := iha (fun u hu => h u (by simp [hu])); omega
              exact aux (pre ++ suf) _ (fun u hu => hfn.2.1 u (hrestMem u hu))
            have hmul := Nat.mul_le_mul_right (filterNextFast (filterActiveSplit (high[i]'hi) two).1 (filterActiveSplit (high[i]'hi) two).2 high
              (if (filterActiveSplit (high[i]'hi) two).1.isEmpty && (filterActiveSplit (high[i]'hi) two).2.isEmpty then i else i + 1)).2 hrestLen
            omega
          · simp only [hmaxPrune, ↓reduceIte] at hstep
            have hrec := ih (k + 1 - ((pop32 (high[i]'hi)).toNat - 10)) _ hstep (pre ++ suf) hrestLen hrestMem hpwRest
            omega

/-! ### Main theorem `leaf11_sound` -/

theorem leaf11_sound (ms : List Nat) (len : ms.length = 17) (outNeed : Nat)
    (pass : leaf11 ms outNeed = true) {outs : List Nat} (hol : outs.length = 7)
    (hadm : Pack.Admissible (Pack.rules ms 11) outs) :
    (outs.map Pack.size).sum < outNeed := by
  have hhighComp : ∀ m < 262144, (∀ t ∈ (Pack.rules ms 11).three, Pack.size (m &&& t) ≤ 3) →
      10 < Pack.size m → m.toUInt32 ∈ (high11 ms).toList :=
    fun m hm v hk => high11_complete ms len m hm v hk
  let hiOuts := outs.filter fun m => decide (10 < Pack.size m)
  let hiU := hiOuts.map Nat.toUInt32
  have hhiLen : hiU.length ≤ 7 := by
    simp only [hiU, List.length_map]
    exact Nat.le_trans (List.length_filter_le _ _) (by omega)
  have hhiMem : ∀ u ∈ hiU, u ∈ (high11 ms).toList := by
    intro u hu
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hu
    have ⟨hmOuts, hmGt⟩ := List.mem_filter.mp hm
    obtain ⟨hlt, hval⟩ := hadm.1 m hmOuts
    exact hhighComp m hlt hval (of_decide_eq_true hmGt)
  have hsumSplit : (outs.map Pack.size).sum ≤ 10 * outs.length + (hiU.map fun u => (pop32 u).toNat - 10).sum := by
    have hEqSum : (hiU.map fun u => (pop32 u).toNat - 10).sum =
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
      intro l; induction l with
      | nil => simp
      | cons x xs ih =>
        by_cases hgt : 10 < Pack.size x
        · simp [hgt]; omega
        · simp [hgt]; omega
    exact haux outs
  unfold leaf11 at pass
  dsimp only at pass
  split at pass
  · rename_i hemp
    have ⟨hpos, hisEmpty⟩ := Bool.and_eq_true _ _ |>.mp hemp
    have hsz0 : (high11 ms).size = 0 := by simpa [Array.isEmpty] using hisEmpty
    have hnilH : (high11 ms).toList = [] := List.eq_nil_of_length_eq_zero (by simpa using hsz0)
    have hnilU : hiU = [] := by
      cases hu : hiU with
      | nil => rfl
      | cons a _ => have := hhiMem a (by simp [hu]); rw [hnilH] at this; simp at this
    rw [hnilU] at hsumSplit; simp at hsumSplit hpos; omega
  · split at pass
    · rename_i _ hmaxLt
      have hleMax : ∀ u ∈ (high11 ms).toList, (pop32 u).toNat - 10 ≤
          (high11 ms).foldl (fun acc m => max acc ((pop32 m).toNat - 10)) 0 := by
        rw [← Array.foldl_toList]
        have aux : ∀ (l : List UInt32) (init : Nat),
            (init ≤ l.foldl (fun acc m => max acc ((pop32 m).toNat - 10)) init) ∧
            (∀ u ∈ l, (pop32 u).toNat - 10 ≤ l.foldl (fun acc m => max acc ((pop32 m).toNat - 10)) init) := by
          intro l; induction l with
          | nil => intro init; exact ⟨Nat.le_refl _, by simp⟩
          | cons a as ih =>
            intro init; simp only [List.foldl_cons]
            have h1 := ih (max init ((pop32 a).toNat - 10))
            refine ⟨Nat.le_trans (Nat.le_max_left _ _) h1.1, fun u hu => ?_⟩
            rcases List.mem_cons.mp hu with rfl | ht
            · exact Nat.le_trans (Nat.le_max_right _ _) h1.1
            · exact h1.2 u ht
        exact (aux _ 0).2
      have hsumHi : (hiU.map fun u => (pop32 u).toNat - 10).sum ≤
          hiU.length * (high11 ms).foldl (fun acc m => max acc ((pop32 m).toNat - 10)) 0 := by
        have aux : ∀ (l : List UInt32) (B : Nat), (∀ u ∈ l, (pop32 u).toNat - 10 ≤ B) →
            (l.map fun u => (pop32 u).toNat - 10).sum ≤ l.length * B := by
          intro l B; induction l with
          | nil => intro _; simp
          | cons a as iha =>
            intro h; simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
            have := h a (by simp); have := iha (fun u hu => h u (by simp [hu])); omega
        exact aux hiU _ (fun u hu => hleMax u (hhiMem u hu))
      have hmul := Nat.mul_le_mul_right ((high11 ms).foldl (fun acc m => max acc ((pop32 m).toNat - 10)) 0) hhiLen
      rw [Nat.mul_comm 7] at hmul
      omega
    · split at pass
      · rename_i _ _ hexc
        let r := Pack.rules ms 11
        let two := fastTwo11 ms
        have hhiPw : hiU.Pairwise (fun u v => two.all (fun t => thin32 ((u &&& v) &&& t)) = true) := by
          have hsub : hiOuts.Sublist outs := List.filter_sublist
          have hpwNat : hiOuts.Pairwise (fun a b => ∀ t ∈ r.two, Pack.size (a &&& b &&& t) ≤ 3) :=
            hadm.2.sublist hsub
          refine List.pairwise_map.mpr (hpwNat.imp_of_mem ?_)
          intro a b ha hb hrel
          have haO := hsub.subset ha
          have haLt := (hadm.1 a haO).1
          rw [Array.all_eq_true]
          intro idx hidx
          have hmemT : two[idx]'hidx ∈ two.toList := Array.getElem_mem_toList hidx
          obtain ⟨t0, ht0, heqT⟩ := fastTwo11_sub ms (two[idx]'hidx) hmemT
          rw [heqT, thin32_eq_pack]
          have heq : (a.toUInt32 &&& b.toUInt32) &&& t0.toUInt32 = (a &&& b &&& t0).toUInt32 := by
            apply UInt32.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro k
            simp only [UInt32.toNat_and, Nat.toUInt32, UInt32.toNat_ofNat', Nat.testBit_and, Nat.testBit_mod_two_pow]
            by_cases hk : k < 32 <;> simp [hk]
          rw [heq]
          exact Pack.thin32_correct _ (Nat.lt_of_le_of_lt Nat.and_le_left (Nat.lt_of_le_of_lt Nat.and_le_left haLt)) (hrel t0 ht0)
        have hltExc := noExcessFast_sound two 7 (outNeed - 70) (high11 ms) hexc hiU hhiLen hhiMem hhiPw
        omega
      · exact Pack.unorderedWithPools (fun m hm v hk =>
          complete ms len m hm v 10 hk (by decide) (by decide)) hhighComp pass hol hadm

end Z18Eq196.Fast10Sound
