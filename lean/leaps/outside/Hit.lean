import Cover
/-! Kernel check that no set of at most `s` rows meets every listed four-row set.
Bit `y` of a mask stands for the row set `y < 2^n`. -/
namespace Karp196.Cover

/-- All row sets containing row `r`. -/
def rowMask : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, r => if Nat.beq r n then Nat.shiftLeft (Nat.sub (Nat.pow 2 (Nat.pow 2 n)) 1) (Nat.pow 2 n)
    else Nat.lor (rowMask n r) (Nat.shiftLeft (rowMask n r) (Nat.pow 2 n))

/-- All row sets with at most `k` rows. -/
def smallMask : Nat → Nat → Nat
  | 0, _ => 1
  | n+1, 0 => smallMask n 0
  | n+1, k+1 => Nat.lor (smallMask n (k+1)) (Nat.shiftLeft (smallMask n k) (Nat.pow 2 n))

theorem join_low {a b n y : Nat} (h : y < 2^n) :
    (Nat.lor a (Nat.shiftLeft b (2^n))).testBit y = a.testBit y := by
  show (a ||| b <<< 2^n).testBit y = _
  have : y < 2^(2^n) ∨ True := Or.inr trivial
  simp [Nat.testBit_shiftLeft]; intro hh; omega

theorem size_add (n z : Nat) : ∀ m, m ≤ n → size m (2^n + z) = size m z := by
  intro m; induction m with
  | zero => intro _; rfl
  | succ m ih => intro h; simp only [size]; rw [ih (by omega), Nat.testBit_two_pow_add_gt (by omega)]

theorem rowMask_lt (n r : Nat) : rowMask n r < 2^(2^n) := by
  induction n with
  | zero => simp [rowMask]
  | succ n ih =>
    have e : 2^(2^(n+1)) = 2^(2^n) * 2^(2^n) := by rw [← Nat.pow_add, Nat.pow_succ]; congr 1; omega
    have p : 0 < 2^(2^n) := Nat.pow_pos (by omega)
    have sh : ∀ b, b < 2^(2^n) → b <<< (2^n) < 2^(2^(n+1)) := by
      intro b hb; rw [Nat.shiftLeft_eq, e]; exact Nat.mul_lt_mul_of_pos_right hb p
    simp only [rowMask]; split
    · exact sh _ (Nat.sub_lt p (by omega))
    · exact Nat.or_lt_two_pow (Nat.lt_of_lt_of_le ih (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) (by omega)))) (sh _ ih)

theorem smallMask_lt (n k : Nat) : smallMask n k < 2^(2^n) := by
  induction n generalizing k with
  | zero => simp [smallMask]
  | succ n ih =>
    have e : 2^(2^(n+1)) = 2^(2^n) * 2^(2^n) := by rw [← Nat.pow_add, Nat.pow_succ]; congr 1; omega
    have p : 0 < 2^(2^n) := Nat.pow_pos (by omega)
    have up : ∀ b, b < 2^(2^n) → b < 2^(2^(n+1)) := fun b hb =>
      Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) (by omega)))
    cases k with
    | zero => exact up _ (ih 0)
    | succ k =>
      refine Nat.or_lt_two_pow (up _ (ih _)) ?_
      show smallMask n k <<< 2^n < _
      rw [Nat.shiftLeft_eq, e]; exact Nat.mul_lt_mul_of_pos_right (ih k) p

theorem join_high {a b n z : Nat} (ha : a < 2^(2^n)) :
    (Nat.lor a (Nat.shiftLeft b (2^n))).testBit (2^n + z) = b.testBit z := by
  show (a ||| b <<< 2^n).testBit _ = _
  have h : a.testBit (2^n+z) = false := Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega)))
  simp [Nat.testBit_shiftLeft, h]

theorem rowMask_bit : ∀ n r y, r < n → y < 2^n → (rowMask n r).testBit y = y.testBit r := by
  intro n; induction n with
  | zero => intro r y h; omega
  | succ n ih =>
    intro r y hr hy
    have hp : 2^(n+1) = 2^n + 2^n := by rw [Nat.pow_succ]; omega
    simp only [rowMask]
    by_cases e : r = n
    · subst e; simp only [Nat.beq_refl, ite_true]
      show ((2^(2^r) - 1) <<< 2^r).testBit y = _
      rw [Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
      by_cases h : y < 2^r
      · rw [Nat.testBit_lt_two_pow h]; simp; omega
      · obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
        rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow (show z < 2^r by omega)]; simp; omega
    · have b : Nat.beq r n = false := by cases h : Nat.beq r n; rfl; exact absurd (Nat.eq_of_beq_eq_true h) e
      simp only [b]
      by_cases h : y < 2^n
      · simp only [Bool.false_eq_true, ite_false]; exact (join_low h).trans (ih r y (by omega) h)
      · obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
        have j := join_high (b := rowMask n r) (z := z) (rowMask_lt n r)
        have t := ih r z (by omega) (by omega)
        simp only [Bool.false_eq_true, ite_false]
        rw [Nat.testBit_two_pow_add_gt (by omega), ← t]; exact j

theorem smallMask_bit : ∀ n k y, y < 2^n → size n y ≤ k → (smallMask n k).testBit y = true := by
  intro n; induction n with
  | zero => intro k y h _; have : y = 0 := by simpa using h
            subst this; simp [smallMask]
  | succ n ih =>
    intro k y hy hs
    have hp : 2^(n+1) = 2^n + 2^n := by rw [Nat.pow_succ]; omega
    by_cases h : y < 2^n
    · have s' : size n y ≤ k := by simp only [size] at hs; omega
      cases k with
      | zero => exact ih 0 y h s'
      | succ k => simp only [smallMask]; exact (join_low h).trans (ih _ y h s')
    · obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
      simp only [size, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow (show z < 2^n by omega)] at hs
      rw [size_add n z n (Nat.le_refl n)] at hs
      cases k with
      | zero => simp at hs
      | succ k =>
        simp only [smallMask]
        exact (join_high (smallMask_lt n _)).trans (ih k z (by omega) (by simp at hs; omega))

structure Four where
  (a b c d : Nat)

def meets (y : Nat) (q : Four) : Bool := y.testBit q.a || y.testBit q.b || y.testBit q.c || y.testBit q.d

def narrow (n : Nat) : List Four → Nat → Nat
  | [], m => m
  -- matching on the fields keeps them literal, so the kernel reuses each row mask
  | ⟨a, b, c, d⟩ :: qs, m => narrow n qs (Nat.land m (Nat.lor (Nat.lor (rowMask n a) (rowMask n b)) (Nat.lor (rowMask n c) (rowMask n d))))

def bounded (n : Nat) (qs : List Four) : Bool :=
  qs.all fun q => Nat.blt q.a n && Nat.blt q.b n && Nat.blt q.c n && Nat.blt q.d n

def unhit (n s : Nat) (qs : List Four) : Bool := bounded n qs && Nat.beq (narrow n qs (smallMask n s)) 0

theorem narrow_bit (n y : Nat) (hy : y < 2^n) (qs : List Four) (m : Nat) (hb : bounded n qs = true)
    (hm : m.testBit y = true) (hq : ∀ q ∈ qs, meets y q = true) : (narrow n qs m).testBit y = true := by
  induction qs generalizing m with
  | nil => exact hm
  | cons q qs ih =>
    simp only [bounded, List.all_cons, Bool.and_eq_true] at hb
    obtain ⟨⟨⟨⟨ha, hb'⟩, hc⟩, hd⟩, hr⟩ := hb
    have f : ∀ r, Nat.blt r n = true → r < n := fun r h => Nat.le_of_ble_eq_true h
    refine ih _ hr ?_ fun q' h => hq q' (by simp [h])
    show (m &&& ((rowMask n q.a ||| rowMask n q.b) ||| (rowMask n q.c ||| rowMask n q.d))).testBit y = true
    have := hq q (by simp)
    simp only [Nat.testBit_and, Nat.testBit_or, rowMask_bit n _ y (f _ ha) hy, rowMask_bit n _ y (f _ hb') hy,
      rowMask_bit n _ y (f _ hc) hy, rowMask_bit n _ y (f _ hd) hy, hm, Bool.true_and]
    simpa [meets, Bool.or_assoc] using this

/-- Soundness: a row set meeting every listed four-row set has more than `s` rows. -/
theorem unhit_sound {n s : Nat} {qs : List Four} (h : unhit n s qs = true) {y : Nat} (hy : y < 2^n)
    (hq : ∀ q ∈ qs, meets y q = true) : s < size n y := by
  simp only [unhit, Bool.and_eq_true] at h
  apply Nat.lt_of_not_le; intro hs
  have := narrow_bit n y hy qs _ h.1 (smallMask_bit n s y hy hs) hq
  rw [Nat.eq_of_beq_eq_true h.2] at this; simp at this

def holds (q : Four) (y : Nat) : Bool := y.testBit q.a && y.testBit q.b && y.testBit q.c && y.testBit q.d

theorem size_or_bit (n x a : Nat) : size n (x ||| 2^a) ≤ size n x + 1 := by
  have key : ∀ m, size m (x ||| 2^a) ≤ size m x + (if a < m then 1 else 0) := by
    intro m; induction m with
    | zero => simp [size]
    | succ m ih =>
      simp only [size, Nat.testBit_or, Nat.testBit_two_pow]
      by_cases e : a = m
      · subst e
        have : ¬ a < a := Nat.lt_irrefl _
        simp only [this, ite_false] at ih
        cases x.testBit a <;> simp <;> omega
      · simp only [e, decide_false, Bool.or_false]
        by_cases h : a < m
        · simp only [h, ite_true] at ih; simp only [show a < m+1 by omega, ite_true]; omega
        · simp only [h, ite_false] at ih; simp only [show ¬ a < m+1 by omega, ite_false]; omega
  have := key n; split at this <;> omega

/-- Missing rows of `y`, plus one row from every listed set that `y` contains. -/
def patch (n y : Nat) : List Four → Nat
  | [] => 2^n - 1 - y
  | q :: qs => if holds q y then patch n y qs ||| 2^q.a else patch n y qs

theorem size_compl (n y : Nat) (hy : y < 2^n) : ∀ m, m ≤ n → size m (2^n - 1 - y) + size m y = m := by
  intro m; induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro h
    have t : (2^n - 1 - y).testBit m = !y.testBit m := by
      have := Nat.testBit_two_pow_sub_succ hy m
      rw [show 2^n - 1 - y = 2^n - (y+1) by omega, this]; simp; omega
    have := ih (by omega)
    simp only [size, t]; cases y.testBit m <;> simp <;> omega

def asTerms (F : List Four) : List Term := F.map fun q => ⟨holds q, 1, 1⟩

theorem patch_spec (n y : Nat) (hy : y < 2^n) (F : List Four) (hb : bounded n F = true) :
    patch n y F < 2^n ∧ size n (patch n y F) ≤ n - size n y + inside (asTerms F) y ∧
    (∀ r, r < n → y.testBit r = false → (patch n y F).testBit r = true) ∧ ∀ q ∈ F, meets (patch n y F) q = true := by
  induction F with
  | nil =>
    have c := size_compl n y hy n (Nat.le_refl n)
    refine ⟨by simp only [patch]; omega, by simp only [patch]; omega, ?_, by simp⟩
    intro r hr h
    simp only [patch]
    rw [show 2^n - 1 - y = 2^n - (y+1) by omega, Nat.testBit_two_pow_sub_succ hy]; simp [hr, h]
  | cons q F ih =>
    simp only [bounded, List.all_cons, Bool.and_eq_true] at hb
    obtain ⟨⟨⟨⟨ha, hb'⟩, hc⟩, hd⟩, hr⟩ := hb
    have f : ∀ r, Nat.blt r n = true → r < n := fun r h => Nat.le_of_ble_eq_true h
    obtain ⟨h1, h2, h3, h4⟩ := ih hr
    have e : inside (asTerms (q :: F)) y = (if holds q y then 1 else 0) + inside (asTerms F) y := by simp [inside, asTerms]
    rw [e]; simp only [patch]
    by_cases h : holds q y = true
    · simp only [h, ite_true]
      refine ⟨Nat.or_lt_two_pow h1 (Nat.pow_lt_pow_right (by omega) (f _ ha)), ?_, ?_, ?_⟩
      · have := size_or_bit n (patch n y F) q.a; omega
      · intro r hr' hz; simp [h3 r hr' hz]
      · intro u hu; rcases List.mem_cons.mp hu with rfl | hu
        · simp [meets]
        · have := h4 u hu; simp only [meets, Nat.testBit_or, Bool.or_eq_true] at this ⊢; grind
    · simp only [h, Bool.false_eq_true, ite_false]
      refine ⟨h1, by omega, h3, ?_⟩
      intro u hu; rcases List.mem_cons.mp hu with rfl | hu
      · simp only [holds, Bool.and_eq_true, not_and, Bool.not_eq_true] at h
        have a := h3 u.a (f _ ha); have b := h3 u.b (f _ hb'); have c := h3 u.c (f _ hc); have d := h3 u.d (f _ hd)
        simp only [meets, Bool.or_eq_true]; grind
      · exact h4 u hu

/-- Exclusion by an unweighted certificate. No outside column contains a set in `Z`,
at most one contains each set in `F`, and no `s` rows meet all of them. -/
theorem outside_le {n s : Nat} {Z F : List Four} (ys : List Nat) (hy : ∀ y ∈ ys, y < 2^n)
    (hZ : ∀ y ∈ ys, ∀ q ∈ Z, holds q y = false) (hF : ∀ q ∈ F, count ys (holds q) ≤ 1)
    (h : unhit n s (Z ++ F) = true) :
    (ys.map (size n)).sum ≤ ys.length * (n - s - 1) + F.length := by
  have hb : bounded n (Z ++ F) = true := by simp only [unhit, Bool.and_eq_true] at h; exact h.1
  have hbz : bounded n Z = true ∧ bounded n F = true := by simpa [bounded, List.all_append] using hb
  have col : ∀ y ∈ ys, 1 * size n y ≤ (n - s - 1) + inside (asTerms F) y := by
    intro y my
    obtain ⟨h1, h2, h3, h4⟩ := patch_spec n y (hy y my) F hbz.2
    have g : s < size n (patch n y F) := unhit_sound h h1 (by
      intro q hq; rcases List.mem_append.mp hq with hq | hq
      · have z := hZ y my q hq
        have b := (List.all_eq_true.mp hbz.1) q hq
        simp only [Bool.and_eq_true] at b
        have f : ∀ r, Nat.blt r n = true → r < n := fun r h => Nat.le_of_ble_eq_true h
        have a := h3 q.a (f _ b.1.1.1); have b' := h3 q.b (f _ b.1.1.2); have c := h3 q.c (f _ b.1.2); have d := h3 q.d (f _ b.2)
        simp only [holds, Bool.and_eq_false_iff] at z
        simp only [meets, Bool.or_eq_true]; grind
      · exact h4 q hq)
    have c := size_compl n y (hy y my) n (Nat.le_refl n)
    omega
  have a := total_size n 1 (n-s-1) ys (asTerms F) col
  have b := total_inside ys (asTerms F) (by
    intro t ht; simp only [asTerms, List.mem_map] at ht; obtain ⟨q, hq, rfl⟩ := ht; exact hF q hq)
  have e : budget (asTerms F) = F.length := by
    clear a b col hb hbz h hF; induction F with
    | nil => rfl
    | cons q F ih => simp only [budget, asTerms, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢; omega
  omega

#print axioms outside_le
end Karp196.Cover
