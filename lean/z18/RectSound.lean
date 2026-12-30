import Rect
import RectSearch

namespace Z18Eq196.RectSearch
open Z18 Z18Eq196 Z18Eq196.Rect

private theorem allDown_true {hi : Nat} {f : Nat → Bool} (h : allDown hi f = true) :
    ∀ d ≤ hi, f d = true := by
  induction hi with
  | zero =>
    intro d hd
    have : d = 0 := by omega
    subst d; exact h
  | succ n ih =>
    simp only [allDown, Bool.and_eq_true] at h
    intro d hd
    by_cases e : d = n + 1
    · subst d; exact h.1
    · exact ih h.2 d (by omega)

private theorem array_all_iff {α : Type} (a : Array α) (p : α → Bool) :
    a.all p = true ↔ ∀ x ∈ a.toList, p x = true := by
  rw [← Array.all_toList, List.all_eq_true]

private theorem bits_eq_above {k m : Nat} (hk : k ≤ 12) (hm : m < 2 ^ k) :
    bits k m = bits 12 m := by
  have aux : ∀ n a : Nat, a < 2 ^ n → bits n a = bits (n + 1) a := by
    intro n
    induction n with
    | zero =>
      intro a ha
      have : a = 0 := by omega
      subst a; rfl
    | succ n ih =>
      intro a ha
      have h1 : bits (n + 1) a = a % 2 + bits n (a / 2) := rfl
      have h2 : bits (n + 2) a = a % 2 + bits (n + 1) (a / 2) := rfl
      rw [h1, h2, ih (a / 2) (by rw [Nat.pow_succ] at ha; omega)]
  have step : ∀ d a : Nat, a < 2 ^ k → bits k a = bits (k + d) a := by
    intro d
    induction d with
    | zero => intro a _; rfl
    | succ d ih =>
      intro a ha
      rw [ih a ha, ← Nat.add_assoc]
      apply aux (k + d) a
      exact Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega))
  have := step (12 - k) m hm
  rwa [Nat.add_sub_cancel' hk] at this

private theorem pop32_bits {k m : Nat} (hk : k ≤ 12) (hm : m < 2 ^ k) :
    (pop32 m.toUInt32).toNat = bits k m := by
  have lt12 : m < 4096 := Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) hk)
  have tab : (List.range 4096).all (fun i => (pop32 i.toUInt32).toNat == bits 12 i) = true := by
    native_decide
  have h := beq_iff_eq.mp (List.all_eq_true.mp tab m (List.mem_range.mpr lt12))
  rw [h, bits_eq_above hk hm]

private theorem thin32_bits {k m : Nat} (hk : k ≤ 12) (hm : m < 2 ^ k) (h : bits k m ≤ 3) :
    thin32 m.toUInt32 = true := by
  have lt12 : m < 4096 := Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) hk)
  have tab : (List.range 4096).all (fun i => thin32 i.toUInt32 == decide (bits 12 i ≤ 3)) = true := by
    native_decide
  have eq := List.all_eq_true.mp tab m (List.mem_range.mpr lt12)
  rw [bits_eq_above hk hm] at h
  simpa [h] using eq

private theorem toUInt32_and (a b : Nat) : (a &&& b).toUInt32 = a.toUInt32 &&& b.toUInt32 := by
  apply UInt32.eq_of_toBitVec_eq
  simp [Nat.toUInt32, UInt32.toBitVec_and]

private theorem bits_le (k m : Nat) : bits k m ≤ k := by
  induction k generalizing m with
  | zero => simp [bits]
  | succ n ih => simp only [bits]; have := ih (m / 2); omega

private theorem key_le_unpack {k x y : Nat} (_hx : x < 2 ^ k) (hy : y < 2 ^ k)
    (h : key k x ≤ key k y) :
    bits k y ≤ bits k x ∧ (bits k y = bits k x → x ≤ y) := by
  unfold key at h
  have bx := bits_le k x
  have by_ := bits_le k y
  constructor
  · apply Classical.byContradiction
    intro gt
    have lt : k - bits k y + 1 ≤ k - bits k x := by omega
    have m1 : (k - bits k y + 1) * 2 ^ k ≤ (k - bits k x) * 2 ^ k := Nat.mul_le_mul_right _ lt
    rw [Nat.add_mul, Nat.one_mul] at m1
    omega
  · intro eq
    rw [eq] at h
    omega

private theorem mem_buckets {k m d : Nat} (hk : k ≤ 12) (hm : m < 2 ^ k) (hd : bits k m = d) :
    m.toUInt32 ∈ ((buckets k).getD d #[]).toList := by
  have dk : d ≤ k := hd ▸ bits_le k m
  have hlen : (buckets k).size = k + 1 := by simp [buckets]
  have hget : (buckets k).getD d #[] = (buckets k)[d]'(by omega) := by
    simp [Array.getD, hlen, Nat.lt_succ_of_le dk]
  rw [hget]
  have hidx : (buckets k)[d]'(by omega) =
      (((List.range (1 <<< k)).map Nat.toUInt32).toArray).filter (fun x => (pop32 x).toNat == d) := by
    simp [buckets]
  rw [hidx, Array.toList_filter, List.mem_filter]
  refine ⟨?_, ?_⟩
  · simp only [List.mem_map, List.mem_range]
    refine ⟨m, ?_, rfl⟩
    simpa [Nat.shiftLeft_eq] using hm
  · simp [pop32_bits hk hm, hd]

private theorem aligned32_of_cols {k m : Nat} {ms : List Nat} {ties : UInt32}
    (hk : k ≤ 12) (hm : m < 2 ^ k)
    (htDom : ties.toNat < 2 ^ (k - 1))
    (ht : ∀ j, j + 1 < k → ties.toNat.testBit j = true → cols j (m :: ms) = true) :
    aligned32 ties m.toUInt32 = true ∧
    (nextTies ties m.toUInt32).toNat < 2 ^ (k - 1) ∧
    (∀ j, j + 1 < k → (nextTies ties m.toUInt32).toNat.testBit j = true → cols j ms = true) := by
  have hmt : m.toUInt32.toNat = m :=
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega)))
  have hsh : (m.toUInt32 >>> (1 : UInt32)).toNat = m >>> 1 := by
    simp [UInt32.toNat_shiftRight, hmt]
  have hnot : ∀ j < 12, (~~~m.toUInt32).toNat.testBit j = !m.testBit j := by
    have lt12 : m < 4096 := Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) hk)
    have tab : (List.range 4096).all (fun i =>
        (List.range 12).all fun j => (~~~i.toUInt32).toNat.testBit j == !i.testBit j) = true := by
      native_decide
    intro j hj
    exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp tab m (List.mem_range.mpr lt12)) j (List.mem_range.mpr hj))
  have hnx : ∀ j < 12, (~~~(m.toUInt32 ^^^ (m.toUInt32 >>> 1))).toNat.testBit j =
      (m.testBit j == m.testBit (j + 1)) := by
    have lt12 : m < 4096 := Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) hk)
    have tab : (List.range 4096).all (fun i =>
        (List.range 12).all fun j =>
          (~~~(i.toUInt32 ^^^ (i.toUInt32 >>> 1))).toNat.testBit j == (i.testBit j == i.testBit (j + 1))) = true := by
      native_decide
    intro j hj
    exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp tab m (List.mem_range.mpr lt12)) j (List.mem_range.mpr hj))
  have h1 : aligned32 ties m.toUInt32 = true := by
    unfold aligned32
    simp only [beq_iff_eq]
    apply UInt32.toNat_inj.mp
    apply Nat.eq_of_testBit_eq
    intro j
    rw [UInt32.toNat_and, UInt32.toNat_and, hsh, Nat.testBit_and, Nat.testBit_and]
    simp only [UInt32.toNat_zero, Nat.zero_testBit]
    by_cases hlt : j + 1 < k
    · by_cases tb : ties.toNat.testBit j = true
      · have hc := ht j hlt tb
        simp only [cols] at hc
        rw [tb, Nat.testBit_shiftRight, hnot j (by omega), Nat.add_comm 1 j]
        cases e0 : m.testBit j <;> cases e1 : m.testBit (j + 1) <;> simp_all
      · simp [tb]
    · have tb : ties.toNat.testBit j = false := by
        apply Nat.testBit_lt_two_pow
        exact Nat.lt_of_lt_of_le htDom (Nat.pow_le_pow_right (by omega) (by omega))
      simp [tb]
  have h2 : (nextTies ties m.toUInt32).toNat < 2 ^ (k - 1) := by
    unfold nextTies
    rw [UInt32.toNat_and]
    exact Nat.lt_of_le_of_lt Nat.and_le_left htDom
  have h3 : ∀ j, j + 1 < k → (nextTies ties m.toUInt32).toNat.testBit j = true → cols j ms = true := by
    intro j hj hnt
    unfold nextTies at hnt
    rw [UInt32.toNat_and, Nat.testBit_and, Bool.and_eq_true] at hnt
    have tnat := hnt.1
    have same : m.testBit j = m.testBit (j + 1) := by
      have eq := hnx j (by omega)
      rw [hnt.2] at eq
      exact beq_iff_eq.mp eq.symm
    have hc := ht j hj tnat
    simpa [cols, same] using hc
  exact ⟨h1, h2, h3⟩

private theorem addPairs_sub (prev : List UInt32) (m : UInt32) (pairs : Array UInt32)
    (P : UInt32 → Prop) (h0 : ∀ p ∈ pairs.toList, P p)
    (h1 : ∀ r ∈ prev, P (r &&& m)) :
    ∀ p ∈ (addPairs prev m pairs).toList, P p := by
  unfold addPairs
  induction prev generalizing pairs with
  | nil => exact h0
  | cons r rs ih =>
    simp only [List.foldl_cons]
    apply ih
    · split
      · exact h0
      · intro p hp
        rw [Array.toList_push, List.mem_append, List.mem_singleton] at hp
        rcases hp with hp | rfl
        · exact h0 p hp
        · exact h1 r (by simp)
    · intro x hx; exact h1 x (by simp [hx])

private theorem maxBitsSum (k d : Nat) (ms : List Nat)
    (h : ∀ m ∈ ms, bits k m ≤ d) :
    (ms.map (bits k)).sum ≤ d * ms.length := by
  induction ms with
  | nil => simp
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at h
    have := ih h.2
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add, Nat.mul_one]
    omega

private theorem dfs_sound {k : Nat} (hk : k ≤ 12) (maxPop : Nat) :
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
      dfs (buckets k) maxPop ms.length need hiPop loMask ties prev pairs = true →
      (ms.map (bits k)).sum < need := by
  intro ms
  induction ms with
  | nil =>
    intro need _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ pass
    simpa [dfs] using pass
  | cons m rest ih =>
    intro need hiPop loMask ties pre prev pairs hdom hmax hhi hpw htDom htCols hsafe hprev hpairs pass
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
    simp only [List.length_cons, dfs] at pass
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
      stepM
    omega

theorem noCore_sound {k rows target : Nat} (hk : 1 ≤ k) (hk12 : k ≤ 12)
    (pass : noCore k rows target k = true)
    {ms : List Nat} (form : Form k ms) (len : ms.length = rows) :
    (ms.map (bits k)).sum < target := by
  subst rows
  unfold noCore at pass
  rw [Nat.min_self] at pass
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
  exact dfs_sound hk12 k ms target k 0 (initTies k) [] [] #[]
    form.domain hbits (fun m hm => ⟨hbits m hm, fun _ => Nat.zero_le m⟩)
    form.sorted htDom (fun j hj _ => form.aligned j hj)
    form.safe (by simp) (by simp) pass

end Z18Eq196.RectSearch
