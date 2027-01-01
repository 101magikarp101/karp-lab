module

public import LeapsInBounds.Statements.Zarankiewicz
meta import Lean

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace LeapsInBounds.Proofs.ZarankiewiczUpper18_202

open LeapsInBounds.Zarankiewicz

open Lean Elab Tactic in
local elab "kernel_rfl" : tactic => do
  let mvarId ← getMainGoal
  mvarId.assign (mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero]) (mkConst ``Bool) (mkConst ``true))

/-! ## Section 1: Rectangular `K_{s,t}`-Free Framework & Algebraic Bounds -/

private def HasKst (s t : ℕ) {m n : ℕ} (M : Fin m → Fin n → Bool) : Prop :=
  ∃ rows : Finset (Fin m), ∃ cols : Finset (Fin n),
    rows.card = s ∧ cols.card = t ∧ ∀ r ∈ rows, ∀ c ∈ cols, M r c = true

private def onesRect {m n : ℕ} (M : Fin m → Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun p : Fin m × Fin n => M p.1 p.2 = true).card

private def UpperRect (m n s t k : ℕ) : Prop :=
  ∀ M : Fin m → Fin n → Bool, ¬ HasKst s t M → onesRect M ≤ k

private def rowDeg {m n : ℕ} (M : Fin m → Fin n → Bool) (r : Fin m) : ℕ :=
  (Finset.univ.filter fun c : Fin n => M r c = true).card

private def colDeg {m n : ℕ} (M : Fin m → Fin n → Bool) (c : Fin n) : ℕ :=
  (Finset.univ.filter fun r : Fin m => M r c = true).card

private theorem sum_rowDeg {m n : ℕ} (M : Fin m → Fin n → Bool) :
    ∑ r : Fin m, rowDeg M r = onesRect M := by
  unfold rowDeg onesRect
  simp only [Finset.card_filter, Fintype.sum_prod_type]

private theorem sum_colDeg {m n : ℕ} (M : Fin m → Fin n → Bool) :
    ∑ c : Fin n, colDeg M c = onesRect M := by
  unfold colDeg onesRect
  simp only [Finset.card_filter, Fintype.sum_prod_type]
  exact Finset.sum_comm

private theorem rowDeg_le {m n : ℕ} (M : Fin m → Fin n → Bool) (r : Fin m) :
    rowDeg M r ≤ n := by
  calc rowDeg M r ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
    _ = n := Fintype.card_fin n

private theorem colDeg_le {m n : ℕ} (M : Fin m → Fin n → Bool) (c : Fin n) :
    colDeg M c ≤ m := by
  calc colDeg M c ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_filter_le _ _
    _ = m := Fintype.card_fin m

private theorem upperBound_of_upperRect {n t k : ℕ} (h : UpperRect n n t t k) :
    UpperBound n t k := by
  intro M hfree
  exact h M hfree

private theorem upperRect_trivial (m n s t : ℕ) : UpperRect m n s t (m * n) := by
  intro M _
  unfold onesRect
  calc (Finset.univ.filter fun p : Fin m × Fin n => M p.1 p.2 = true).card
      ≤ (Finset.univ : Finset (Fin m × Fin n)).card := Finset.card_filter_le _ _
    _ = m * n := by simp

private theorem upperRect_mono {m n s t k₁ k₂ : ℕ} (h : UpperRect m n s t k₁) (hle : k₁ ≤ k₂) :
    UpperRect m n s t k₂ := fun M hf => (h M hf).trans hle

private theorem upperRect_transpose {m n s t k : ℕ} (h : UpperRect m n s t k) :
    UpperRect n m t s k := by
  intro M hfree
  let Mt : Fin m → Fin n → Bool := fun r c => M c r
  have hft : ¬ HasKst s t Mt := by
    rintro ⟨rs, cs, hrs, hcs, hall⟩
    exact hfree ⟨cs, rs, hcs, hrs, fun c hc r hr => hall r hr c hc⟩
  have heq : onesRect M = onesRect Mt := by
    rw [← sum_rowDeg, ← sum_colDeg]
    rfl
  rw [heq]
  exact h Mt hft

/-- Deleting a row `r₀` from an `(m+1) × n` `K_{s,t}`-free matrix leaves an `m × n`
    `K_{s,t}`-free matrix with `onesRect M - rowDeg M r₀` ones. -/
private theorem delete_row_ones {m n s t k : ℕ} (h : UpperRect m n s t k)
    (M : Fin (m + 1) → Fin n → Bool) (hfree : ¬ HasKst s t M) (r₀ : Fin (m + 1)) :
    onesRect M - rowDeg M r₀ ≤ k := by
  let M' : Fin m → Fin n → Bool := fun r c => M (r₀.succAbove r) c
  have hfree' : ¬ HasKst s t M' := by
    rintro ⟨rs, cs, hrs, hcs, hall⟩
    refine hfree ⟨rs.map r₀.succAboveEmb, cs, ?_, hcs, ?_⟩
    · simp [hrs]
    · intro r hr c hc
      rcases Finset.mem_map.mp hr with ⟨r', hr', rfl⟩
      exact hall r' hr' c hc
  have hsum : onesRect M' + rowDeg M r₀ = onesRect M := by
    rw [← sum_rowDeg M', ← sum_rowDeg M]
    have hsplit := Fin.sum_univ_succAbove (fun r : Fin (m + 1) => rowDeg M r) r₀
    change ∑ r : Fin m, rowDeg M (r₀.succAbove r) + rowDeg M r₀ = ∑ r : Fin (m + 1), rowDeg M r
    omega
  have hle := h M' hfree'
  omega

private theorem delete_col_ones {m n s t k : ℕ} (h : UpperRect m n s t k)
    (M : Fin m → Fin (n + 1) → Bool) (hfree : ¬ HasKst s t M) (c₀ : Fin (n + 1)) :
    onesRect M - colDeg M c₀ ≤ k := by
  have ht := upperRect_transpose h
  let Mt : Fin (n + 1) → Fin m → Bool := fun c r => M r c
  have hft : ¬ HasKst t s Mt := by
    rintro ⟨cs, rs, hcs, hrs, hall⟩
    exact hfree ⟨rs, cs, hrs, hcs, fun r hr c hc => hall c hc r hr⟩
  have h1 := delete_row_ones ht Mt hft c₀
  have hones : onesRect Mt = onesRect M := by rw [← sum_rowDeg, ← sum_colDeg]; rfl
  have hdeg : rowDeg Mt c₀ = colDeg M c₀ := rfl
  rw [hones, hdeg] at h1
  exact h1

private theorem upperRect_rowDel {m n s t k k' : ℕ} (h : UpperRect m n s t k)
    (hstep : (k' + 1) - (k' + 1) / (m + 1) > k) :
    UpperRect (m + 1) n s t k' := by
  intro M hfree
  by_contra hgt
  push Not at hgt
  have hne : (Finset.univ : Finset (Fin (m + 1))).Nonempty := Finset.univ_nonempty
  obtain ⟨r₀, _, hmin⟩ := Finset.exists_min_image Finset.univ (rowDeg M) hne
  have hmul : (m + 1) * rowDeg M r₀ ≤ onesRect M := by
    rw [← sum_rowDeg M]
    calc (m + 1) * rowDeg M r₀
        = ∑ _r : Fin (m + 1), rowDeg M r₀ := by simp
      _ ≤ ∑ r : Fin (m + 1), rowDeg M r := Finset.sum_le_sum fun r _ => hmin r (Finset.mem_univ r)
  have hdel := delete_row_ones h M hfree r₀
  -- onesRect M - rowDeg M r₀ ≤ k, and (m+1) * rowDeg M r₀ ≤ onesRect M,
  -- so (m+1) * (onesRect M - k) ≤ (m+1) * rowDeg M r₀ ≤ onesRect M,
  -- hence m * onesRect M ≤ (m+1) * k, contradicting hstep!
  have hmul2 : (m + 1) * (onesRect M - k) ≤ onesRect M := by
    have : onesRect M - k ≤ rowDeg M r₀ := by omega
    exact (Nat.mul_le_mul_left (m + 1) this).trans hmul
  have hsub : k' + 1 - k > (k' + 1) / (m + 1) := by omega
  have hgt2 : (m + 1) * (k' + 1 - k) > k' + 1 := by
    have h1 : (k' + 1) / (m + 1) + 1 ≤ k' + 1 - k := hsub
    have h2 : (m + 1) * ((k' + 1) / (m + 1) + 1) > k' + 1 := by
      have := Nat.lt_mul_div_succ (k' + 1) (Nat.succ_pos m)
      linarith
    exact lt_of_lt_of_le h2 (Nat.mul_le_mul_left (m + 1) h1)
  have hdiv0 : 0 ≤ (k' + 1) / (m + 1) := Nat.zero_le _
  have hklt : k < k' + 1 := by omega
  have hle3 : m * onesRect M ≤ (m + 1) * k := by
    have h1 : (m + 1) * onesRect M - (m + 1) * k ≤ onesRect M := by
      rw [← Nat.mul_sub]; exact hmul2
    have h2 : k ≤ onesRect M := by omega
    have h3 : (m + 1) * k ≤ (m + 1) * onesRect M := Nat.mul_le_mul_left (m + 1) h2
    have h4 : (m + 1) * onesRect M = m * onesRect M + onesRect M := by ring
    omega
  have h4 : m * (k' + 1) ≤ m * onesRect M := Nat.mul_le_mul_left m hgt
  have h5 : (m + 1) * (k' + 1) - (m + 1) * k > k' + 1 := by
    rw [← Nat.mul_sub]; exact hgt2
  have h6 : (m + 1) * k ≤ (m + 1) * (k' + 1) := Nat.mul_le_mul_left (m + 1) (Nat.le_of_lt hklt)
  have h7 : (m + 1) * (k' + 1) = m * (k' + 1) + (k' + 1) := by ring
  omega

private theorem upperRect_colDel {m n s t k k' : ℕ} (h : UpperRect m n s t k)
    (hstep : (k' + 1) - (k' + 1) / (n + 1) > k) :
    UpperRect m (n + 1) s t k' :=
  upperRect_transpose (upperRect_rowDel (upperRect_transpose h) hstep)

/-- Row Roman bound for `K_{3,4}`-free matrices:
    `∑_r C(rowDeg M r, 4) ≤ 2 * C(n, 4)`. -/
private theorem sum_choose4_le {m n : ℕ} (M : Fin m → Fin n → Bool) (hfree : ¬ HasKst 3 4 M) :
    ∑ r : Fin m, (rowDeg M r).choose 4 ≤ 2 * n.choose 4 := by
  let N : Fin m → Finset (Fin n) := fun r => Finset.univ.filter fun c => M r c = true
  have hcardN : ∀ r, (N r).card = rowDeg M r := fun _ => rfl
  let Qs : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard 4
  have hQcard : Qs.card = n.choose 4 := by simp [Qs]
  have hlhs : ∑ r : Fin m, (rowDeg M r).choose 4 =
      ∑ r : Fin m, ∑ Q ∈ Qs, if Q ⊆ N r then 1 else 0 := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← hcardN r, ← Finset.card_powersetCard 4 (N r), Finset.card_eq_sum_ones]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext Q
    simp [Qs, Finset.mem_powersetCard, and_comm]
  rw [hlhs, Finset.sum_comm]
  calc ∑ Q ∈ Qs, ∑ r : Fin m, (if Q ⊆ N r then 1 else 0)
      ≤ ∑ Q ∈ Qs, 2 := by
        refine Finset.sum_le_sum fun Q hQ => ?_
        rw [← Finset.card_filter]
        by_contra hgt
        push Not at hgt
        obtain ⟨rs, hrs_sub, hrs_card⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hgt)
        refine hfree ⟨rs, Q, hrs_card, (Finset.mem_powersetCard.mp hQ).2, fun r hr c hc => ?_⟩
        have hrf := Finset.mem_filter.mp (hrs_sub hr)
        exact (Finset.mem_filter.mp (hrf.2 hc)).2
    _ = 2 * n.choose 4 := by simp [hQcard, mul_comm]

private theorem choose4_succ (k : ℕ) : (k + 1).choose 4 = k.choose 4 + k.choose 3 := by
  simpa [Nat.add_comm] using Nat.choose_succ_succ k 3

private theorem choose4_affine (q x : ℕ) :
    x.choose 4 + q * q.choose 3 ≥ q.choose 4 + x * q.choose 3 := by
  by_cases hle : q ≤ x
  · induction x, hle using Nat.le_induction with
    | base => omega
    | succ k hk ih =>
      have hpas := choose4_succ k
      have hmono : q.choose 3 ≤ k.choose 3 := Nat.choose_le_choose 3 hk
      have hmul : (k + 1) * q.choose 3 = k * q.choose 3 + q.choose 3 := by ring
      omega
  · have hlt : x ≤ q := by omega
    clear hle
    induction q, hlt using Nat.le_induction with
    | base => omega
    | succ k hk ih =>
      have hpas := choose4_succ k
      have hmono : k.choose 3 ≤ (k + 1).choose 3 := Nat.choose_le_choose 3 (Nat.le_succ k)
      have h2 : (k - x) * (k + 1).choose 3 ≥ (k - x) * k.choose 3 :=
        Nat.mul_le_mul_left _ hmono
      have hle_choose : x.choose 4 ≤ k.choose 4 := Nat.choose_le_choose 4 hk
      have ih' : k.choose 4 - x.choose 4 ≤ (k - x) * k.choose 3 := by
        have hx : x * k.choose 3 ≤ k * k.choose 3 := Nat.mul_le_mul_right _ hk
        rw [Nat.sub_mul]
        omega
      have hstep : (k + 1).choose 4 - x.choose 4 ≤ (k + 1 - x) * (k + 1).choose 3 := by
        rw [hpas]
        have hstep1 : k.choose 4 + k.choose 3 - x.choose 4 = (k.choose 4 - x.choose 4) + k.choose 3 := by omega
        rw [hstep1]
        have hstep2 : (k + 1 - x) * (k + 1).choose 3 = (k - x) * (k + 1).choose 3 + (k + 1).choose 3 := by
          have : k + 1 - x = (k - x) + 1 := by omega
          rw [this, Nat.add_mul, Nat.one_mul]
        rw [hstep2]
        omega
      have hx2 : x * (k + 1).choose 3 ≤ (k + 1) * (k + 1).choose 3 :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.sub_mul] at hstep
      have hle_choose2 : x.choose 4 ≤ (k + 1).choose 4 := Nat.choose_le_choose 4 (by omega)
      omega

private theorem sum_choose4_ge_minQuad {m : ℕ} (f : Fin m → ℕ) (S : ℕ) (hS : ∑ i, f i = S)
    (hm : 0 < m) :
    (m - S % m) * (S / m).choose 4 + (S % m) * (S / m + 1).choose 4 ≤ ∑ i, (f i).choose 4 := by
  set q := S / m
  set r := S % m
  have hdiv : m * q + r = S := by
    have := Nat.div_add_mod S m
    omega
  have hrlt : r < m := Nat.mod_lt S hm
  have hsum_aff : ∑ i : Fin m, (q.choose 4 + f i * q.choose 3) ≤
      ∑ i : Fin m, ((f i).choose 4 + q * q.choose 3) :=
    Finset.sum_le_sum fun i _ => choose4_affine q (f i)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, ← Finset.sum_mul, hS] at hsum_aff
  have hpas := choose4_succ q
  rw [hpas, Nat.mul_add]
  have h1 : (m - r) * q.choose 4 + r * q.choose 4 = m * q.choose 4 := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hrlt)]
  have h2 : S * q.choose 3 = m * (q * q.choose 3) + r * q.choose 3 := by
    rw [← hdiv, Nat.add_mul, Nat.mul_assoc]
  omega

private theorem upperRect_rowRoman {m n k : ℕ} (hm : 0 < m)
    (h : ((m - (k + 1) % m) * ((k + 1) / m).choose 4 + ((k + 1) % m) * ((k + 1) / m + 1).choose 4) >
         2 * n.choose 4) :
    UpperRect m n 3 4 k := by
  intro M hfree
  by_contra hgt
  push Not at hgt
  have h1 := sum_choose4_le M hfree
  -- Since minQuad is monotone in S (via choose4_affine at q = (k+1)/m!), prove directly at q = (k+1)/m:
  set q := (k + 1) / m
  set r := (k + 1) % m
  have hdiv : m * q + r = k + 1 := by have := Nat.div_add_mod (k + 1) m; omega
  have hrlt : r < m := Nat.mod_lt (k + 1) hm
  have hsum_aff : ∑ i : Fin m, (q.choose 4 + rowDeg M i * q.choose 3) ≤
      ∑ i : Fin m, ((rowDeg M i).choose 4 + q * q.choose 3) :=
    Finset.sum_le_sum fun i _ => choose4_affine q (rowDeg M i)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, ← Finset.sum_mul, sum_rowDeg] at hsum_aff
  have hpas := choose4_succ q
  rw [hpas, Nat.mul_add] at h
  have h2 : (m - r) * q.choose 4 + r * q.choose 4 = m * q.choose 4 := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hrlt)]
  have h3 : (k + 1) * q.choose 3 = m * (q * q.choose 3) + r * q.choose 3 := by
    rw [← hdiv, Nat.add_mul, Nat.mul_assoc]
  have h4 : (k + 1) * q.choose 3 ≤ onesRect M * q.choose 3 :=
    Nat.mul_le_mul_right _ hgt
  omega

/-- Neighborhood-load double-counting for `K_{4,4}`-free `n × n` matrices:
    `∑_c colDeg M c * (colDeg M c - 1) ≤ ∑_r L (rowDeg M r)`. -/
private theorem sum_colDeg_mul_pred_le {n : ℕ} (L : ℕ → ℕ)
    (hL : ∀ d ≤ n, UpperRect (n - 1) d 3 4 (L d))
    (M : Fin n → Fin n → Bool) (hfree : ¬ HasKst 4 4 M) :
    ∑ c : Fin n, colDeg M c * (colDeg M c - 1) ≤ ∑ r : Fin n, L (rowDeg M r) := by
  -- For each row r, the submatrix on (Fin n \ {r}) × N(r) is K_{3,4}-free!
  have hrow : ∀ r : Fin n,
      (∑ c ∈ Finset.univ.filter (fun c : Fin n => M r c = true), (colDeg M c - 1)) ≤
      L (rowDeg M r) := by
    intro r
    let Nr : Finset (Fin n) := Finset.univ.filter fun c : Fin n => M r c = true
    have hcardNr : Nr.card = rowDeg M r := rfl
    let eCol : Fin (rowDeg M r) ≃ {c : Fin n // c ∈ Nr} :=
      (Fintype.equivFinOfCardEq (by simp [hcardNr])).symm
    let eRow : Fin (n - 1) ≃ {r' : Fin n // r' ≠ r} :=
      (Fintype.equivFinOfCardEq (by
        have h1 : Fintype.card {r' : Fin n // r' ≠ r} = (Finset.univ.erase r).card := by
          rw [Fintype.card_subtype]
          congr 1; ext x; simp
        rw [h1, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin])).symm
    let M' : Fin (n - 1) → Fin (rowDeg M r) → Bool := fun i j => M (eRow i).1 (eCol j).1
    have hfree' : ¬ HasKst 3 4 M' := by
      rintro ⟨rs, cs, hrs, hcs, hall⟩
      let rsFull : Finset (Fin n) := insert r (rs.map ⟨fun i => (eRow i).1, fun a b hab =>
        eRow.injective (Subtype.ext hab)⟩)
      let csFull : Finset (Fin n) := cs.map ⟨fun j => (eCol j).1, fun a b hab =>
        eCol.injective (Subtype.ext hab)⟩
      have hrNotMem : r ∉ rs.map ⟨fun i => (eRow i).1, fun a b hab =>
          eRow.injective (Subtype.ext hab)⟩ := by
        simp only [Finset.mem_map, not_exists, not_and]
        intro i _ heq
        exact (eRow i).2 heq
      refine hfree ⟨rsFull, csFull, ?_, ?_, ?_⟩
      · simp [rsFull, Finset.card_insert_of_notMem hrNotMem, hrs]
      · simp [csFull, hcs]
      · intro r' hr' c' hc'
        rcases Finset.mem_map.mp hc' with ⟨j, hj, rfl⟩
        rcases Finset.mem_insert.mp hr' with rfl | hr'
        · exact (Finset.mem_filter.mp (eCol j).2).2
        · rcases Finset.mem_map.mp hr' with ⟨i, hi, rfl⟩
          exact hall i hi j hj
    have hbd := hL (rowDeg M r) (rowDeg_le M r) M' hfree'
    have hones : onesRect M' = ∑ c ∈ Nr, (colDeg M c - 1) := by
      rw [← sum_colDeg M']
      have hcol : ∀ j : Fin (rowDeg M r), colDeg M' j = colDeg M (eCol j).1 - 1 := by
        intro j
        unfold colDeg
        have hmem : r ∈ Finset.univ.filter (fun r' : Fin n => M r' (eCol j).1 = true) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact (Finset.mem_filter.mp (eCol j).2).2
        rw [← Finset.card_erase_of_mem hmem]
        refine Finset.card_bij (fun i _ => (eRow i).1) ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          simp [Finset.mem_erase, (eRow i).2]
          exact hi
        · intro a _ b _ hab
          exact eRow.injective (Subtype.ext hab)
        · intro r' hr'
          simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hr'
          refine ⟨eRow.symm ⟨r', hr'.1⟩, ?_, ?_⟩
          · simp [M', hr'.2]
          · simp
      simp_rw [hcol]
      rw [← Finset.sum_attach Nr (fun c => colDeg M c - 1)]
      exact Fintype.sum_equiv eCol (fun j => colDeg M (eCol j).1 - 1)
        (fun x => colDeg M x.1 - 1) (fun _ => rfl)
    have hbd' : ∑ c ∈ Nr, (colDeg M c - 1) ≤ L (rowDeg M r) := by rw [← hones]; exact hbd
    exact hbd'
  calc ∑ c : Fin n, colDeg M c * (colDeg M c - 1)
      = ∑ c : Fin n, ∑ r : Fin n, if M r c = true then colDeg M c - 1 else 0 := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]; rfl
    _ = ∑ r : Fin n, ∑ c : Fin n, if M r c = true then colDeg M c - 1 else 0 := Finset.sum_comm
    _ = ∑ r : Fin n, ∑ c ∈ Finset.univ.filter (fun c : Fin n => M r c = true), (colDeg M c - 1) := by
        refine Finset.sum_congr rfl fun r _ => (Finset.sum_filter _ _).symm
    _ ≤ ∑ r : Fin n, L (rowDeg M r) := Finset.sum_le_sum fun r _ => hrow r

private theorem upperBound_neighLoad {n k : ℕ} (L : ℕ → ℕ)
    (hL : ∀ d ≤ n, UpperRect (n - 1) d 3 4 (L d))
    (a b : ℤ) (ha : 0 ≤ a)
    (haff : ∀ d ≤ n, ((d * (d - 1) : ℕ) : ℤ) - (L d : ℤ) ≥ a * (d : ℤ) - b)
    (hpos : a * ((k + 1 : ℕ) : ℤ) > (n : ℤ) * b) :
    UpperBound n 4 k := by
  intro M hfree
  by_contra hgt
  push Not at hgt
  have h1 := sum_colDeg_mul_pred_le L hL M hfree
  let Mt : Fin n → Fin n → Bool := fun r c => M c r
  have hft : ¬ HasKst 4 4 Mt := by
    rintro ⟨rs, cs, hrs, hcs, hall⟩
    exact hfree ⟨cs, rs, hcs, hrs, fun c hc r hr => hall r hr c hc⟩
  have h2 := sum_colDeg_mul_pred_le L hL Mt hft
  have h2' : ∑ r : Fin n, rowDeg M r * (rowDeg M r - 1) ≤ ∑ c : Fin n, L (colDeg M c) := h2
  have htot : (∑ r : Fin n, (((rowDeg M r * (rowDeg M r - 1) : ℕ) : ℤ) - (L (rowDeg M r) : ℤ))) +
              (∑ c : Fin n, (((colDeg M c * (colDeg M c - 1) : ℕ) : ℤ) - (L (colDeg M c) : ℤ))) ≤ 0 := by
    simp only [Finset.sum_sub_distrib]
    have h1z : (∑ c : Fin n, ((colDeg M c * (colDeg M c - 1) : ℕ) : ℤ)) ≤
        ∑ r : Fin n, (L (rowDeg M r) : ℤ) := by exact_mod_cast h1
    have h2z : (∑ r : Fin n, ((rowDeg M r * (rowDeg M r - 1) : ℕ) : ℤ)) ≤
        ∑ c : Fin n, (L (colDeg M c) : ℤ) := by exact_mod_cast h2'
    linarith
  have hrow_lb : a * (onesRect M : ℤ) - (n : ℤ) * b ≤
      ∑ r : Fin n, (((rowDeg M r * (rowDeg M r - 1) : ℕ) : ℤ) - (L (rowDeg M r) : ℤ)) := by
    calc a * (onesRect M : ℤ) - (n : ℤ) * b
        = ∑ r : Fin n, (a * (rowDeg M r : ℤ) - b) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, ← sum_rowDeg M]
          simp
      _ ≤ ∑ r : Fin n, (((rowDeg M r * (rowDeg M r - 1) : ℕ) : ℤ) - (L (rowDeg M r) : ℤ)) :=
          Finset.sum_le_sum fun r _ => haff (rowDeg M r) (rowDeg_le M r)
  have hcol_lb : a * (onesRect M : ℤ) - (n : ℤ) * b ≤
      ∑ c : Fin n, (((colDeg M c * (colDeg M c - 1) : ℕ) : ℤ) - (L (colDeg M c) : ℤ)) := by
    calc a * (onesRect M : ℤ) - (n : ℤ) * b
        = ∑ c : Fin n, (a * (colDeg M c : ℤ) - b) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, ← sum_colDeg M]
          simp
      _ ≤ ∑ c : Fin n, (((colDeg M c * (colDeg M c - 1) : ℕ) : ℤ) - (L (colDeg M c) : ℤ)) :=
          Finset.sum_le_sum fun c _ => haff (colDeg M c) (colDeg_le M c)
  have hE : ((k + 1 : ℕ) : ℤ) ≤ (onesRect M : ℤ) := by exact_mod_cast hgt
  have hmul : a * ((k + 1 : ℕ) : ℤ) ≤ a * (onesRect M : ℤ) := mul_le_mul_of_nonneg_left hE ha
  linarith

/-! ## Section 2: Pure-Kernel Direct-`Nat` Verifier Definitions -/

private def c4 : Nat → Nat
  | 4 => 1 | 5 => 5 | 6 => 15 | 7 => 35 | 8 => 70
  | 9 => 126 | 10 => 210 | 11 => 330 | 12 => 495 | _ => 0

private def pow2t : Nat → Nat
  | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | 4 => 16 | 5 => 32
  | 6 => 64 | 7 => 128 | 8 => 256 | 9 => 512 | 10 => 1024 | 11 => 2048 | _ => 0

private def pow16t : Nat → Nat
  | 0 => 1 | 1 => 16 | 2 => 256 | 3 => 4096 | 4 => 65536
  | 5 => 1048576 | 6 => 16777216 | 7 => 268435456 | 8 => 4294967296
  | 9 => 68719476736 | 10 => 1099511627776 | 11 => 17592186044416
  | 12 => 281474976710656 | _ => 0

-- Base P = 65536 = 2^16 for packed column counts/capacities (ZERO overflow for all B <= 11, M <= 17!)
private def powPt : Nat → Nat
  | 0 => 1
  | 1 => 65536
  | 2 => 4294967296
  | 3 => 281474976710656
  | 4 => 18446744073709551616
  | 5 => 1208925819614629174706176
  | 6 => 79228162514264337593543950336
  | 7 => 5192296858534827628530496329220096
  | 8 => 340282366920938463463374607431768211456
  | 9 => 22300745198530623141535718272648361505980416
  | 10 => 1461501637330902918203684832716283019655932542976
  | _ => 0

private def all16t : Nat → Nat
  | 9 => 0x111111111
  | 10 => 0x1111111111
  | 11 => 0x11111111111
  | _ => 0

private def triSumt : Nat → Nat
  | 9 => 36
  | 10 => 45
  | 11 => 55
  | _ => 0

private def minQuad (rem need : Nat) : Nat :=
  match Nat.beq rem 0 with
  | true => match Nat.beq need 0 with | true => 0 | false => 1000000000
  | false =>
      match Nat.beq need 0 with
      | true => 0
      | false =>
          let q := Nat.div need rem
          let r := Nat.mod need rem
          Nat.add (Nat.mul (Nat.sub rem r) (c4 q)) (Nat.mul r (c4 (Nat.add q 1)))

private structure Mask where
  m       : Nat
  d       : Nat
  fwd16   : Nat
  rev16   : Nat
  stepFwd : Nat
  fwdP    : Nat

private def mkMaskGo (x : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Mask
  | 0, orig, d, f16, r16, sf, fp, _, _ =>
      { m := orig, d := d, fwd16 := f16, rev16 := r16, stepFwd := sf, fwdP := fp }
  | k + 1, orig, d, f16, r16, sf, fp, p16, pP =>
      let b0 := Nat.mod x 2
      let x' := Nat.div x 2
      let b1 := Nat.mod x' 2
      let step := match Nat.beq k 0 with
        | true => 0
        | false => match Nat.beq b1 1 with
          | false => 0
          | true => match Nat.beq b0 0 with | true => 1 | false => 0
      let r16' := Nat.add (Nat.mul r16 16) b0
      mkMaskGo x' k orig (Nat.add d b0) (Nat.add f16 (Nat.mul b0 p16)) r16'
        (Nat.add sf (Nat.mul step p16)) (Nat.add fp (Nat.mul b0 pP))
        (Nat.mul p16 16) (Nat.mul pP 65536)

private def mkMask (B x : Nat) : Mask := mkMaskGo x B x 0 0 0 0 0 1 1

private def genCombGo (B d : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → List Mask → List Mask
  | 0, rem, m, f16, r16, sf, fp, _, acc =>
      match Nat.beq rem 0 with
      | true => { m := m, d := d, fwd16 := f16, rev16 := r16, stepFwd := sf, fwdP := fp } :: acc
      | false => acc
  | j + 1, rem, m, f16, r16, sf, fp, prevBit, acc =>
      match Nat.ble rem (Nat.add j 1) with
      | false => acc
      | true =>
          let acc1 := match rem with
            | 0 => acc
            | rem' + 1 =>
                genCombGo B d j rem'
                  (Nat.add m (pow2t j))
                  (Nat.add f16 (pow16t j))
                  (Nat.add r16 (pow16t (Nat.sub (Nat.sub B 1) j)))
                  sf
                  (Nat.add fp (powPt j))
                  1 acc
          let sf0 := match Nat.beq prevBit 1 with
            | true => Nat.add sf (pow16t j)
            | false => sf
          genCombGo B d j rem m f16 r16 sf0 fp 0 acc1

private def genWeightsDesc (B loW hiW : Nat) : Nat → List Mask
  | 0 => []
  | fuel + 1 =>
      let d := Nat.add loW fuel
      match Nat.ble d hiW with
      | false => genWeightsDesc B loW hiW fuel
      | true => genCombGo B d B d 0 0 0 0 0 0 (genWeightsDesc B loW hiW fuel)

private def andRevGo : Nat → Nat → Nat → Nat → Nat → Nat × Nat
  | 0, _, _, cnt, r16 => (cnt, r16)
  | k + 1, a, b, cnt, r16 =>
      let bit := match Nat.beq (Nat.mod a 2) 1 with
        | false => 0
        | true => match Nat.beq (Nat.mod b 2) 1 with | true => 1 | false => 0
      andRevGo k (Nat.div a 2) (Nat.div b 2) (Nat.add cnt bit) (Nat.add (Nat.mul r16 16) bit)

private def newPairsGe (B thresh lastM : Nat) : List Mask → List Nat
  | [] => []
  | r :: rs =>
      let (cnt, r16) := andRevGo B r.m lastM 0 0
      match Nat.ble thresh cnt with
      | true => r16 :: newPairsGe B thresh lastM rs
      | false => newPairsGe B thresh lastM rs

private def anyPairGe (pow16B1 thresh yFwd : Nat) : List Nat → Bool
  | [] => false
  | pRev :: ps =>
      match Nat.ble thresh (Nat.mod (Nat.div (Nat.mul yFwd pRev) pow16B1) 16) with
      | true => true
      | false => anyPairGe pow16B1 thresh yFwd ps

private def compatPrevLoop (B pow16B1 maxPair : Nat) (y : Mask) : List Mask → Bool
  | [] => true
  | r :: rs =>
      match Nat.ble (Nat.add maxPair 1) (Nat.mod (Nat.div (Nat.mul y.fwd16 r.rev16) pow16B1) 16) with
      | true => false
      | false =>
          let (cnt, r16) := andRevGo B y.m r.m 0 0
          match Nat.ble 4 cnt with
          | false => compatPrevLoop B pow16B1 maxPair y rs
          | true =>
              let rec checkRest : List Mask → Bool
                | [] => true
                | s :: ss =>
                    match Nat.ble 4 (Nat.mod (Nat.div (Nat.mul s.fwd16 r16) pow16B1) 16) with
                    | true => false
                    | false => checkRest ss
              match checkRest rs with
              | false => false
              | true => compatPrevLoop B pow16B1 maxPair y rs

private def checkColsGo (minCol rem : Nat) : Nat → Nat → Nat → Nat → Nat → Bool × Nat × Nat × Nat
  | 0, _, defSum, reqRev, reqPop => (true, defSum, reqRev, reqPop)
  | k + 1, colPack, defSum, reqRev, reqPop =>
      let c := Nat.mod colPack 65536
      let d := Nat.sub minCol c
      match Nat.ble (Nat.add rem 1) d with
      | true => (false, 0, 0, 0)
      | false =>
          let isReq := match Nat.beq d rem with
            | false => 0
            | true => match Nat.beq d 0 with | true => 0 | false => 1
          checkColsGo minCol rem k (Nat.div colPack 65536) (Nat.add defSum d)
            (Nat.add (Nat.mul reqRev 16) isReq) (Nat.add reqPop isReq)

private def checkPoolCapGo (minCol slack : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | k + 1, colPack, capPack =>
      let c := Nat.mod colPack 65536
      let cap := Nat.mod capPack 65536
      match Nat.ble minCol (Nat.add (Nat.add c cap) slack) with
      | false => false
      | true => checkPoolCapGo minCol slack k (Nat.div colPack 65536) (Nat.div capPack 65536)

private def updateTiesGo : Nat → Nat → Nat → Nat → Nat → Nat → Nat × Nat
  | 0, _, _, nt, nr, _ => (nt, nr)
  | k + 1, ties, m, nt, nr, p2 =>
      let t := Nat.mod ties 2
      let b0 := Nat.mod m 2
      let m' := Nat.div m 2
      let b1 := Nat.mod m' 2
      let keep := match Nat.beq t 1 with
        | false => 0
        | true => match Nat.beq b0 b1 with | true => 1 | false => 0
      updateTiesGo k (Nat.div ties 2) m' (Nat.add nt (Nat.mul keep p2))
        (Nat.add (Nat.mul nr 16) keep) (Nat.mul p2 2)

private def filterPool (pow16B1 hiR loR hi lo maxPair remFull : Nat) (hasLast : Bool) (lastM lastRev : Nat)
    (newPairs : List Nat) :
    List Mask → Nat → Nat → Nat → Nat × Nat × Nat × List Mask
  | [], remSlots, maxGain, capPack => (remSlots, maxGain, capPack, [])
  | y :: ys, remSlots, maxGain, capPack =>
      match Nat.ble (Nat.add hiR 1) y.d with
      | true => filterPool pow16B1 hiR loR hi lo maxPair remFull hasLast lastM lastRev newPairs ys remSlots maxGain capPack
      | false =>
          match Nat.ble loR y.d with
          | false => (remSlots, maxGain, capPack, [])
          | true =>
              let skipLo := match Nat.beq y.d hi with
                | false => false
                | true => Nat.ble (Nat.add y.m 1) lo
              match skipLo with
              | true => filterPool pow16B1 hiR loR hi lo maxPair remFull hasLast lastM lastRev newPairs ys remSlots maxGain capPack
              | false =>
                  let ok := match hasLast with
                    | false => true
                    | true =>
                        match Nat.ble (Nat.add maxPair 1) (Nat.mod (Nat.div (Nat.mul y.fwd16 lastRev) pow16B1) 16) with
                        | true => false
                        | false => match anyPairGe pow16B1 4 y.fwd16 newPairs with | true => false | false => true
                  match ok with
                  | false => filterPool pow16B1 hiR loR hi lo maxPair remFull hasLast lastM lastRev newPairs ys remSlots maxGain capPack
                  | true =>
                      let mult := match Nat.ble 4 y.d with
                        | false => remFull
                        | true => match hasLast with
                          | false => 2
                          | true => match Nat.beq y.m lastM with | true => 1 | false => 2
                      let take := match Nat.ble remSlots mult with | true => remSlots | false => mult
                      let (rs, mg, cp, rest) := filterPool pow16B1 hiR loR hi lo maxPair remFull hasLast lastM lastRev newPairs ys
                        (Nat.sub remSlots take) (Nat.add maxGain (Nat.mul take y.d)) (Nat.add capPack (Nat.mul mult y.fwdP))
                      (rs, mg, cp, y :: rest)

private def filterRootPool (B pow16B1 hiR loR hi lo maxPair remFull : Nat) (lastM : Nat) (prev : List Mask) :
    List Mask → Nat → Nat → Nat → Nat × Nat × Nat × List Mask
  | [], remSlots, maxGain, capPack => (remSlots, maxGain, capPack, [])
  | y :: ys, remSlots, maxGain, capPack =>
      match Nat.ble (Nat.add hiR 1) y.d with
      | true => filterRootPool B pow16B1 hiR loR hi lo maxPair remFull lastM prev ys remSlots maxGain capPack
      | false =>
          match Nat.ble loR y.d with
          | false => (remSlots, maxGain, capPack, [])
          | true =>
              let skipLo := match Nat.beq y.d hi with
                | false => false
                | true => Nat.ble (Nat.add y.m 1) lo
              match skipLo with
              | true => filterRootPool B pow16B1 hiR loR hi lo maxPair remFull lastM prev ys remSlots maxGain capPack
              | false =>
                  match compatPrevLoop B pow16B1 maxPair y prev with
                  | false => filterRootPool B pow16B1 hiR loR hi lo maxPair remFull lastM prev ys remSlots maxGain capPack
                  | true =>
                      let mult := match Nat.ble 4 y.d with
                        | false => remFull
                        | true => match Nat.beq y.m lastM with | true => 1 | false => 2
                      let take := match Nat.ble remSlots mult with | true => remSlots | false => mult
                      let (rs, mg, cp, rest) := filterRootPool B pow16B1 hiR loR hi lo maxPair remFull lastM prev ys
                        (Nat.sub remSlots take) (Nat.add maxGain (Nat.mul take y.d)) (Nat.add capPack (Nat.mul mult y.fwdP))
                      (rs, mg, cp, y :: rest)

-- Unpack B-1 perm nibbles + recover last element from triSum = B*(B-1)/2!
private def unpackPermShortGo (B all16 triSum : Nat) : Nat → Nat → Nat → Nat → Bool × List Nat
  | 0, _, sum16, sumP =>
      match Nat.ble sumP triSum with
      | false => (false, [])
      | true =>
          let pLast := Nat.sub triSum sumP
          match Nat.ble B pLast with
          | true => (false, [])
          | false => (Nat.beq (Nat.add sum16 (pow16t pLast)) all16, [pow2t pLast])
  | k + 1, code, sum16, sumP =>
      let p := Nat.mod code 16
      match Nat.ble B p with
      | true => (false, [])
      | false =>
          let (ok, rest) := unpackPermShortGo B all16 triSum k (Nat.div code 16)
            (Nat.add sum16 (pow16t p)) (Nat.add sumP p)
          (ok, pow2t p :: rest)

private def applyPermMask : Nat → List Nat → Nat → Nat
  | _, [], acc => acc
  | m, p2 :: ps, acc =>
      applyPermMask (Nat.div m 2) ps (match Nat.beq (Nat.mod m 2) 1 with | true => Nat.add acc p2 | false => acc)

private def insertRow (x : Nat × Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [x]
  | y :: ys =>
      let le := match Nat.ble (Nat.add y.1 1) x.1 with
        | true => true
        | false => match Nat.beq x.1 y.1 with
          | false => false
          | true => Nat.ble x.2 y.2
      match le with
      | true => x :: y :: ys
      | false => y :: insertRow x ys

private def permAndSort (p2s : List Nat) : List Mask → List (Nat × Nat) → List (Nat × Nat)
  | [], acc => acc
  | r :: rs, acc => permAndSort p2s rs (insertRow (r.d, applyPermMask r.m p2s 0) acc)

private def lexLt : List (Nat × Nat) → List Mask → Bool
  | [], [] => false
  | (d1, m1) :: xs, r :: ys =>
      match Nat.beq d1 r.d with
      | false => Nat.ble (Nat.add r.d 1) d1
      | true =>
          match Nat.beq m1 r.m with
          | false => Nat.ble (Nat.add m1 1) r.m
          | true => lexLt xs ys
  | _, _ => false

private def revMasks : List Mask → List Mask → List Mask
  | [], acc => acc
  | x :: xs, acc => revMasks xs (x :: acc)

private def checkSymWitness (B all16 triSum permCode : Nat) (prev : List Mask) : Bool :=
  let (ok, p2s) := unpackPermShortGo B all16 triSum (Nat.sub B 1) permCode 0 0
  match ok with
  | false => false
  | true => lexLt (permAndSort p2s prev []) (revMasks prev [])

-- Packed 16-entry-per-word RLE stream: (curSkip, curWord, restWords)
private def nextSymPacked (stride : Nat) (curSkip curWord : Nat) (rest : List Nat) :
    Bool × Nat × Nat × Nat × List Nat :=
  match curSkip with
  | s + 1 => (false, 0, s, curWord, rest)
  | 0 =>
      match Nat.beq curWord 0 with
      | true =>
          match rest with
          | [] => (false, 0, 0, 0, [])
          | w :: ws =>
              let e := Nat.mod w stride
              let w' := Nat.div w stride
              let sk := Nat.mod e 256
              let v := Nat.div e 256
              match Nat.beq v 0 with
              | true => (false, 0, Nat.sub sk 1, w', ws)
              | false =>
                  match sk with
                  | 0 => (true, Nat.sub v 1, 0, w', ws)
                  | s + 1 => (false, 0, s, Nat.add (Nat.mul w' stride) (Nat.mul v 256), ws)
      | false =>
          let e := Nat.mod curWord stride
          let w' := Nat.div curWord stride
          let sk := Nat.mod e 256
          let v := Nat.div e 256
          match Nat.beq v 0 with
          | true => (false, 0, Nat.sub sk 1, w', rest)
          | false =>
              match sk with
              | 0 => (true, Nat.sub v 1, 0, w', rest)
              | s + 1 => (false, 0, s, Nat.add (Nat.mul w' stride) (Nat.mul v 256), rest)

private structure Cfg where
  B        : Nat
  all16    : Nat
  triSum   : Nat
  stride   : Nat
  pow16B1  : Nat
  pow16B2  : Nat
  minRow   : Nat
  maxRow   : Nat
  minCol   : Nat
  maxPair  : Nat
  deferCut : Nat
  maxQuad  : Nat

private def mkCfg (B minRow maxRow minCol maxPair deferCut : Nat) : Cfg := {
  B := B
  all16 := all16t B
  triSum := triSumt B
  stride := pow16t (Nat.add B 1)
  pow16B1 := pow16t (Nat.sub B 1)
  pow16B2 := pow16t (Nat.sub B 2)
  minRow := minRow
  maxRow := maxRow
  minCol := minCol
  maxPair := maxPair
  deferCut := deferCut
  maxQuad := Nat.mul 2 (c4 B)
}

private def dfsLoop (cfg : Cfg) (rem need ties tiesRev usedQ colPack prevLen : Nat)
    (prev : List Mask) (reqRev reqPop : Nat) (hasLow : Bool)
    (go : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → List Mask → List Mask → Nat → Nat → Bool → Nat → Nat → List Nat → Bool × Nat × Nat × List Nat) :
    List Mask → Nat → Nat → List Nat → Bool × Nat × Nat × List Nat
  | [], sk, cw, st => (true, sk, cw, st)
  | m :: ms, sk, cw, st =>
      match Nat.ble need (Nat.mul m.d (Nat.add rem 1)) with
      | false => (true, sk, cw, st)
      | true =>
          match Nat.beq (Nat.mod (Nat.div (Nat.mul m.fwd16 reqRev) cfg.pow16B1) 16) reqPop with
          | false => dfsLoop cfg rem need ties tiesRev usedQ colPack prevLen prev reqRev reqPop hasLow go ms sk cw st
          | true =>
              match Nat.beq (Nat.mod (Nat.div (Nat.mul m.stepFwd tiesRev) cfg.pow16B2) 16) 0 with
              | false => dfsLoop cfg rem need ties tiesRev usedQ colPack prevLen prev reqRev reqPop hasLow go ms sk cw st
              | true =>
                  let nq := Nat.add usedQ (c4 m.d)
                  match Nat.ble (Nat.add cfg.maxQuad 1) (Nat.add nq (minQuad rem (Nat.sub need m.d))) with
                  | true => dfsLoop cfg rem need ties tiesRev usedQ colPack prevLen prev reqRev reqPop hasLow go ms sk cw st
                  | false =>
                      let (nties, ntiesRev) := updateTiesGo (Nat.sub cfg.B 1) ties m.m 0 0 1
                      let (ok, sk', cw', st') := go (Nat.sub need m.d) m.d m.m nties ntiesRev nq
                        (Nat.add colPack m.fwdP) (Nat.add prevLen 1) (m :: prev) (m :: ms) m.m m.rev16 hasLow sk cw st
                      match ok with
                      | false => (false, sk', cw', st')
                      | true => dfsLoop cfg rem need ties tiesRev usedQ colPack prevLen prev reqRev reqPop hasLow go ms sk' cw' st'

private def dfs (cfg : Cfg) (rem : Nat) (need hi lo ties tiesRev usedQ colPack prevLen : Nat)
    (prev parentPool : List Mask) (hasLast : Bool) (lastM lastRev : Nat) (hasLow : Bool)
    (sk cw : Nat) (st : List Nat) : Bool × Nat × Nat × List Nat :=
  match rem with
  | 0 =>
      match Nat.beq need 0 with
      | false => (true, sk, cw, st)
      | true => (false, sk, cw, st)
  | rem + 1 =>
      let rem1 := Nat.add rem 1
      match Nat.ble (Nat.add cfg.maxQuad 1) (Nat.add usedQ (minQuad rem1 need)) with
      | true => (true, sk, cw, st)
      | false =>
          let (colOk, defSum, reqRev, reqPop) := checkColsGo cfg.minCol rem1 cfg.B colPack 0 0 0
          match colOk with
          | false => (true, sk, cw, st)
          | true =>
              match Nat.ble (Nat.add need 1) defSum with
              | true => (true, sk, cw, st)
              | false =>
                  let doSym := match Nat.ble 2 prevLen with
                    | false => false
                    | true => Nat.ble prevLen 11
                  let (cont, symOk, sk1, cw1, st1) := match doSym with
                    | false => (true, true, sk, cw, st)
                    | true =>
                        let (isSym, perm, sk', cw', st') := nextSymPacked cfg.stride sk cw st
                        match isSym with
                        | true => (false, checkSymWitness cfg.B cfg.all16 cfg.triSum perm prev, sk', cw', st')
                        | false => (true, true, sk', cw', st')
                  match cont with
                  | false => (symOk, sk1, cw1, st1)
                  | true =>
                      let loR0 := Nat.sub need (Nat.mul hi rem)
                      let loR := match Nat.ble loR0 cfg.minRow with | true => cfg.minRow | false => loR0
                      let hiR0 := Nat.sub need (Nat.mul cfg.minRow rem)
                      let hiR1 := match Nat.ble cfg.maxRow hiR0 with | true => cfg.maxRow | false => hiR0
                      let hiR := match Nat.ble hi hiR1 with | true => hi | false => hiR1
                      match Nat.ble loR hiR with
                      | false => (true, sk1, cw1, st1)
                      | true =>
                          let newPairs := match hasLast with
                            | false => []
                            | true => match prev with
                              | [] => []
                              | _ :: earlier => newPairsGe cfg.B 4 lastM earlier
                          let (rs0, mg0, cp0, hiCands) :=
                            filterPool cfg.pow16B1 hiR loR hi lo cfg.maxPair rem1 hasLast lastM lastRev newPairs parentPool rem1 0 0
                          let needLowNow := match hasLow with
                            | true => false
                            | false => Nat.ble need (Nat.mul cfg.deferCut rem1)
                          let (curHasLow, rs, mg, cp, cands) := match needLowNow with
                            | false => (hasLow, rs0, mg0, cp0, hiCands)
                            | true =>
                                let lowAll := genWeightsDesc cfg.B cfg.minRow cfg.deferCut (Nat.add (Nat.sub cfg.deferCut cfg.minRow) 1)
                                let (rs1, mg1, cp1, lowCands) :=
                                  filterRootPool cfg.B cfg.pow16B1 hiR loR hi lo cfg.maxPair rem1 lastM prev lowAll rs0 mg0 cp0
                                (true, rs1, mg1, cp1, hiCands ++ lowCands)
                          let prune := match curHasLow with
                            | true =>
                                match Nat.beq rs 0 with
                                | false => true
                                | true => match Nat.ble need mg with
                                  | false => true
                                  | true => match checkPoolCapGo cfg.minCol 0 cfg.B colPack cp with | true => false | false => true
                            | false =>
                                match Nat.ble need (Nat.add mg (Nat.mul rs cfg.deferCut)) with
                                | false => true
                                | true =>
                                    match cands with
                                    | [] => true
                                    | c0 :: _ =>
                                        let maxLow := match Nat.ble (Nat.add cfg.deferCut 1) c0.d with
                                          | true => Nat.div (Nat.sub (Nat.mul rem1 c0.d) need) (Nat.sub c0.d cfg.deferCut)
                                          | false => rem1
                                        match checkPoolCapGo cfg.minCol maxLow cfg.B colPack cp with | true => false | false => true
                          match prune with
                          | true => (true, sk1, cw1, st1)
                          | false =>
                              dfsLoop cfg rem need ties tiesRev usedQ colPack prevLen prev reqRev reqPop curHasLow
                                (fun n2 h2 l2 t2 tr2 q2 c2 pl2 p2 pp2 lm2 lr2 hl2 sk2 cw2 st2 =>
                                  dfs cfg rem n2 h2 l2 t2 tr2 q2 c2 pl2 p2 pp2 true lm2 lr2 hl2 sk2 cw2 st2)
                                cands sk1 cw1 st1
termination_by structural rem

private def dfsTopLoop (cfg : Cfg) (rem need ties tiesRev usedQ colPack prevLen : Nat)
    (prev : List Mask) (reqRev reqPop : Nat) (hasLow : Bool)
    (go : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → List Mask → List Mask → Nat → Nat → Bool → List Nat → Bool × List (List Nat) × List Nat) :
    List Mask → List Nat → Bool × List (List Nat) × List Nat
  | [], st => (true, [], st)
  | m :: ms, st =>
      match Nat.ble need (Nat.mul m.d (Nat.add rem 1)) with
      | false => (true, [], st)
      | true =>
          match Nat.beq (Nat.mod (Nat.div (Nat.mul m.fwd16 reqRev) cfg.pow16B1) 16) reqPop with
          | false => dfsTopLoop cfg rem need ties tiesRev usedQ colPack prevLen prev reqRev reqPop hasLow go ms st
          | true =>
              match Nat.beq (Nat.mod (Nat.div (Nat.mul m.stepFwd tiesRev) cfg.pow16B2) 16) 0 with
              | false => dfsTopLoop cfg rem need ties tiesRev usedQ colPack prevLen prev reqRev reqPop hasLow go ms st
              | true =>
                  let nq := Nat.add usedQ (c4 m.d)
                  match Nat.ble (Nat.add cfg.maxQuad 1) (Nat.add nq (minQuad rem (Nat.sub need m.d))) with
                  | true => dfsTopLoop cfg rem need ties tiesRev usedQ colPack prevLen prev reqRev reqPop hasLow go ms st
                  | false =>
                      let (nties, ntiesRev) := updateTiesGo (Nat.sub cfg.B 1) ties m.m 0 0 1
                      let (ok, f1, st') := go (Nat.sub need m.d) m.d m.m nties ntiesRev nq
                        (Nat.add colPack m.fwdP) (Nat.add prevLen 1) (m :: prev) (m :: ms) m.m m.rev16 hasLow st
                      match ok with
                      | false => (false, [], st')
                      | true =>
                          let (ok2, f2, st'') := dfsTopLoop cfg rem need ties tiesRev usedQ colPack prevLen prev reqRev reqPop hasLow go ms st'
                          (ok2, f1 ++ f2, st'')

private def masksToNats : List Mask → List Nat
  | [] => []
  | m :: ms => m.m :: masksToNats ms

private def dfsTop (cfg : Cfg) (rem : Nat) (need hi lo ties tiesRev usedQ colPack prevLen : Nat)
    (prev parentPool : List Mask) (hasLast : Bool) (lastM lastRev : Nat) (hasLow : Bool)
    (st : List Nat) : Bool × List (List Nat) × List Nat :=
  match rem with
  | 0 => (false, [], st)
  | rem + 1 =>
      let rem1 := Nat.add rem 1
      match Nat.ble (Nat.add cfg.maxQuad 1) (Nat.add usedQ (minQuad rem1 need)) with
      | true => (true, [], st)
      | false =>
          let (colOk, defSum, reqRev, reqPop) := checkColsGo cfg.minCol rem1 cfg.B colPack 0 0 0
          match colOk with
          | false => (true, [], st)
          | true =>
              match Nat.ble (Nat.add need 1) defSum with
              | true => (true, [], st)
              | false =>
                  let doSym := match Nat.ble 2 prevLen with
                    | false => false
                    | true => Nat.ble prevLen 11
                  let (act, symOk, st1) := match doSym with
                    | false => (0, true, st)
                    | true =>
                        match st with
                        | [] => (2, false, [])
                        | w :: st' =>
                            match Nat.beq w 0 with
                            | true => (0, true, st')
                            | false =>
                                match Nat.beq w 1 with
                                | true => (1, true, st')
                                | false => (2, checkSymWitness cfg.B cfg.all16 cfg.triSum (Nat.sub w 2) prev, st')
                  match Nat.beq act 2 with
                  | true => (symOk, [], st1)
                  | false =>
                      match Nat.beq act 1 with
                      | true => (true, [masksToNats (revMasks prev [])], st1)
                      | false =>
                          let loR0 := Nat.sub need (Nat.mul hi rem)
                          let loR := match Nat.ble loR0 cfg.minRow with | true => cfg.minRow | false => loR0
                          let hiR0 := Nat.sub need (Nat.mul cfg.minRow rem)
                          let hiR1 := match Nat.ble cfg.maxRow hiR0 with | true => cfg.maxRow | false => hiR0
                          let hiR := match Nat.ble hi hiR1 with | true => hi | false => hiR1
                          match Nat.ble loR hiR with
                          | false => (true, [], st1)
                          | true =>
                              let newPairs := match hasLast with
                                | false => []
                                | true => match prev with
                                  | [] => []
                                  | _ :: earlier => newPairsGe cfg.B 4 lastM earlier
                              let (rs0, mg0, cp0, hiCands) :=
                                filterPool cfg.pow16B1 hiR loR hi lo cfg.maxPair rem1 hasLast lastM lastRev newPairs parentPool rem1 0 0
                              let needLowNow := match hasLow with
                                | true => false
                                | false => Nat.ble need (Nat.mul cfg.deferCut rem1)
                              let (curHasLow, rs, mg, cp, cands) := match needLowNow with
                                | false => (hasLow, rs0, mg0, cp0, hiCands)
                                | true =>
                                    let lowAll := genWeightsDesc cfg.B cfg.minRow cfg.deferCut (Nat.add (Nat.sub cfg.deferCut cfg.minRow) 1)
                                    let (rs1, mg1, cp1, lowCands) :=
                                      filterRootPool cfg.B cfg.pow16B1 hiR loR hi lo cfg.maxPair rem1 lastM prev lowAll rs0 mg0 cp0
                                    (true, rs1, mg1, cp1, hiCands ++ lowCands)
                              let prune := match curHasLow with
                                | true =>
                                    match Nat.beq rs 0 with
                                    | false => true
                                    | true => match Nat.ble need mg with
                                      | false => true
                                      | true => match checkPoolCapGo cfg.minCol 0 cfg.B colPack cp with | true => false | false => true
                                | false =>
                                    match Nat.ble need (Nat.add mg (Nat.mul rs cfg.deferCut)) with
                                    | false => true
                                    | true =>
                                        match cands with
                                        | [] => true
                                        | c0 :: _ =>
                                            let maxLow := match Nat.ble (Nat.add cfg.deferCut 1) c0.d with
                                              | true => Nat.div (Nat.sub (Nat.mul rem1 c0.d) need) (Nat.sub c0.d cfg.deferCut)
                                              | false => rem1
                                            match checkPoolCapGo cfg.minCol maxLow cfg.B colPack cp with | true => false | false => true
                              match prune with
                              | true => (true, [], st1)
                              | false =>
                                  dfsTopLoop cfg rem need ties tiesRev usedQ colPack prevLen prev reqRev reqPop curHasLow
                                    (fun n2 h2 l2 t2 tr2 q2 c2 pl2 p2 pp2 lm2 lr2 hl2 s2 =>
                                      dfsTop cfg rem n2 h2 l2 t2 tr2 q2 c2 pl2 p2 pp2 true lm2 lr2 hl2 s2)
                                    cands st1
termination_by structural rem

private def listNatEq : List Nat → List Nat → Bool
  | [], [] => true
  | x :: xs, y :: ys => match Nat.beq x y with | true => listNatEq xs ys | false => false
  | _, _ => false

private def listListNatEq : List (List Nat) → List (List Nat) → Bool
  | [], [] => true
  | x :: xs, y :: ys => match listNatEq x y with | true => listListNatEq xs ys | false => false
  | _, _ => false

private def rebuildState (B : Nat) : List Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → List Mask →
    Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × List Mask
  | [], rem, need, hi, lo, ties, tiesRev, usedQ, colPack, prev =>
      (rem, need, hi, lo, ties, tiesRev, usedQ, colPack, prev)
  | x :: xs, rem, need, _, _, ties, _, usedQ, colPack, prev =>
      let mk := mkMask B x
      let (nties, ntiesRev) := updateTiesGo (Nat.sub B 1) ties x 0 0 1
      rebuildState B xs (Nat.sub rem 1) (Nat.sub need mk.d) mk.d x nties ntiesRev
        (Nat.add usedQ (c4 mk.d)) (Nat.add colPack mk.fwdP) (mk :: prev)

private def checkTop (M B W minRow maxRow minCol maxPair deferCut : Nat)
    (topCert : List Nat) (expected : List (List Nat)) : Bool :=
  let cfg := mkCfg B minRow maxRow minCol maxPair deferCut
  let initTies := Nat.sub (pow2t (Nat.sub B 1)) 1
  let initTiesRev := Nat.div (Nat.sub (pow16t (Nat.sub B 1)) 1) 15
  let hiMasks := genWeightsDesc B (Nat.add deferCut 1) maxRow (Nat.sub maxRow deferCut)
  let (ok, front, st) := dfsTop cfg M W maxRow 0 initTies initTiesRev 0 0 0 [] hiMasks false 0 0 false topCert
  match ok with
  | false => false
  | true => match st with
    | [] => listListNatEq front expected
    | _ => false

private def checkShard (M B W minRow maxRow minCol maxPair deferCut : Nat)
    (prefixRows : List Nat) (cert : List Nat) : Bool :=
  let cfg := mkCfg B minRow maxRow minCol maxPair deferCut
  let initTies := Nat.sub (pow2t (Nat.sub B 1)) 1
  let initTiesRev := Nat.div (Nat.sub (pow16t (Nat.sub B 1)) 1) 15
  let hiMasks := genWeightsDesc B (Nat.add deferCut 1) maxRow (Nat.sub maxRow deferCut)
  let (rem1, need, hi, lo, ties, tiesRev, usedQ, colPack, prev) :=
    rebuildState B prefixRows M W maxRow 0 initTies initTiesRev 0 0 []
  match rem1 with
  | 0 => false
  | rem + 1 =>
      let prevLen := prefixRows.length
      let rem1' := Nat.add rem 1
      let loR0 := Nat.sub need (Nat.mul hi rem)
      let loR := match Nat.ble loR0 cfg.minRow with | true => cfg.minRow | false => loR0
      let hiR0 := Nat.sub need (Nat.mul cfg.minRow rem)
      let hiR1 := match Nat.ble cfg.maxRow hiR0 with | true => cfg.maxRow | false => hiR0
      let hiR := match Nat.ble hi hiR1 with | true => hi | false => hiR1
      match Nat.ble loR hiR with
      | false => true
      | true =>
          let (rs0, mg0, cp0, hiCands) :=
            filterRootPool cfg.B cfg.pow16B1 hiR loR hi lo cfg.maxPair rem1' lo prev hiMasks rem1' 0 0
          let needLowNow := Nat.ble need (Nat.mul cfg.deferCut rem1')
          let (curHasLow, rs, mg, cp, cands) := match needLowNow with
            | false => (false, rs0, mg0, cp0, hiCands)
            | true =>
                let lowAll := genWeightsDesc cfg.B cfg.minRow cfg.deferCut (Nat.add (Nat.sub cfg.deferCut cfg.minRow) 1)
                let (rs1, mg1, cp1, lowCands) :=
                  filterRootPool cfg.B cfg.pow16B1 hiR loR hi lo cfg.maxPair rem1' lo prev lowAll rs0 mg0 cp0
                (true, rs1, mg1, cp1, hiCands ++ lowCands)
          let prune := match curHasLow with
            | true =>
                match Nat.beq rs 0 with
                | false => true
                | true => match Nat.ble need mg with
                  | false => true
                  | true => match checkPoolCapGo cfg.minCol 0 cfg.B colPack cp with | true => false | false => true
            | false =>
                match Nat.ble need (Nat.add mg (Nat.mul rs cfg.deferCut)) with
                | false => true
                | true =>
                    match cands with
                    | [] => true
                    | c0 :: _ =>
                        let maxLow := match Nat.ble (Nat.add cfg.deferCut 1) c0.d with
                          | true => Nat.div (Nat.sub (Nat.mul rem1' c0.d) need) (Nat.sub c0.d cfg.deferCut)
                          | false => rem1'
                        match checkPoolCapGo cfg.minCol maxLow cfg.B colPack cp with | true => false | false => true
          match prune with
          | true => match cert with | [] => true | _ => false
          | false =>
              let (_, _, reqRev, reqPop) := checkColsGo cfg.minCol rem1' cfg.B colPack 0 0 0
              let (ok, sk, cw, st) := dfsLoop cfg rem need ties tiesRev usedQ colPack prevLen prev reqRev reqPop curHasLow
                (fun n2 h2 l2 t2 tr2 q2 c2 pl2 p2 pp2 lm2 lr2 hl2 sk2 cw2 st2 =>
                  dfs cfg rem n2 h2 l2 t2 tr2 q2 c2 pl2 p2 pp2 true lm2 lr2 hl2 sk2 cw2 st2)
                cands 0 0 cert
              match ok with
              | false => false
              | true => match Nat.beq sk 0 with
                | false => false
                | true => match Nat.beq cw 0 with
                  | false => false
                  | true => match st with | [] => true | _ => false

/-! ## Section 3: Bitmask, Base-Expansion, and Verifier Primitive Soundness -/

private def bitAt (x j : ℕ) : Bool := (x / 2 ^ j) % 2 == 1

private def bitNat (x j : ℕ) : ℕ := if bitAt x j then 1 else 0

private def popB (B x : ℕ) : ℕ := ∑ j ∈ Finset.range B, bitNat x j

private def interB (B x y : ℕ) : ℕ := ∑ j ∈ Finset.range B, bitNat x j * bitNat y j

private def inter3B (B x y z : ℕ) : ℕ :=
  ∑ j ∈ Finset.range B, bitNat x j * bitNat y j * bitNat z j

private theorem bitAt_eq_true (x j : ℕ) : bitAt x j = true ↔ (x / 2 ^ j) % 2 = 1 := by
  simp [bitAt]

private theorem bitNat_le_one (x j : ℕ) : bitNat x j ≤ 1 := by
  unfold bitNat; split_ifs <;> omega

private theorem bitNat_eq_mod (x j : ℕ) : bitNat x j = (x / 2 ^ j) % 2 := by
  unfold bitNat bitAt
  have h : (x / 2 ^ j) % 2 = 0 ∨ (x / 2 ^ j) % 2 = 1 := by omega
  rcases h with h | h <;> simp [h]

private theorem bitAt_div2 (x j : ℕ) : bitAt (x / 2) j = bitAt x (j + 1) := by
  simp [bitAt, Nat.div_div_eq_div_mul, pow_succ, mul_comm]

private theorem bitNat_div2 (x j : ℕ) : bitNat (x / 2) j = bitNat x (j + 1) := by
  simp [bitNat, bitAt_div2]

private theorem bitAt_add_pow2_lt {m j k : ℕ} (hjk : j < k) :
    bitAt (m + 2 ^ k) j = bitAt m j := by
  simp only [bitAt]
  have hdvd : 2 ^ j ∣ 2 ^ k := Nat.pow_dvd_pow 2 (Nat.le_of_lt hjk)
  have hmul : 2 ^ k = 2 ^ j * 2 ^ (k - j) := by rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt hjk)]
  have h2 : 2 ∣ 2 ^ (k - j) := by
    have hpos : 1 ≤ k - j := by omega
    calc 2 = 2 ^ 1 := by simp
      _ ∣ 2 ^ (k - j) := Nat.pow_dvd_pow 2 hpos
  rw [hmul, Nat.add_mul_div_left _ _ (Nat.pos_of_ne_zero (by positivity))]
  rcases h2 with ⟨t, ht⟩
  rw [ht, Nat.add_mul_mod_self_left]

private theorem bitAt_add_pow2_self {m k : ℕ} (hm : m < 2 ^ k) :
    bitAt (m + 2 ^ k) k = true := by
  simp only [bitAt]
  have h1 : (m + 2 ^ k) / 2 ^ k = 1 := by
    rw [Nat.add_div_right _ (by positivity), Nat.div_eq_of_lt hm]
  simp [h1]

private theorem bitAt_eq_false_of_lt {m k j : ℕ} (hm : m < 2 ^ k) (hjk : k ≤ j) :
    bitAt m j = false := by
  simp only [bitAt, beq_eq_false_iff_ne]
  have hlt : m < 2 ^ j := lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) hjk)
  rw [Nat.div_eq_of_lt hlt]
  omega

private theorem mask_eq_sum_bits : ∀ k x, x < 2 ^ k →
    x = ∑ j ∈ Finset.range k, bitNat x j * 2 ^ j
  | 0, x, hx => by simp at hx; simp [hx]
  | k + 1, x, hx => by
    have hdiv : x / 2 < 2 ^ k := by
      have : 2 ^ (k + 1) = 2 ^ k * 2 := by rw [pow_succ]
      omega
    have ih := mask_eq_sum_bits k (x / 2) hdiv
    rw [Finset.sum_range_succ']
    simp only [pow_zero, mul_one, bitNat_eq_mod, Nat.div_one]
    have hshift : ∑ j ∈ Finset.range k, ((x / 2 ^ (j + 1)) % 2) * 2 ^ (j + 1) =
        (∑ j ∈ Finset.range k, bitNat (x / 2) j * 2 ^ j) * 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [bitNat_div2, bitNat_eq_mod, pow_succ, mul_assoc]
    rw [hshift, ← ih]
    omega

private theorem mask_ext {k x y : ℕ} (hx : x < 2 ^ k) (hy : y < 2 ^ k)
    (h : ∀ j < k, bitAt x j = bitAt y j) : x = y := by
  rw [mask_eq_sum_bits k x hx, mask_eq_sum_bits k y hy]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [Finset.mem_range] at hj
  simp [bitNat, h j hj]

/-- Core base-expansion digit extraction: if `base ≥ 2` and `∀ j < N, f j < base`,
    then `((∑ j < N, f j * base ^ j) / base ^ k) % base = f k` for every `k < N`. -/
private theorem sum_base_lt {base : ℕ} (hb : 2 ≤ base) :
    ∀ N (f : ℕ → ℕ), (∀ j < N, f j < base) → ∑ j ∈ Finset.range N, f j * base ^ j < base ^ N
  | 0, _, _ => by simp
  | N + 1, f, hf => by
    rw [Finset.sum_range_succ]
    have ih := sum_base_lt hb N f (fun j hj => hf j (Nat.lt_succ_of_lt hj))
    have hlast : f N ≤ base - 1 := Nat.le_sub_one_of_lt (hf N (Nat.lt_succ_self N))
    have hmul : f N * base ^ N ≤ (base - 1) * base ^ N := Nat.mul_le_mul_right _ hlast
    have hpow : (base - 1) * base ^ N + base ^ N = base ^ (N + 1) := by
      rw [pow_succ']
      have : (base - 1) * base ^ N + 1 * base ^ N = base * base ^ N := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      linarith
    omega

private theorem sum_base_div_mod {base : ℕ} (hb : 2 ≤ base) {N k : ℕ} (hk : k < N)
    (f : ℕ → ℕ) (hf : ∀ j < N, f j < base) :
    (∑ j ∈ Finset.range N, f j * base ^ j) / base ^ k % base = f k := by
  have hsplit : ∑ j ∈ Finset.range N, f j * base ^ j =
      (∑ j ∈ Finset.range k, f j * base ^ j) +
      (f k + (∑ t ∈ Finset.range (N - k - 1), f (k + 1 + t) * base ^ t) * base) * base ^ k := by
    have h1 : N = k + (N - k) := by omega
    rw [h1, Finset.sum_range_add]
    congr 1
    have hpos : N - k = (N - k - 1) + 1 := by omega
    rw [hpos, Finset.sum_range_succ']
    simp only [Nat.add_zero]
    rw [add_mul, add_comm]
    congr 1
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr (by congr 1; omega) fun t _ => ?_
    have hexp : k + (t + 1) = k + 1 + t := by omega
    rw [hexp, mul_assoc, mul_assoc]
    congr 1
    have : base ^ (k + 1 + t) = base ^ t * (base * base ^ k) := by
      rw [← pow_succ', ← pow_add]; congr 1; omega
    exact this
  rw [hsplit]
  have hlow : ∑ j ∈ Finset.range k, f j * base ^ j < base ^ k :=
    sum_base_lt hb k f (fun j hj => hf j (lt_trans hj hk))
  have hbpos : 0 < base ^ k := Nat.pos_of_ne_zero (by positivity)
  rw [Nat.add_mul_div_right _ _ hbpos, Nat.div_eq_of_lt hlow, Nat.zero_add]
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hf k hk)]

/-- Convolution digit lemma: multiplying a forward base-`base` 0/1 vector by a reversed
    base-`base` 0/1 vector extracts the exact dot product at digit `B - 1` whenever `B < base`. -/
private theorem conv_base_digit {base B : ℕ} (hb : 2 ≤ base) (hB : 0 < B) (hBb : B < base)
    (a b : ℕ → ℕ) (ha : ∀ j < B, a j ≤ 1) (hbv : ∀ j < B, b j ≤ 1) :
    ((∑ i ∈ Finset.range B, a i * base ^ i) *
     (∑ j ∈ Finset.range B, b j * base ^ (B - 1 - j))) / base ^ (B - 1) % base =
    ∑ j ∈ Finset.range B, a j * b j := by
  let c : ℕ → ℕ := fun k =>
    ∑ i ∈ Finset.range B, ∑ j ∈ Finset.range B, if i + (B - 1 - j) = k then a i * b j else 0
  have hprod : (∑ i ∈ Finset.range B, a i * base ^ i) *
      (∑ j ∈ Finset.range B, b j * base ^ (B - 1 - j)) =
      ∑ k ∈ Finset.range (2 * B - 1), c k * base ^ k := by
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    have hstep : ∀ i ∈ Finset.range B, ∀ j ∈ Finset.range B,
        a i * base ^ i * (b j * base ^ (B - 1 - j)) =
        ∑ k ∈ Finset.range (2 * B - 1), (if i + (B - 1 - j) = k then a i * b j else 0) * base ^ k := by
      intro i hi j hj
      simp only [Finset.mem_range] at hi hj
      have hmem : i + (B - 1 - j) ∈ Finset.range (2 * B - 1) := by
        simp only [Finset.mem_range]; omega
      rw [Finset.sum_eq_single (i + (B - 1 - j))]
      · simp only [↓reduceIte]
        rw [pow_add]; ring
      · intro k _ hne; simp [hne.symm]
      · intro hnot; exact absurd hmem hnot
    calc ∑ i ∈ Finset.range B, ∑ j ∈ Finset.range B, a i * base ^ i * (b j * base ^ (B - 1 - j))
        = ∑ i ∈ Finset.range B, ∑ j ∈ Finset.range B,
            ∑ k ∈ Finset.range (2 * B - 1), (if i + (B - 1 - j) = k then a i * b j else 0) * base ^ k := by
          refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hstep i hi j hj
      _ = ∑ k ∈ Finset.range (2 * B - 1), c k * base ^ k := by
          simp_rw [c, Finset.sum_mul]
          calc ∑ i ∈ Finset.range B, ∑ j ∈ Finset.range B,
                ∑ k ∈ Finset.range (2 * B - 1), (if i + (B - 1 - j) = k then a i * b j else 0) * base ^ k
              = ∑ i ∈ Finset.range B, ∑ k ∈ Finset.range (2 * B - 1),
                  ∑ j ∈ Finset.range B, (if i + (B - 1 - j) = k then a i * b j else 0) * base ^ k :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ k ∈ Finset.range (2 * B - 1), ∑ i ∈ Finset.range B,
                  ∑ j ∈ Finset.range B, (if i + (B - 1 - j) = k then a i * b j else 0) * base ^ k :=
                Finset.sum_comm
  have hc_lt : ∀ k < 2 * B - 1, c k < base := by
    intro k _
    have hle : c k ≤ B := by
      calc c k ≤ ∑ i ∈ Finset.range B, 1 := by
            refine Finset.sum_le_sum fun i hi => ?_
            simp only [Finset.mem_range] at hi
            by_cases hex : ∃ j < B, i + (B - 1 - j) = k
            · rcases hex with ⟨j₀, hj₀, hjk⟩
              rw [Finset.sum_eq_single j₀]
              · simp only [hjk, ↓reduceIte]
                have := Nat.mul_le_mul (ha i hi) (hbv j₀ hj₀)
                simpa using this
              · intro j hj hne
                simp only [Finset.mem_range] at hj
                have : i + (B - 1 - j) ≠ k := by omega
                simp [this]
              · intro hnot; exact absurd (Finset.mem_range.mpr hj₀) hnot
            · push Not at hex
              have hz : ∀ j ∈ Finset.range B, (if i + (B - 1 - j) = k then a i * b j else 0) = 0 := by
                intro j hj; simp [hex j (Finset.mem_range.mp hj)]
              rw [Finset.sum_eq_zero hz]; omega
        _ = B := by simp
    exact lt_of_le_of_lt hle hBb
  have hmid : c (B - 1) = ∑ j ∈ Finset.range B, a j * b j := by
    simp only [c]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [Finset.mem_range] at hi
    rw [Finset.sum_eq_single i]
    · have : i + (B - 1 - i) = B - 1 := by omega
      simp [this]
    · intro j hj hne
      simp only [Finset.mem_range] at hj
      have : i + (B - 1 - j) ≠ B - 1 := by omega
      simp [this]
    · intro hnot; exact absurd (Finset.mem_range.mpr hi) hnot
  rw [hprod, sum_base_div_mod hb (by omega) c hc_lt, hmid]

private theorem pow2t_eq (j : ℕ) (hj : j ≤ 11) : pow2t j = 2 ^ j := by
  interval_cases j <;> rfl

private theorem pow16t_eq (j : ℕ) (hj : j ≤ 12) : pow16t j = 16 ^ j := by
  interval_cases j <;> rfl

private theorem powPt_eq (j : ℕ) (hj : j ≤ 10) : powPt j = 65536 ^ j := by
  interval_cases j <;> rfl

private theorem c4_eq (n : ℕ) (hn : n ≤ 12) : c4 n = n.choose 4 := by
  interval_cases n <;> rfl

private theorem all16t_eq {B : ℕ} (hB : B = 9 ∨ B = 10 ∨ B = 11) :
    all16t B = ∑ j ∈ Finset.range B, 1 * 16 ^ j := by
  rcases hB with rfl | rfl | rfl <;> decide

private theorem triSumt_eq {B : ℕ} (hB : B = 9 ∨ B = 10 ∨ B = 11) :
    triSumt B = ∑ j ∈ Finset.range B, j := by
  rcases hB with rfl | rfl | rfl <;> decide

/-- Exact specification of a `Mask` relative to width `B`. -/
private structure MaskOK (B : ℕ) (mk : Mask) : Prop where
  hlt    : mk.m < 2 ^ B
  hd     : mk.d = popB B mk.m
  hfwd16 : mk.fwd16 = ∑ j ∈ Finset.range B, bitNat mk.m j * 16 ^ j
  hrev16 : mk.rev16 = ∑ j ∈ Finset.range B, bitNat mk.m j * 16 ^ (B - 1 - j)
  hstep  : mk.stepFwd = ∑ j ∈ Finset.range (B - 1),
             (if !bitAt mk.m j && bitAt mk.m (j + 1) then 1 else 0) * 16 ^ j
  hfwdP  : mk.fwdP = ∑ j ∈ Finset.range B, bitNat mk.m j * 65536 ^ j

private theorem dot16_eq_interB {B : ℕ} (hB0 : 0 < B) (hB11 : B ≤ 11)
    {y r : Mask} (hy : MaskOK B y) (hr : MaskOK B r) :
    Nat.mod (Nat.div (Nat.mul y.fwd16 r.rev16) (pow16t (Nat.sub B 1))) 16 = interB B y.m r.m := by
  change (y.fwd16 * r.rev16) / pow16t (B - 1) % 16 = interB B y.m r.m
  rw [hy.hfwd16, hr.hrev16, pow16t_eq (B - 1) (by omega)]
  exact conv_base_digit (by omega) hB0 (by omega) (bitNat y.m) (bitNat r.m)
    (fun j _ => bitNat_le_one y.m j) (fun j _ => bitNat_le_one r.m j)

private theorem andRevGo_spec :
    ∀ k a b cnt r16,
      andRevGo k a b cnt r16 =
        (cnt + ∑ j ∈ Finset.range k, bitNat a j * bitNat b j,
         r16 * 16 ^ k + ∑ j ∈ Finset.range k, (bitNat a j * bitNat b j) * 16 ^ (k - 1 - j))
  | 0, a, b, cnt, r16 => by simp [andRevGo]
  | k + 1, a, b, cnt, r16 => by
    unfold andRevGo
    have hbit : (match Nat.beq (Nat.mod a 2) 1 with
        | false => 0
        | true => match Nat.beq (Nat.mod b 2) 1 with | true => 1 | false => 0) =
        bitNat a 0 * bitNat b 0 := by
      change (match Nat.beq (a % 2) 1 with
        | false => 0
        | true => match Nat.beq (b % 2) 1 with | true => 1 | false => 0) = _
      simp only [bitNat_eq_mod, pow_zero, Nat.div_one]
      have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
      have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
      rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb]
    simp only [hbit]
    change andRevGo k (a / 2) (b / 2) (cnt + bitNat a 0 * bitNat b 0)
        (r16 * 16 + bitNat a 0 * bitNat b 0) = _
    rw [andRevGo_spec k (a / 2) (b / 2)]
    apply Prod.ext
    · rw [Finset.sum_range_succ']
      simp_rw [bitNat_div2]
      omega
    · simp only [Nat.add_sub_cancel]
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero]
      have hshift : ∑ j ∈ Finset.range k, (bitNat (a / 2) j * bitNat (b / 2) j) * 16 ^ (k - 1 - j) =
          ∑ j ∈ Finset.range k, (bitNat a (j + 1) * bitNat b (j + 1)) * 16 ^ (k - (j + 1)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [bitNat_div2, bitNat_div2]
        have : k - 1 - j = k - (j + 1) := by omega
        rw [this]
      rw [hshift]
      have hpow : 16 ^ (k + 1) = 16 * 16 ^ k := by rw [pow_succ']
      rw [hpow]; ring

private theorem andRevGo_zero (B a b : ℕ) :
    andRevGo B a b 0 0 =
      (interB B a b, ∑ j ∈ Finset.range B, (bitNat a j * bitNat b j) * 16 ^ (B - 1 - j)) := by
  simpa [interB] using andRevGo_spec B a b 0 0

private theorem dot16_andRev_eq_inter3B {B : ℕ} (hB0 : 0 < B) (hB11 : B ≤ 11)
    {y : Mask} (hy : MaskOK B y) (a b : ℕ) :
    Nat.mod (Nat.div (Nat.mul y.fwd16 (andRevGo B a b 0 0).2) (pow16t (Nat.sub B 1))) 16 =
      inter3B B y.m a b := by
  change (y.fwd16 * (andRevGo B a b 0 0).2) / pow16t (B - 1) % 16 = inter3B B y.m a b
  rw [hy.hfwd16, (andRevGo_zero B a b), pow16t_eq (B - 1) (by omega)]
  have h := conv_base_digit (base := 16) (B := B) (by omega) hB0 (by omega)
    (bitNat y.m) (fun j => bitNat a j * bitNat b j)
    (fun j _ => bitNat_le_one y.m j)
    (fun j _ => by have := Nat.mul_le_mul (bitNat_le_one a j) (bitNat_le_one b j); simpa using this)
  simpa [inter3B, mul_assoc] using h

private theorem mkMaskGo_spec (B : ℕ) :
    ∀ k x orig d f16 r16 sf fp i,
      k + i = B →
      x = orig / 2 ^ i →
      orig < 2 ^ B →
      mkMaskGo x k orig d f16 r16 sf fp (16 ^ i) (65536 ^ i) =
        { m := orig
          d := d + ∑ t ∈ Finset.range k, bitNat orig (i + t)
          fwd16 := f16 + ∑ t ∈ Finset.range k, bitNat orig (i + t) * 16 ^ (i + t)
          rev16 := r16 * 16 ^ k + ∑ t ∈ Finset.range k, bitNat orig (i + t) * 16 ^ (k - 1 - t)
          stepFwd := sf + ∑ t ∈ Finset.range k,
              (if i + t + 1 < B ∧ !bitAt orig (i + t) && bitAt orig (i + t + 1) then 1 else 0) * 16 ^ (i + t)
          fwdP := fp + ∑ t ∈ Finset.range k, bitNat orig (i + t) * 65536 ^ (i + t) }
  | 0, x, orig, d, f16, r16, sf, fp, i, _, _, _ => by
      simp [mkMaskGo]
  | k + 1, x, orig, d, f16, r16, sf, fp, i, hki, hx, horig => by
      unfold mkMaskGo
      have hb0 : Nat.mod x 2 = bitNat orig i := by
        rw [hx, bitNat_eq_mod]; rfl
      have hx' : Nat.div x 2 = orig / 2 ^ (i + 1) := by
        rw [hx]; change orig / 2 ^ i / 2 = orig / 2 ^ (i + 1)
        rw [Nat.div_div_eq_div_mul, pow_succ]
      have hb1 : Nat.mod (Nat.div x 2) 2 = bitNat orig (i + 1) := by
        rw [hx', bitNat_eq_mod]; rfl
      have hstep : (match Nat.beq k 0 with
          | true => 0
          | false => match Nat.beq (Nat.mod (Nat.div x 2) 2) 1 with
            | false => 0
            | true => match Nat.beq (Nat.mod x 2) 0 with | true => 1 | false => 0) =
          if i + 0 + 1 < B ∧ !bitAt orig (i + 0) && bitAt orig (i + 0 + 1) then 1 else 0 := by
        rw [hb0, hb1]
        cases k with
        | zero => simp [show ¬ (i + 0 + 1 < B) by omega]
        | succ k' =>
          have hlt : i + 0 + 1 < B := by omega
          change (match Nat.beq (bitNat orig (i + 1)) 1 with
            | false => 0
            | true => match Nat.beq (bitNat orig i) 0 with | true => 1 | false => 0) = _
          simp only [hlt, true_and, Nat.add_zero]
          cases h0 : bitAt orig i <;> cases h1 : bitAt orig (i + 1) <;> simp [bitNat, h0, h1]
      have hp16 : Nat.mul (16 ^ i) 16 = 16 ^ (i + 1) := by change 16 ^ i * 16 = 16 ^ (i + 1); rw [pow_succ]
      have hpP : Nat.mul (65536 ^ i) 65536 = 65536 ^ (i + 1) := by
        change 65536 ^ i * 65536 = 65536 ^ (i + 1); rw [pow_succ]
      dsimp only
      rw [hstep, hb0, hp16, hpP]
      rw [mkMaskGo_spec B k (Nat.div x 2) orig _ _ _ _ _ (i + 1) (by omega) hx' horig]
      congr 1
      · rw [Finset.sum_range_succ']
        have h1 : ∑ t ∈ Finset.range k, bitNat orig (i + 1 + t) =
            ∑ t ∈ Finset.range k, bitNat orig (i + (t + 1)) :=
          Finset.sum_congr rfl fun t _ => by congr 1; omega
        rw [h1]; change d + bitNat orig i + _ = _; simp only [Nat.add_zero]; omega
      · rw [Finset.sum_range_succ']
        have h1 : ∑ t ∈ Finset.range k, bitNat orig (i + 1 + t) * 16 ^ (i + 1 + t) =
            ∑ t ∈ Finset.range k, bitNat orig (i + (t + 1)) * 16 ^ (i + (t + 1)) :=
          Finset.sum_congr rfl fun t _ => by simp only [Nat.add_assoc, Nat.add_comm 1 t]
        rw [h1]; change f16 + bitNat orig i * 16 ^ i + _ = _; simp only [Nat.add_zero]; ring
      · rw [Finset.sum_range_succ']; simp only [Nat.add_zero, Nat.add_sub_cancel, Nat.sub_zero]
        have h1 : ∑ t ∈ Finset.range k, bitNat orig (i + 1 + t) * 16 ^ (k - 1 - t) =
            ∑ t ∈ Finset.range k, bitNat orig (i + (t + 1)) * 16 ^ (k - (t + 1)) :=
          Finset.sum_congr rfl fun t _ => by
            have e1 : i + 1 + t = i + (t + 1) := by omega
            have e2 : k - 1 - t = k - (t + 1) := by omega
            rw [e1, e2]
        rw [h1]
        change (r16 * 16 + bitNat orig i) * 16 ^ k + _ = r16 * 16 ^ (k + 1) + _
        rw [pow_succ']; ring
      · rw [Finset.sum_range_succ']
        have h1 : ∑ t ∈ Finset.range k,
            (if i + 1 + t + 1 < B ∧ !bitAt orig (i + 1 + t) && bitAt orig (i + 1 + t + 1) then 1 else 0) * 16 ^ (i + 1 + t) =
            ∑ t ∈ Finset.range k,
            (if i + (t + 1) + 1 < B ∧ !bitAt orig (i + (t + 1)) && bitAt orig (i + (t + 1) + 1) then 1 else 0) * 16 ^ (i + (t + 1)) :=
          Finset.sum_congr rfl fun t _ => by simp only [Nat.add_assoc, Nat.add_comm 1 t]
        rw [h1]
        change sf + (if i + 0 + 1 < B ∧ !bitAt orig (i + 0) && bitAt orig (i + 0 + 1) then 1 else 0) * 16 ^ i + _ = _
        simp only [Nat.add_zero]; ring
      · rw [Finset.sum_range_succ']
        have h1 : ∑ t ∈ Finset.range k, bitNat orig (i + 1 + t) * 65536 ^ (i + 1 + t) =
            ∑ t ∈ Finset.range k, bitNat orig (i + (t + 1)) * 65536 ^ (i + (t + 1)) :=
          Finset.sum_congr rfl fun t _ => by simp only [Nat.add_assoc, Nat.add_comm 1 t]
        rw [h1]; change fp + bitNat orig i * 65536 ^ i + _ = _; simp only [Nat.add_zero]; ring

private theorem mkMask_ok {B x : ℕ} (hx : x < 2 ^ B) :
    MaskOK B (mkMask B x) ∧ (mkMask B x).m = x := by
  have h := mkMaskGo_spec B B x x 0 0 0 0 0 0 (by omega) (by simp) hx
  simp only [pow_zero] at h
  unfold mkMask
  rw [h]
  refine ⟨⟨hx, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩
  · simp [popB]
  · simp
  · simp
  · cases B with
    | zero => simp
    | succ b =>
      simp only [Nat.add_sub_cancel, Nat.zero_add]
      rw [Finset.sum_range_succ]
      have hlast : ¬ (b + 1 < b + 1) := by omega
      simp only [hlast, false_and, ↓reduceIte, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun t ht => ?_
      simp only [Finset.mem_range] at ht
      have hlt : t + 1 < b + 1 := by omega
      simp [hlt]
  · simp

private theorem genCombGo_spec (B d : ℕ) (hB11 : B ≤ 11) :
    ∀ j rem m f16 r16 sf fp prevBit acc,
      j ≤ B →
      m < 2 ^ B →
      (∀ t < j, bitAt m t = false) →
      (j < B → bitNat m j = prevBit) →
      (j = B → prevBit = 0) →
      popB B m + rem = d →
      f16 = ∑ t ∈ Finset.range B, bitNat m t * 16 ^ t →
      r16 = ∑ t ∈ Finset.range B, bitNat m t * 16 ^ (B - 1 - t) →
      sf = ∑ t ∈ Finset.range (B - 1),
             (if j ≤ t ∧ !bitAt m t && bitAt m (t + 1) then 1 else 0) * 16 ^ t →
      fp = ∑ t ∈ Finset.range B, bitNat m t * 65536 ^ t →
      (∀ mk ∈ acc, MaskOK B mk ∧ mk.d = d) →
      (∀ mk ∈ genCombGo B d j rem m f16 r16 sf fp prevBit acc, MaskOK B mk ∧ mk.d = d) ∧
      (∀ x < 2 ^ B, popB B x = d →
        (∀ t, j ≤ t → t < B → bitAt x t = bitAt m t) →
        ∃ mk ∈ genCombGo B d j rem m f16 r16 sf fp prevBit acc, mk.m = x)
  | 0, rem, m, f16, r16, sf, fp, prevBit, acc, hjB, hm, _, _, _, hpop, hf16, hr16, hsf, hfp, hacc => by
      unfold genCombGo
      by_cases hrem : rem = 0
      · subst hrem
        simp only
        have hok : MaskOK B { m := m, d := d, fwd16 := f16, rev16 := r16, stepFwd := sf, fwdP := fp } := by
          refine ⟨hm, by dsimp; omega, hf16, hr16, ?_, hfp⟩
          dsimp only
          rw [hsf]; refine Finset.sum_congr rfl fun t _ => by simp
        constructor
        · intro mk hmk
          rcases List.mem_cons.mp hmk with rfl | hmk
          · exact ⟨hok, rfl⟩
          · exact hacc mk hmk
        · intro x hx _ hagree
          have hxm : x = m := mask_ext hx hm (fun t ht => hagree t (Nat.zero_le t) ht)
          exact ⟨_, List.mem_cons_self .., hxm.symm⟩
      · have hne : Nat.beq rem 0 = false := by cases rem with | zero => exact absurd rfl hrem | succ _ => rfl
        simp only [hne]
        refine ⟨hacc, fun x hx hpx hagree => ?_⟩
        have hxm : x = m := mask_ext hx hm (fun t ht => hagree t (Nat.zero_le t) ht)
        subst hxm
        omega
  | j + 1, rem, m, f16, r16, sf, fp, prevBit, acc, hjB, hm, hlow, hpb, hpbB, hpop, hf16, hr16, hsf, hfp, hacc => by
      unfold genCombGo
      by_cases hle : rem ≤ j + 1
      · have hble : Nat.ble rem (Nat.add j 1) = true := by simpa [Nat.ble_eq] using hle
        simp only [hble]
        have hlt_j : j < B := by omega
        -- Check branch 1 (bit j = 1, when rem = rem' + 1)
        have hacc1 : (∀ mk ∈ (match rem with
            | 0 => acc
            | rem' + 1 =>
                genCombGo B d j rem'
                  (Nat.add m (pow2t j))
                  (Nat.add f16 (pow16t j))
                  (Nat.add r16 (pow16t (Nat.sub (Nat.sub B 1) j)))
                  sf
                  (Nat.add fp (powPt j))
                  1 acc), MaskOK B mk ∧ mk.d = d) ∧
            (∀ x < 2 ^ B, popB B x = d → bitAt x j = true →
              (∀ t, j + 1 ≤ t → t < B → bitAt x t = bitAt m t) →
              ∃ mk ∈ (match rem with
                | 0 => acc
                | rem' + 1 =>
                    genCombGo B d j rem'
                      (Nat.add m (pow2t j))
                      (Nat.add f16 (pow16t j))
                      (Nat.add r16 (pow16t (Nat.sub (Nat.sub B 1) j)))
                      sf
                      (Nat.add fp (powPt j))
                      1 acc), mk.m = x) := by
          cases rem with
          | zero =>
            refine ⟨hacc, fun x hx hpx hxj hagree => ?_⟩
            -- popB B x >= popB B m + 1 > d, contradiction!
            have hge : popB B m + 1 ≤ popB B x := by
              unfold popB
              have hsplit : ∀ f : ℕ → ℕ, ∑ t ∈ Finset.range B, f t =
                  ∑ t ∈ (Finset.range B).filter (fun t => j + 1 ≤ t), f t +
                  ∑ t ∈ (Finset.range B).filter (fun t => ¬ j + 1 ≤ t), f t :=
                fun f => (Finset.sum_filter_add_sum_filter_not _ _ _).symm
              rw [hsplit (bitNat m), hsplit (bitNat x)]
              have heq1 : ∑ t ∈ (Finset.range B).filter (fun t => j + 1 ≤ t), bitNat m t =
                  ∑ t ∈ (Finset.range B).filter (fun t => j + 1 ≤ t), bitNat x t := by
                refine Finset.sum_congr rfl fun t ht => ?_
                simp only [Finset.mem_filter, Finset.mem_range] at ht
                simp [bitNat, hagree t ht.2 ht.1]
              have hz : ∑ t ∈ (Finset.range B).filter (fun t => ¬ j + 1 ≤ t), bitNat m t = 0 := by
                refine Finset.sum_eq_zero fun t ht => ?_
                simp only [Finset.mem_filter, Finset.mem_range] at ht
                simp [bitNat, hlow t (by omega)]
              have h1 : 1 ≤ ∑ t ∈ (Finset.range B).filter (fun t => ¬ j + 1 ≤ t), bitNat x t := by
                have hjmem : j ∈ (Finset.range B).filter (fun t => ¬ j + 1 ≤ t) := by
                  simp [hlt_j]
                calc 1 = bitNat x j := by simp [bitNat, hxj]
                  _ ≤ ∑ t ∈ (Finset.range B).filter (fun t => ¬ j + 1 ≤ t), bitNat x t :=
                      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hjmem
              omega
            omega
          | succ rem' =>
            let m1 := m + 2 ^ j
            have hm1_eq : Nat.add m (pow2t j) = m1 := by
              change m + pow2t j = m + 2 ^ j; rw [pow2t_eq j (by omega)]
            -- Since bitAt m t = false for all t <= j, m = q * 2^(j+1), so m + 2^j < 2^B and bits are exact!
            have hm_div : 2 ^ (j + 1) ∣ m := by
              have hsum := mask_eq_sum_bits B m hm
              rw [hsum]
              refine Finset.dvd_sum fun t ht => ?_
              simp only [Finset.mem_range] at ht
              by_cases htlt : t < j + 1
              · simp [bitNat, hlow t htlt]
              · exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 (by omega)) _
            rcases hm_div with ⟨q, hq⟩
            have hm1_lt : m1 < 2 ^ B := by
              have hpow : 2 ^ B = 2 ^ (j + 1) * 2 ^ (B - (j + 1)) := by
                rw [← pow_add, Nat.add_sub_of_le (by omega)]
              have hqlt : q < 2 ^ (B - (j + 1)) := by
                have hpos : 0 < 2 ^ (j + 1) := by positivity
                nlinarith
              have hpow2 : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [pow_succ]; ring
              have hq1 : q + 1 ≤ 2 ^ (B - (j + 1)) := hqlt
              have hposj : 0 < 2 ^ j := by positivity
              have hmul : 2 ^ (j + 1) * (q + 1) ≤ 2 ^ (j + 1) * 2 ^ (B - (j + 1)) :=
                Nat.mul_le_mul_left _ hq1
              have hmul2 : 2 ^ (j + 1) * (q + 1) = 2 ^ (j + 1) * q + 2 ^ (j + 1) := by ring
              change m + 2 ^ j < 2 ^ B
              omega
            have hm1_bit : ∀ t < B, bitAt m1 t = (if t = j then true else bitAt m t) := by
              intro t ht
              have hpow2 : 2 ^ (j + 1) = 2 ^ j * 2 := by rw [pow_succ]
              simp only [bitAt, m1, hq]
              by_cases htj : t = j
              · subst htj
                have h1 : 2 ^ t * 2 * q + 2 ^ t = 2 ^ t * (2 * q + 1) := by ring
                rw [hpow2, h1, Nat.mul_div_cancel_left _ (by positivity)]
                simp [Nat.add_mod]
              · simp only [htj, ↓reduceIte]
                by_cases htlt : t < j
                · have hd2 : 2 ^ (t + 1) ∣ 2 ^ j := Nat.pow_dvd_pow 2 (by omega)
                  rcases hd2 with ⟨u, hu⟩
                  have h1 : (2 ^ (j + 1) * q + 2 ^ j) / 2 ^ t % 2 = 0 := by
                    have h2 : 2 ^ (j + 1) * q + 2 ^ j = 2 ^ t * (2 * (u * (2 * q + 1))) := by
                      rw [hpow2, hu, pow_succ]; ring
                    rw [h2, Nat.mul_div_cancel_left _ (by positivity)]; omega
                  have h0 : (2 ^ (j + 1) * q) / 2 ^ t % 2 = 0 := by
                    have h2 : 2 ^ (j + 1) * q = 2 ^ t * (2 * (2 * u * q)) := by
                      rw [hpow2, hu, pow_succ]; ring
                    rw [h2, Nat.mul_div_cancel_left _ (by positivity)]; omega
                  simp [h1, h0]
                · have hgt : j + 1 ≤ t := by omega
                  have hdv : 2 ^ (j + 1) ∣ 2 ^ t := Nat.pow_dvd_pow 2 hgt
                  rcases hdv with ⟨u, hu⟩
                  have hdiv1 : (2 ^ (j + 1) * q + 2 ^ j) / 2 ^ t = (2 ^ (j + 1) * q) / 2 ^ t := by
                    rw [hu, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
                    congr 1
                    have hlt2 : 2 ^ j < 2 ^ (j + 1) := Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self j)
                    rw [Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hlt2, add_zero,
                        Nat.mul_div_cancel_left _ (by positivity)]
                  simp [hdiv1]
            have hpop1 : popB B m1 + rem' = d := by
              have hpm1 : popB B m1 = popB B m + 1 := by
                unfold popB
                have hbit1 : ∀ t ∈ Finset.range B, bitNat m1 t = bitNat m t + if t = j then 1 else 0 := by
                  intro t ht
                  rw [bitNat, hm1_bit t (Finset.mem_range.mp ht)]
                  by_cases htj : t = j
                  · subst htj; simp [bitNat, hlow t (by omega)]
                  · simp [htj, bitNat]
                rw [Finset.sum_congr rfl hbit1, Finset.sum_add_distrib]
                simp [hlt_j]
              omega
            have hf16_1 : Nat.add f16 (pow16t j) = ∑ t ∈ Finset.range B, bitNat m1 t * 16 ^ t := by
              change f16 + pow16t j = _
              rw [hf16, pow16t_eq j (by omega)]
              have hbit1 : ∀ t ∈ Finset.range B, bitNat m1 t * 16 ^ t =
                  bitNat m t * 16 ^ t + if t = j then 16 ^ j else 0 := by
                intro t ht
                rw [bitNat, hm1_bit t (Finset.mem_range.mp ht)]
                by_cases htj : t = j
                · subst htj; simp [bitNat, hlow t (by omega)]
                · simp [htj, bitNat]
              rw [Finset.sum_congr rfl hbit1, Finset.sum_add_distrib]; simp [hlt_j]
            have hr16_1 : Nat.add r16 (pow16t (Nat.sub (Nat.sub B 1) j)) =
                ∑ t ∈ Finset.range B, bitNat m1 t * 16 ^ (B - 1 - t) := by
              change r16 + pow16t (B - 1 - j) = _
              rw [hr16, pow16t_eq (B - 1 - j) (by omega)]
              have hbit1 : ∀ t ∈ Finset.range B, bitNat m1 t * 16 ^ (B - 1 - t) =
                  bitNat m t * 16 ^ (B - 1 - t) + if t = j then 16 ^ (B - 1 - j) else 0 := by
                intro t ht
                rw [bitNat, hm1_bit t (Finset.mem_range.mp ht)]
                by_cases htj : t = j
                · subst htj; simp [bitNat, hlow t (by omega)]
                · simp [htj, bitNat]
              rw [Finset.sum_congr rfl hbit1, Finset.sum_add_distrib]; simp [hlt_j]
            have hfp_1 : Nat.add fp (powPt j) = ∑ t ∈ Finset.range B, bitNat m1 t * 65536 ^ t := by
              change fp + powPt j = _
              rw [hfp, powPt_eq j (by omega)]
              have hbit1 : ∀ t ∈ Finset.range B, bitNat m1 t * 65536 ^ t =
                  bitNat m t * 65536 ^ t + if t = j then 65536 ^ j else 0 := by
                intro t ht
                rw [bitNat, hm1_bit t (Finset.mem_range.mp ht)]
                by_cases htj : t = j
                · subst htj; simp [bitNat, hlow t (by omega)]
                · simp [htj, bitNat]
              rw [Finset.sum_congr rfl hbit1, Finset.sum_add_distrib]; simp [hlt_j]
            have hsf_1 : sf = ∑ t ∈ Finset.range (B - 1),
                (if j ≤ t ∧ !bitAt m1 t && bitAt m1 (t + 1) then 1 else 0) * 16 ^ t := by
              rw [hsf]
              refine Finset.sum_congr rfl fun t ht => ?_
              simp only [Finset.mem_range] at ht
              by_cases htj : t = j
              · subst htj
                have hb1 : bitAt m1 t = true := by rw [hm1_bit t hlt_j]; simp
                simp [hb1]
              · have h1 : bitAt m1 t = bitAt m t := by rw [hm1_bit t (by omega)]; simp [htj]
                by_cases hgt : j + 1 ≤ t
                · have h2 : bitAt m1 (t + 1) = bitAt m (t + 1) := by
                    rw [hm1_bit (t + 1) (by omega)]; simp [show t + 1 ≠ j by omega]
                  simp [h1, h2, hgt, show j ≤ t by omega]
                · simp [show ¬ j + 1 ≤ t by omega, show ¬ j ≤ t by omega]
            rw [hm1_eq]
            have ih1 := genCombGo_spec B d hB11 j rem' m1 (Nat.add f16 (pow16t j))
              (Nat.add r16 (pow16t (Nat.sub (Nat.sub B 1) j))) sf (Nat.add fp (powPt j)) 1 acc
              (by omega) hm1_lt
              (fun t ht => by rw [hm1_bit t (by omega)]; simp [show t ≠ j by omega, hlow t (by omega)])
              (fun _ => by rw [bitNat, hm1_bit j hlt_j]; simp)
              (fun h => by omega)
              hpop1 hf16_1 hr16_1 hsf_1 hfp_1 hacc
            refine ⟨ih1.1, fun x hx hpx hxj hagree => ih1.2 x hx hpx fun t htj htB => ?_⟩
            rw [hm1_bit t htB]
            by_cases heq : t = j
            · subst heq; simpa using hxj
            · simp [heq, hagree t (by omega) htB]
        -- Now branch 0 (bit j = 0) on top of acc1!
        set acc1 := match rem with
          | 0 => acc
          | rem' + 1 =>
              genCombGo B d j rem'
                (Nat.add m (pow2t j))
                (Nat.add f16 (pow16t j))
                (Nat.add r16 (pow16t (Nat.sub (Nat.sub B 1) j)))
                sf
                (Nat.add fp (powPt j))
                1 acc
        set sf0 := match Nat.beq prevBit 1 with
          | true => Nat.add sf (pow16t j)
          | false => sf
        have hsf0 : sf0 = ∑ t ∈ Finset.range (B - 1),
            (if j ≤ t ∧ !bitAt m t && bitAt m (t + 1) then 1 else 0) * 16 ^ t := by
          have hstep_j : (if j < B - 1 ∧ bitAt m (j + 1) = true then 1 else 0) * 16 ^ j =
              (match Nat.beq prevBit 1 with | true => pow16t j | false => 0) := by
            by_cases hlt1 : j + 1 < B
            · have hpb' := hpb hlt1
              have hlt1' : j < B - 1 := by omega
              rw [pow16t_eq j (by omega)]
              cases hmj1 : bitAt m (j + 1)
              · have hp0 : prevBit = 0 := by simp [bitNat, hmj1] at hpb'; omega
                simp [hlt1', hp0]
              · have hp1 : prevBit = 1 := by simp [bitNat, hmj1] at hpb'; omega
                simp [hlt1', hp1]
            · have hjB' : j + 1 = B := by omega
              have hp0 := hpbB hjB'
              simp [show ¬ j < B - 1 by omega, hp0]
          have hsum_eq : ∑ t ∈ Finset.range (B - 1),
              (if j ≤ t ∧ !bitAt m t && bitAt m (t + 1) then 1 else 0) * 16 ^ t =
              sf + (if j < B - 1 ∧ bitAt m (j + 1) = true then 1 else 0) * 16 ^ j := by
            rw [hsf]
            by_cases hlt1 : j < B - 1
            · have hmem : j ∈ Finset.range (B - 1) := Finset.mem_range.mpr hlt1
              have hdiff : ∀ t ∈ Finset.range (B - 1),
                  (if j ≤ t ∧ !bitAt m t && bitAt m (t + 1) then 1 else 0) * 16 ^ t =
                  (if j + 1 ≤ t ∧ !bitAt m t && bitAt m (t + 1) then 1 else 0) * 16 ^ t +
                  if t = j then (if bitAt m (j + 1) = true then 1 else 0) * 16 ^ j else 0 := by
                intro t _
                by_cases htj : t = j
                · subst htj; simp [hlow t (by omega)]
                · by_cases hgt : j + 1 ≤ t
                  · simp [htj, hgt, show j ≤ t by omega]
                  · simp [htj, hgt, show ¬ j ≤ t by omega]
              rw [Finset.sum_congr rfl hdiff, Finset.sum_add_distrib]
              simp [hlt1]
            · simp only [hlt1, false_and, ↓reduceIte, zero_mul, add_zero]
              refine Finset.sum_congr rfl fun t ht => ?_
              simp only [Finset.mem_range] at ht
              simp [show ¬ j ≤ t by omega, show ¬ j + 1 ≤ t by omega]
          rw [hsum_eq, hstep_j]
          simp only [sf0]
          cases Nat.beq prevBit 1 <;> simp
        have ih0 := genCombGo_spec B d hB11 j rem m f16 r16 sf0 fp 0 acc1
          (by omega) hm
          (fun t ht => hlow t (by omega))
          (fun _ => by simp [bitNat, hlow j (by omega)])
          (fun h => by omega)
          hpop hf16 hr16 hsf0 hfp hacc1.1
        refine ⟨ih0.1, fun x hx hpx hagree => ?_⟩
        cases hxj : bitAt x j
        · exact ih0.2 x hx hpx fun t htj htB => by
            by_cases heq : t = j
            · subst heq; rw [hxj, hlow t (by omega)]
            · exact hagree t (by omega) htB
        · -- x is in acc1; show genCombGo preserves all elements of acc!
          have hmem_acc : ∀ {B d j rem m f16 r16 sf fp pb acc mk},
              mk ∈ acc → mk ∈ genCombGo B d j rem m f16 r16 sf fp pb acc := by
            intro B' d' j'
            induction j' with
            | zero =>
              intro rem' m' f' r' s' fp' pb' acc' mk' hmk
              unfold genCombGo
              cases Nat.beq rem' 0 <;> simp [hmk]
            | succ j'' ihj =>
              intro rem' m' f' r' s' fp' pb' acc' mk' hmk
              unfold genCombGo
              cases Nat.ble rem' (Nat.add j'' 1)
              · exact hmk
              · apply ihj
                cases rem' with
                | zero => exact hmk
                | succ r'' => exact ihj hmk
          rcases hacc1.2 x hx hpx hxj hagree with ⟨mk, hmk, rfl⟩
          exact ⟨mk, hmem_acc hmk, rfl⟩
      · have hble : Nat.ble rem (Nat.add j 1) = false := by
          cases h : Nat.ble rem (Nat.add j 1)
          · rfl
          · exfalso; exact hle (by simpa [Nat.ble_eq] using h)
        simp only [hble]
        refine ⟨hacc, fun x hx hpx hagree => ?_⟩
        -- popB B x <= popB B m + (j + 1) < popB B m + rem = d, contradiction!
        have hle_pop : popB B x ≤ popB B m + (j + 1) := by
          unfold popB
          have hsplit : ∀ f : ℕ → ℕ, ∑ t ∈ Finset.range B, f t =
              ∑ t ∈ (Finset.range B).filter (fun t => j + 1 ≤ t), f t +
              ∑ t ∈ (Finset.range B).filter (fun t => ¬ j + 1 ≤ t), f t :=
            fun f => (Finset.sum_filter_add_sum_filter_not _ _ _).symm
          rw [hsplit (bitNat x), hsplit (bitNat m)]
          have heq1 : ∑ t ∈ (Finset.range B).filter (fun t => j + 1 ≤ t), bitNat x t =
              ∑ t ∈ (Finset.range B).filter (fun t => j + 1 ≤ t), bitNat m t := by
            refine Finset.sum_congr rfl fun t ht => ?_
            simp only [Finset.mem_filter, Finset.mem_range] at ht
            simp [bitNat, hagree t ht.2 ht.1]
          have hle2 : ∑ t ∈ (Finset.range B).filter (fun t => ¬ j + 1 ≤ t), bitNat x t ≤ j + 1 := by
            calc ∑ t ∈ (Finset.range B).filter (fun t => ¬ j + 1 ≤ t), bitNat x t
                ≤ ∑ _t ∈ (Finset.range B).filter (fun t => ¬ j + 1 ≤ t), 1 :=
                  Finset.sum_le_sum fun t _ => bitNat_le_one x t
              _ = ((Finset.range B).filter (fun t => ¬ j + 1 ≤ t)).card := by simp
              _ ≤ (Finset.range (j + 1)).card := by
                  refine Finset.card_le_card fun t ht => ?_
                  simp only [Finset.mem_filter, Finset.mem_range] at ht ⊢; omega
              _ = j + 1 := Finset.card_range (j + 1)
          omega
        omega

/-- Row order: descending weight `d`, ascending bitmask `m`. -/
private def rowLe (a b : ℕ × ℕ) : Prop :=
  b.1 < a.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)

private def rowLt (a b : ℕ × ℕ) : Prop :=
  b.1 < a.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)

private def maskPair (mk : Mask) : ℕ × ℕ := (mk.d, mk.m)

private theorem genCombGo_sorted (B d : ℕ) (hB11 : B ≤ 11) :
    ∀ j rem m f16 r16 sf fp prevBit acc,
      j ≤ B →
      (∀ t < j, bitAt m t = false) →
      (∀ mk ∈ acc, m + 2 ^ j ≤ mk.m) →
      acc.Pairwise (fun a b => a.m < b.m) →
      (genCombGo B d j rem m f16 r16 sf fp prevBit acc).Pairwise (fun a b => a.m < b.m) ∧
      (∀ mk ∈ genCombGo B d j rem m f16 r16 sf fp prevBit acc, m ≤ mk.m) ∧
      (∀ mk ∈ genCombGo B d j rem m f16 r16 sf fp prevBit acc, mk ∈ acc ∨ mk.m < m + 2 ^ j)
  | 0, rem, m, f16, r16, sf, fp, prevBit, acc, _, _, hacc_ge, hacc_pw => by
      unfold genCombGo
      cases hrem : Nat.beq rem 0
      · exact ⟨hacc_pw, fun mk hmk => by have := hacc_ge mk hmk; omega, fun mk hmk => Or.inl hmk⟩
      · refine ⟨List.pairwise_cons.mpr ⟨fun mk hmk => by have := hacc_ge mk hmk; simp; omega, hacc_pw⟩,
                fun mk hmk => ?_, fun mk hmk => ?_⟩
        · rcases List.mem_cons.mp hmk with rfl | hmk
          · simp
          · have := hacc_ge mk hmk; omega
        · rcases List.mem_cons.mp hmk with rfl | hmk
          · right; simp
          · exact Or.inl hmk
  | j + 1, rem, m, f16, r16, sf, fp, prevBit, acc, hjB, hlow, hacc_ge, hacc_pw => by
      unfold genCombGo
      have hpow2 : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [pow_succ]; ring
      have hpos : 1 ≤ 2 ^ j := Nat.one_le_two_pow
      cases Nat.ble rem (Nat.add j 1)
      · dsimp only
        exact ⟨hacc_pw, fun mk hmk => by have := hacc_ge mk hmk; omega, fun mk hmk => Or.inl hmk⟩
      · dsimp only
        set acc1 := match rem with
          | 0 => acc
          | rem' + 1 =>
              genCombGo B d j rem' (Nat.add m (pow2t j)) (Nat.add f16 (pow16t j))
                (Nat.add r16 (pow16t (Nat.sub (Nat.sub B 1) j))) sf (Nat.add fp (powPt j)) 1 acc
        have hacc1 :
            acc1.Pairwise (fun a b => a.m < b.m) ∧
            (∀ mk ∈ acc1, m + 2 ^ j ≤ mk.m) ∧
            (∀ mk ∈ acc1, mk ∈ acc ∨ mk.m < m + 2 ^ (j + 1)) := by
          dsimp only [acc1]
          cases rem with
          | zero =>
            refine ⟨hacc_pw, fun mk hmk => by have := hacc_ge mk hmk; omega, fun mk hmk => Or.inl hmk⟩
          | succ rem' =>
            have hm1_eq : Nat.add m (pow2t j) = m + 2 ^ j := by
              change m + pow2t j = m + 2 ^ j; rw [pow2t_eq j (by omega)]
            rw [hm1_eq]
            have hlow1 : ∀ t < j, bitAt (m + 2 ^ j) t = false := by
              intro t ht
              rw [bitAt_add_pow2_lt ht, hlow t (by omega)]
            have ih1 := genCombGo_sorted B d hB11 j rem' (m + 2 ^ j) (Nat.add f16 (pow16t j))
              (Nat.add r16 (pow16t (Nat.sub (Nat.sub B 1) j))) sf (Nat.add fp (powPt j)) 1 acc
              (by omega) hlow1 (fun mk hmk => by have := hacc_ge mk hmk; omega) hacc_pw
            refine ⟨ih1.1, ih1.2.1, fun mk hmk => ?_⟩
            rcases ih1.2.2 mk hmk with h | h
            · exact Or.inl h
            · right; omega
        set sf0 := match Nat.beq prevBit 1 with | true => Nat.add sf (pow16t j) | false => sf
        have ih0 := genCombGo_sorted B d hB11 j rem m f16 r16 sf0 fp 0 acc1
          (by omega) (fun t ht => hlow t (by omega)) hacc1.2.1 hacc1.1
        refine ⟨ih0.1, ih0.2.1, fun mk hmk => ?_⟩
        rcases ih0.2.2 mk hmk with h | h
        · exact hacc1.2.2 mk h
        · right; omega

private theorem genWeightsDesc_spec {B loW hiW : ℕ} (hB11 : B ≤ 11) :
    ∀ fuel,
      (∀ mk ∈ genWeightsDesc B loW hiW fuel, MaskOK B mk ∧ loW ≤ mk.d ∧ mk.d ≤ hiW ∧ mk.d < loW + fuel) ∧
      (∀ x < 2 ^ B, loW ≤ popB B x → popB B x ≤ hiW → popB B x < loW + fuel →
        ∃ mk ∈ genWeightsDesc B loW hiW fuel, mk.m = x) ∧
      (genWeightsDesc B loW hiW fuel).Pairwise (fun a b => rowLt (maskPair a) (maskPair b))
  | 0 => ⟨by simp [genWeightsDesc], fun _ _ h1 _ h2 => by omega, by simp [genWeightsDesc]⟩
  | fuel + 1 => by
      unfold genWeightsDesc
      dsimp only
      set d := Nat.add loW fuel
      have hd_eq : d = loW + fuel := rfl
      have ih := genWeightsDesc_spec (loW := loW) (hiW := hiW) hB11 fuel
      by_cases hle : d ≤ hiW
      · have hble : Nat.ble d hiW = true := by simpa [Nat.ble_eq] using hle
        simp only [hble]
        -- Helper: genCombGo B d B d 0 0 0 0 0 0 rest = genCombGo B d B d 0 0 0 0 0 0 [] ++ rest
        have hcomb_app : ∀ j rem m f16 r16 sf fp pb rest,
            genCombGo B d j rem m f16 r16 sf fp pb rest =
            genCombGo B d j rem m f16 r16 sf fp pb [] ++ rest := by
          intro j
          induction j with
          | zero =>
            intro rem m f r s fp pb rest
            unfold genCombGo; cases Nat.beq rem 0 <;> simp
          | succ j' ihj =>
            intro rem m f r s fp pb rest
            unfold genCombGo
            cases Nat.ble rem (Nat.add j' 1)
            · simp
            · dsimp only
              cases rem with
              | zero => exact ihj 0 m f r _ fp 0 rest
              | succ rem' =>
                rw [ihj (rem' + 1) m f r _ fp 0 (genCombGo B d j' rem' _ _ _ _ _ 1 rest)]
                rw [ihj (rem' + 1) m f r _ fp 0 (genCombGo B d j' rem' _ _ _ _ _ 1 [])]
                rw [ihj rem' _ _ _ _ _ 1 rest]
                simp [List.append_assoc]
        rw [hcomb_app]
        have hgc := genCombGo_spec B d hB11 B d 0 0 0 0 0 0 [] (le_refl B) (by positivity)
          (fun _ _ => by simp [bitAt]) (fun h => by omega) (fun _ => rfl)
          (by simp [popB, bitNat, bitAt]) (by simp [bitNat, bitAt]) (by simp [bitNat, bitAt])
          (by simp [bitAt]) (by simp [bitNat, bitAt]) (by simp)
        have hgs := genCombGo_sorted B d hB11 B d 0 0 0 0 0 0 [] (le_refl B)
          (fun _ _ => by simp [bitAt]) (by simp) (by simp)
        refine ⟨?_, ?_, ?_⟩
        · intro mk hmk
          rcases List.mem_append.mp hmk with h1 | h2
          · rcases hgc.1 mk h1 with ⟨hok, hmd⟩
            exact ⟨hok, by omega, by omega, by omega⟩
          · rcases ih.1 mk h2 with ⟨hok, h1, h2, h3⟩
            exact ⟨hok, h1, h2, by omega⟩
        · intro x hx hlo hhi hlt
          by_cases hpx : popB B x = d
          · rcases hgc.2 x hx hpx (fun _ h1 h2 => by omega) with ⟨mk, hmk, rfl⟩
            exact ⟨mk, List.mem_append_left _ hmk, rfl⟩
          · rcases ih.2.1 x hx hlo hhi (by omega) with ⟨mk, hmk, rfl⟩
            exact ⟨mk, List.mem_append_right _ hmk, rfl⟩
        · rw [List.pairwise_append]
          refine ⟨?_, ih.2.2, ?_⟩
          · refine List.Pairwise.imp_of_mem ?_ hgs.1
            intro a b ha hb hltm
            have hda := (hgc.1 a ha).2
            have hdb := (hgc.1 b hb).2
            exact Or.inr ⟨by change a.d = b.d; rw [hda, hdb], hltm⟩
          · intro a ha b hb
            have hda := (hgc.1 a ha).2
            have hdb := (ih.1 b hb).2.2.2
            exact Or.inl (by change b.d < a.d; omega)
      · have hble : Nat.ble d hiW = false := by
          cases h : Nat.ble d hiW
          · rfl
          · exfalso; exact hle (by simpa [Nat.ble_eq] using h)
        simp only [hble]
        refine ⟨fun mk hmk => ?_, fun x hx hlo hhi hlt => ih.2.1 x hx hlo hhi (by omega), ih.2.2⟩
        rcases ih.1 mk hmk with ⟨hok, h1, h2, h3⟩
        exact ⟨hok, h1, h2, by omega⟩

private theorem checkColsGo_spec (minCol rem : ℕ) :
    ∀ k colPack (colCnt : ℕ → ℕ) defSum reqRev reqPop,
      (∀ j < k, colCnt j < 65536) →
      colPack = ∑ j ∈ Finset.range k, colCnt j * 65536 ^ j →
      let res := checkColsGo minCol rem k colPack defSum reqRev reqPop
      (res.1 = false → ∃ j < k, rem < minCol - colCnt j) ∧
      (res.1 = true →
        (∀ j < k, minCol - colCnt j ≤ rem) ∧
        res.2.1 = defSum + ∑ j ∈ Finset.range k, (minCol - colCnt j) ∧
        res.2.2.1 = reqRev * 16 ^ k +
          ∑ j ∈ Finset.range k, (if minCol - colCnt j = rem ∧ minCol - colCnt j > 0 then 1 else 0) * 16 ^ (k - 1 - j) ∧
        res.2.2.2 = reqPop +
          ∑ j ∈ Finset.range k, (if minCol - colCnt j = rem ∧ minCol - colCnt j > 0 then 1 else 0))
  | 0, _, _, defSum, reqRev, reqPop, _, _ => by
      simp [checkColsGo]
  | k + 1, colPack, colCnt, defSum, reqRev, reqPop, hlt, hpack => by
      unfold checkColsGo
      have hc0 : Nat.mod colPack 65536 = colCnt 0 := by
        change colPack % 65536 = colCnt 0
        rw [hpack]
        have := sum_base_div_mod (base := 65536) (by omega) (Nat.zero_lt_succ k) colCnt hlt
        simpa using this
      have hdiv : Nat.div colPack 65536 = ∑ j ∈ Finset.range k, colCnt (j + 1) * 65536 ^ j := by
        change colPack / 65536 = _
        rw [hpack, Finset.sum_range_succ']
        simp only [pow_zero, mul_one]
        have hshift : ∑ j ∈ Finset.range k, colCnt (j + 1) * 65536 ^ (j + 1) =
            (∑ j ∈ Finset.range k, colCnt (j + 1) * 65536 ^ j) * 65536 := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by rw [pow_succ, mul_assoc]
        rw [hshift, add_comm, Nat.add_mul_div_right _ _ (by omega),
            Nat.div_eq_of_lt (hlt 0 (Nat.zero_lt_succ k)), zero_add]
      simp only [hc0, hdiv]
      set d0 := Nat.sub minCol (colCnt 0)
      have hd0 : d0 = minCol - colCnt 0 := rfl
      by_cases hgt : rem + 1 ≤ d0
      · have hble : Nat.ble (Nat.add rem 1) d0 = true := by simpa [Nat.ble_eq] using hgt
        simp only [hble]
        exact ⟨fun _ => ⟨0, Nat.zero_lt_succ k, by omega⟩, fun h => by cases h⟩
      · have hble : Nat.ble (Nat.add rem 1) d0 = false := by
          cases h : Nat.ble (Nat.add rem 1) d0
          · rfl
          · exfalso; exact hgt (by simpa [Nat.ble_eq] using h)
        simp only [hble]
        have hisReq : (match Nat.beq d0 rem with
            | false => 0
            | true => match Nat.beq d0 0 with | true => 0 | false => 1) =
            if minCol - colCnt 0 = rem ∧ minCol - colCnt 0 > 0 then 1 else 0 := by
          rw [hd0]
          by_cases h1 : minCol - colCnt 0 = rem
          · rw [h1]
            have hb1 : Nat.beq rem rem = true := Nat.beq_refl rem
            rw [hb1]
            cases rem with
            | zero => simp
            | succ r' =>
              change (match Nat.beq (r' + 1) 0 with | true => 0 | false => 1) = _
              have hb0 : Nat.beq (r' + 1) 0 = false := rfl
              simp [hb0]
          · have hb1 : Nat.beq (minCol - colCnt 0) rem = false := by
              cases h : Nat.beq (minCol - colCnt 0) rem
              · rfl
              · exact absurd (Nat.eq_of_beq_eq_true h) h1
            simp [hb1, h1]
        simp only [hisReq]
        have ih := checkColsGo_spec minCol rem k (∑ j ∈ Finset.range k, colCnt (j + 1) * 65536 ^ j)
          (fun j => colCnt (j + 1)) (Nat.add defSum d0)
          (Nat.add (Nat.mul reqRev 16) (if minCol - colCnt 0 = rem ∧ minCol - colCnt 0 > 0 then 1 else 0))
          (Nat.add reqPop (if minCol - colCnt 0 = rem ∧ minCol - colCnt 0 > 0 then 1 else 0))
          (fun j hj => hlt (j + 1) (Nat.succ_lt_succ hj)) rfl
        refine ⟨fun hf => ?_, fun ht => ?_⟩
        · rcases ih.1 hf with ⟨j, hj, hltj⟩
          exact ⟨j + 1, Nat.succ_lt_succ hj, hltj⟩
        · rcases ih.2 ht with ⟨hall, hdef, hrev, hpop⟩
          refine ⟨fun j hj => ?_, ?_, ?_, ?_⟩
          · cases j with
            | zero => omega
            | succ j' => exact hall j' (Nat.lt_of_succ_lt_succ hj)
          · rw [hdef, Finset.sum_range_succ']; change defSum + (minCol - colCnt 0) + _ = _; omega
          · rw [hrev]; simp only [Nat.add_sub_cancel]
            rw [Finset.sum_range_succ']; simp only [Nat.sub_zero]
            have hsh : ∑ x ∈ Finset.range k, (if minCol - colCnt (x + 1) = rem ∧ minCol - colCnt (x + 1) > 0 then 1 else 0) * 16 ^ (k - 1 - x) =
                ∑ x ∈ Finset.range k, (if minCol - colCnt (x + 1) = rem ∧ minCol - colCnt (x + 1) > 0 then 1 else 0) * 16 ^ (k - (x + 1)) :=
              Finset.sum_congr rfl fun x _ => by simp only [Nat.sub_sub, Nat.add_comm 1 x]
            rw [hsh]
            change (reqRev * 16 + _) * 16 ^ k + _ = reqRev * 16 ^ (k + 1) + _
            rw [pow_succ']; ring
          · rw [hpop, Finset.sum_range_succ']; change reqPop + _ + _ = _; omega

private theorem checkPoolCapGo_spec (minCol slack : ℕ) :
    ∀ k colPack capPack (colCnt cap : ℕ → ℕ),
      (∀ j < k, colCnt j < 65536) →
      (∀ j < k, cap j < 65536) →
      colPack = ∑ j ∈ Finset.range k, colCnt j * 65536 ^ j →
      capPack = ∑ j ∈ Finset.range k, cap j * 65536 ^ j →
      (checkPoolCapGo minCol slack k colPack capPack = true ↔
        ∀ j < k, minCol ≤ colCnt j + cap j + slack)
  | 0, _, _, _, _, _, _, _, _ => by simp [checkPoolCapGo]
  | k + 1, colPack, capPack, colCnt, cap, hlt1, hlt2, hp1, hp2 => by
      unfold checkPoolCapGo
      have hc0 : Nat.mod colPack 65536 = colCnt 0 := by
        change colPack % 65536 = colCnt 0; rw [hp1]
        simpa using sum_base_div_mod (base := 65536) (by omega) (Nat.zero_lt_succ k) colCnt hlt1
      have hcap0 : Nat.mod capPack 65536 = cap 0 := by
        change capPack % 65536 = cap 0; rw [hp2]
        simpa using sum_base_div_mod (base := 65536) (by omega) (Nat.zero_lt_succ k) cap hlt2
      have hd1 : Nat.div colPack 65536 = ∑ j ∈ Finset.range k, colCnt (j + 1) * 65536 ^ j := by
        change colPack / 65536 = _; rw [hp1, Finset.sum_range_succ']
        simp only [pow_zero, mul_one]
        have hsh : ∑ j ∈ Finset.range k, colCnt (j + 1) * 65536 ^ (j + 1) =
            (∑ j ∈ Finset.range k, colCnt (j + 1) * 65536 ^ j) * 65536 := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by rw [pow_succ, mul_assoc]
        rw [hsh, add_comm, Nat.add_mul_div_right _ _ (by omega),
            Nat.div_eq_of_lt (hlt1 0 (Nat.zero_lt_succ k)), zero_add]
      have hd2 : Nat.div capPack 65536 = ∑ j ∈ Finset.range k, cap (j + 1) * 65536 ^ j := by
        change capPack / 65536 = _; rw [hp2, Finset.sum_range_succ']
        simp only [pow_zero, mul_one]
        have hsh : ∑ j ∈ Finset.range k, cap (j + 1) * 65536 ^ (j + 1) =
            (∑ j ∈ Finset.range k, cap (j + 1) * 65536 ^ j) * 65536 := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by rw [pow_succ, mul_assoc]
        rw [hsh, add_comm, Nat.add_mul_div_right _ _ (by omega),
            Nat.div_eq_of_lt (hlt2 0 (Nat.zero_lt_succ k)), zero_add]
      simp only [hc0, hcap0, hd1, hd2]
      have ih := checkPoolCapGo_spec minCol slack k
        (∑ j ∈ Finset.range k, colCnt (j + 1) * 65536 ^ j)
        (∑ j ∈ Finset.range k, cap (j + 1) * 65536 ^ j)
        (fun j => colCnt (j + 1)) (fun j => cap (j + 1))
        (fun j hj => hlt1 (j + 1) (Nat.succ_lt_succ hj))
        (fun j hj => hlt2 (j + 1) (Nat.succ_lt_succ hj)) rfl rfl
      by_cases h0 : minCol ≤ colCnt 0 + cap 0 + slack
      · have hble : Nat.ble minCol (Nat.add (Nat.add (colCnt 0) (cap 0)) slack) = true := by
          simpa [Nat.ble_eq] using h0
        simp only [hble, ih]
        constructor
        · intro hall j hj
          cases j with
          | zero => exact h0
          | succ j' => exact hall j' (Nat.lt_of_succ_lt_succ hj)
        · intro hall j hj; exact hall (j + 1) (Nat.succ_lt_succ hj)
      · have hble : Nat.ble minCol (Nat.add (Nat.add (colCnt 0) (cap 0)) slack) = false := by
          cases h : Nat.ble minCol (Nat.add (Nat.add (colCnt 0) (cap 0)) slack)
          · rfl
          · exfalso; exact h0 (by simpa [Nat.ble_eq] using h)
        simp only [hble]
        exact ⟨(fun h => by cases h), fun hall => absurd (hall 0 (Nat.zero_lt_succ k)) h0⟩

private theorem updateTiesGo_spec :
    ∀ k ties m nt nr i,
      updateTiesGo k ties m nt nr (2 ^ i) =
        (nt + ∑ t ∈ Finset.range k,
            (if bitAt ties t && (bitAt m t == bitAt m (t + 1)) then 1 else 0) * 2 ^ (i + t),
         nr * 16 ^ k + ∑ t ∈ Finset.range k,
            (if bitAt ties t && (bitAt m t == bitAt m (t + 1)) then 1 else 0) * 16 ^ (k - 1 - t))
  | 0, _, _, nt, nr, _ => by simp [updateTiesGo]
  | k + 1, ties, m, nt, nr, i => by
      unfold updateTiesGo
      have hkeep : (match Nat.beq (Nat.mod ties 2) 1 with
          | false => 0
          | true => match Nat.beq (Nat.mod m 2) (Nat.mod (Nat.div m 2) 2) with | true => 1 | false => 0) =
          if bitAt ties 0 && (bitAt m 0 == bitAt m 1) then 1 else 0 := by
        change (match Nat.beq (ties % 2) 1 with
          | false => 0
          | true => match Nat.beq (m % 2) (m / 2 % 2) with | true => 1 | false => 0) = _
        have ht : ties % 2 = 0 ∨ ties % 2 = 1 := by omega
        have hm0 : m % 2 = 0 ∨ m % 2 = 1 := by omega
        have hm1 : m / 2 % 2 = 0 ∨ m / 2 % 2 = 1 := by omega
        simp only [bitAt, pow_zero, pow_one, Nat.div_one]
        rcases ht with ht | ht <;> rcases hm0 with hm0 | hm0 <;> rcases hm1 with hm1 | hm1 <;>
          simp [ht, hm0, hm1]
      have hp2 : Nat.mul (2 ^ i) 2 = 2 ^ (i + 1) := by change 2 ^ i * 2 = 2 ^ (i + 1); rw [pow_succ]
      dsimp only
      rw [hkeep, hp2]
      change updateTiesGo k (ties / 2) (m / 2) _ _ (2 ^ (i + 1)) = _
      rw [updateTiesGo_spec k (ties / 2) (m / 2) _ _ (i + 1)]
      apply Prod.ext
      · rw [Finset.sum_range_succ']
        have hsh : ∑ t ∈ Finset.range k,
            (if bitAt (ties / 2) t && (bitAt (m / 2) t == bitAt (m / 2) (t + 1)) then 1 else 0) * 2 ^ (i + 1 + t) =
            ∑ t ∈ Finset.range k,
            (if bitAt ties (t + 1) && (bitAt m (t + 1) == bitAt m (t + 1 + 1)) then 1 else 0) * 2 ^ (i + (t + 1)) :=
          Finset.sum_congr rfl fun t _ => by
            simp only [bitAt_div2, Nat.add_assoc, Nat.add_comm 1 t]
        rw [hsh]
        change nt + _ * 2 ^ i + _ = _; simp only [Nat.add_zero]; ring
      · simp only [Nat.add_sub_cancel]
        rw [Finset.sum_range_succ']; simp only [Nat.sub_zero]
        have hsh : ∑ t ∈ Finset.range k,
            (if bitAt (ties / 2) t && (bitAt (m / 2) t == bitAt (m / 2) (t + 1)) then 1 else 0) * 16 ^ (k - 1 - t) =
            ∑ t ∈ Finset.range k,
            (if bitAt ties (t + 1) && (bitAt m (t + 1) == bitAt m (t + 1 + 1)) then 1 else 0) * 16 ^ (k - (t + 1)) :=
          Finset.sum_congr rfl fun t _ => by
            simp only [bitAt_div2]
            have : k - 1 - t = k - (t + 1) := by omega
            rw [this]
        rw [hsh]
        change (nr * 16 + _) * 16 ^ k + _ = nr * 16 ^ (k + 1) + _
        rw [pow_succ']; ring

/-- Unpacking a short `(B-1)`-digit permutation witness certifies a true column bijection `Fin B ≃ Fin B`. -/
private theorem unpackPermShortGo_spec (B : ℕ) (hB : B = 9 ∨ B = 10 ∨ B = 11) :
    ∀ k code sum16 sumP,
      let res := unpackPermShortGo B (all16t B) (triSumt B) k code sum16 sumP
      res.1 = true →
      ∃ ps : List ℕ,
        ps.length = k + 1 ∧
        (∀ p ∈ ps, p < B) ∧
        res.2 = ps.map (fun p => 2 ^ p) ∧
        sum16 + (ps.map (fun p => 16 ^ p)).sum = all16t B
  | 0, code, sum16, sumP, hok => by
      unfold unpackPermShortGo at hok ⊢
      cases hle : Nat.ble sumP (triSumt B)
      · simp [hle] at hok
      · simp only [hle] at hok ⊢
        set pLast := Nat.sub (triSumt B) sumP
        cases hlt : Nat.ble B pLast
        · simp only [hlt] at hok ⊢
          have hpLt : pLast < B := by
            by_contra hge; push Not at hge
            have : Nat.ble B pLast = true := by simpa [Nat.ble_eq] using hge
            rw [this] at hlt; cases hlt
          have heq : sum16 + 16 ^ pLast = all16t B := by
            have h1 := Nat.eq_of_beq_eq_true hok
            change sum16 + pow16t pLast = all16t B at h1
            rwa [pow16t_eq pLast (by omega)] at h1
          refine ⟨[pLast], rfl, fun p hp => by simp at hp; subst hp; exact hpLt, ?_, by simpa using heq⟩
          simp [pow2t_eq pLast (by omega)]
        · simp [hlt] at hok
  | k + 1, code, sum16, sumP, hok => by
      unfold unpackPermShortGo at hok ⊢
      set p := Nat.mod code 16
      cases hlt : Nat.ble B p
      · simp only [hlt] at hok ⊢
        have hpLt : p < B := by
          by_contra hge; push Not at hge
          have : Nat.ble B p = true := by simpa [Nat.ble_eq] using hge
          rw [this] at hlt; cases hlt
        have ih := unpackPermShortGo_spec B hB k (Nat.div code 16)
          (Nat.add sum16 (pow16t p)) (Nat.add sumP p) hok
        rcases ih with ⟨ps, hlen, hps, hmap, hsum⟩
        refine ⟨p :: ps, by simp [hlen], ?_, ?_, ?_⟩
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq
          · exact hpLt
          · exact hps q hq
        · simp only [List.map_cons, pow2t_eq p (by omega)]
          exact congrArg (2 ^ p :: ·) hmap
        · simp only [List.map_cons, List.sum_cons]
          change sum16 + pow16t p + _ = _ at hsum
          rw [pow16t_eq p (by omega)] at hsum
          omega
      · simp [hlt] at hok

private theorem unpackPermShort_equiv {B code : ℕ} (hB : B = 9 ∨ B = 10 ∨ B = 11)
    {p2s : List ℕ}
    (hok : unpackPermShortGo B (all16t B) (triSumt B) (Nat.sub B 1) code 0 0 = (true, p2s)) :
    ∃ π : Equiv.Perm (Fin B), p2s = List.ofFn (fun j : Fin B => 2 ^ (π j).val) := by
  have hspec := unpackPermShortGo_spec B hB (Nat.sub B 1) code 0 0 (by rw [hok])
  rw [hok] at hspec
  rcases hspec with ⟨ps, hlen, hps, hp2s, hsum⟩
  have hlenB : ps.length = B := by change ps.length = B - 1 + 1 at hlen; omega
  let f : Fin B → Fin B := fun j =>
    ⟨ps[j.val]'(by omega), hps _ (List.getElem_mem _)⟩
  -- Prove f is bijective by counting preimages via base-16 digit uniqueness!
  let cnt : ℕ → ℕ := fun k => (Finset.univ.filter fun j : Fin B => (f j).val = k).card
  have hcnt_lt : ∀ k < B, cnt k < 16 := by
    intro k _
    have hle : cnt k ≤ B := by
      calc cnt k ≤ (Finset.univ : Finset (Fin B)).card := Finset.card_filter_le _ _
        _ = B := Fintype.card_fin B
    omega
  have hsum_eq : ∑ k ∈ Finset.range B, cnt k * 16 ^ k = ∑ k ∈ Finset.range B, 1 * 16 ^ k := by
    rw [← all16t_eq hB, ← hsum, zero_add]
    have hps_sum : (ps.map (fun p => 16 ^ p)).sum = ∑ j : Fin B, 16 ^ (f j).val := by
      have h1 : ps = List.ofFn (fun j : Fin B => (f j).val) := by
        apply List.ext_getElem (by simp [hlenB])
        intro i hi1 hi2
        simp [f]
      rw [h1, List.map_ofFn, List.sum_ofFn]
      rfl
    rw [hps_sum]
    -- Group sum over j : Fin B by value k = (f j).val ∈ Finset.range B
    have hgrp : ∑ k ∈ Finset.range B, cnt k * 16 ^ k =
        ∑ k ∈ Finset.range B, ∑ j : Fin B, if (f j).val = k then 16 ^ k else 0 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    rw [hgrp, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single (f j).val]
    · simp
    · intro k _ hne; simp [hne.symm]
    · intro hnot; exact absurd (Finset.mem_range.mpr (f j).isLt) hnot
  have hcnt1 : ∀ k < B, cnt k = 1 := by
    intro k hk
    have hL := sum_base_div_mod (base := 16) (by omega) hk cnt hcnt_lt
    have hR := sum_base_div_mod (base := 16) (by omega) hk (fun _ => 1) (fun _ _ => by omega)
    rw [hsum_eq] at hL
    rw [← hL, hR]
  have hsurj : Function.Surjective f := by
    intro y
    have hpos : 0 < cnt y.val := by rw [hcnt1 y.val y.isLt]; omega
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
    exact ⟨j, Fin.ext (Finset.mem_filter.mp hj).2⟩
  let π : Equiv.Perm (Fin B) := Equiv.ofBijective f (Finite.injective_iff_surjective.mpr hsurj |> fun h => ⟨h, hsurj⟩)
  refine ⟨π, ?_⟩
  dsimp only at hp2s
  rw [hp2s]
  apply List.ext_getElem (by simp [hlenB])
  intro i hi1 hi2
  simp only [List.getElem_map, List.getElem_ofFn, π, f]
  rfl

private def permMask (B : ℕ) (π : Equiv.Perm (Fin B)) (x : ℕ) : ℕ :=
  ∑ j : Fin B, bitNat x j.val * 2 ^ (π j).val

private theorem permMask_lt {B : ℕ} (π : Equiv.Perm (Fin B)) (x : ℕ) :
    permMask B π x < 2 ^ B := by
  unfold permMask
  calc ∑ j : Fin B, bitNat x j.val * 2 ^ (π j).val
      = ∑ k : Fin B, bitNat x (π.symm k).val * 2 ^ k.val :=
        Fintype.sum_equiv π _ _ fun j => by simp
    _ = ∑ k ∈ Finset.range B, (if h : k < B then bitNat x (π.symm ⟨k, h⟩).val else 0) * 2 ^ k := by
        rw [← Fin.sum_univ_eq_sum_range (fun k => (if h : k < B then bitNat x (π.symm ⟨k, h⟩).val else 0) * 2 ^ k)]
        refine Finset.sum_congr rfl fun k _ => by simp [k.isLt]
    _ < 2 ^ B := sum_base_lt (base := 2) (by omega) B _ fun k hk => by
        simp [hk]; have := bitNat_le_one x (π.symm ⟨k, hk⟩).val; omega

private theorem permMask_bit {B : ℕ} (π : Equiv.Perm (Fin B)) (x : ℕ) (k : Fin B) :
    bitAt (permMask B π x) k.val = bitAt x (π.symm k).val := by
  unfold permMask
  have heq : ∑ j : Fin B, bitNat x j.val * 2 ^ (π j).val =
      ∑ t ∈ Finset.range B, (if h : t < B then bitNat x (π.symm ⟨t, h⟩).val else 0) * 2 ^ t := by
    calc ∑ j : Fin B, bitNat x j.val * 2 ^ (π j).val
        = ∑ t : Fin B, bitNat x (π.symm t).val * 2 ^ t.val :=
          Fintype.sum_equiv π _ _ fun j => by simp
      _ = ∑ t ∈ Finset.range B, (if h : t < B then bitNat x (π.symm ⟨t, h⟩).val else 0) * 2 ^ t := by
          rw [← Fin.sum_univ_eq_sum_range (fun t => (if h : t < B then bitNat x (π.symm ⟨t, h⟩).val else 0) * 2 ^ t)]
          refine Finset.sum_congr rfl fun t _ => by simp [t.isLt]
  have hdig := sum_base_div_mod (base := 2) (by omega) k.isLt
    (fun t => if h : t < B then bitNat x (π.symm ⟨t, h⟩).val else 0)
    (fun t ht => by simp [ht]; have := bitNat_le_one x (π.symm ⟨t, ht⟩).val; omega)
  rw [← heq] at hdig
  simp only [k.isLt, ↓reduceDIte] at hdig
  change ((∑ j : Fin B, bitNat x j.val * 2 ^ (π j).val) / 2 ^ k.val % 2 == 1) = bitAt x (π.symm k).val
  rw [hdig]
  simp [bitAt, bitNat_eq_mod]

private theorem permMask_pop {B : ℕ} (π : Equiv.Perm (Fin B)) (x : ℕ) :
    popB B (permMask B π x) = popB B x := by
  unfold popB
  rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  calc ∑ k : Fin B, bitNat (permMask B π x) k.val
      = ∑ k : Fin B, bitNat x (π.symm k).val := by
        refine Finset.sum_congr rfl fun k _ => by simp [bitNat, permMask_bit]
    _ = ∑ j : Fin B, bitNat x j.val := Fintype.sum_equiv π.symm _ _ fun _ => rfl

private theorem applyPermMask_go :
    ∀ (ps : List ℕ) (m acc : ℕ),
      applyPermMask m ps acc =
        acc + ∑ j : Fin ps.length, bitNat m j.val * ps[j.val]
  | [], m, acc => by simp [applyPermMask]
  | p2 :: ps, m, acc => by
      unfold applyPermMask
      have h0 : (match Nat.beq (Nat.mod m 2) 1 with | true => Nat.add acc p2 | false => acc) =
          acc + bitNat m 0 * p2 := by
        change (match Nat.beq (m % 2) 1 with | true => acc + p2 | false => acc) = _
        simp only [bitNat_eq_mod, pow_zero, Nat.div_one]
        have hm : m % 2 = 0 ∨ m % 2 = 1 := by omega
        rcases hm with hm | hm <;> simp [hm]
      rw [h0]
      change applyPermMask (m / 2) ps (acc + bitNat m 0 * p2) = _
      rw [applyPermMask_go ps (m / 2)]
      have hsucc : ∑ j : Fin (p2 :: ps).length, bitNat m j.val * (p2 :: ps)[j.val] =
          bitNat m 0 * p2 + ∑ j : Fin ps.length, bitNat m (j.val + 1) * ps[j.val] := by
        simpa [List.length_cons] using Fin.sum_univ_succ (fun j : Fin (ps.length + 1) => bitNat m j.val * (p2 :: ps)[j.val])
      rw [hsucc]
      simp_rw [bitNat_div2]
      omega

private theorem applyPermMask_eq_permMask {B : ℕ} (π : Equiv.Perm (Fin B)) (x : ℕ) :
    applyPermMask x (List.ofFn fun j : Fin B => 2 ^ (π j).val) 0 = permMask B π x := by
  rw [applyPermMask_go, zero_add]
  unfold permMask
  refine Fintype.sum_equiv (finCongr List.length_ofFn) _ _ fun j => ?_
  simp only [List.getElem_ofFn, finCongr_apply, Fin.val_cast]
  rfl

private theorem anyPairGe_spec {B thresh : ℕ} (hB0 : 0 < B) (hB11 : B ≤ 11)
    {y : Mask} (hy : MaskOK B y) (lastM : ℕ) :
    ∀ (ps : List Mask),
      (anyPairGe (pow16t (Nat.sub B 1)) thresh y.fwd16 (newPairsGe B thresh lastM ps) = true ↔
        ∃ r ∈ ps, interB B r.m lastM ≥ thresh ∧ inter3B B y.m r.m lastM ≥ thresh)
  | [] => by simp [newPairsGe, anyPairGe]
  | r :: rs => by
      unfold newPairsGe
      rw [andRevGo_zero]
      dsimp only
      by_cases hge : thresh ≤ interB B r.m lastM
      · have hble : Nat.ble thresh (interB B r.m lastM) = true := by simpa [Nat.ble_eq] using hge
        simp only [hble, anyPairGe]
        have hdot : Nat.mod (Nat.div (Nat.mul y.fwd16
            (∑ j ∈ Finset.range B, (bitNat r.m j * bitNat lastM j) * 16 ^ (B - 1 - j)))
            (pow16t (Nat.sub B 1))) 16 = inter3B B y.m r.m lastM := by
          have := dot16_andRev_eq_inter3B hB0 hB11 hy r.m lastM
          rw [andRevGo_zero] at this
          exact this
        rw [hdot]
        by_cases h3 : thresh ≤ inter3B B y.m r.m lastM
        · have hb3 : Nat.ble thresh (inter3B B y.m r.m lastM) = true := by simpa [Nat.ble_eq] using h3
          simp only [hb3, true_iff]
          exact ⟨r, List.mem_cons_self .., hge, h3⟩
        · have hb3 : Nat.ble thresh (inter3B B y.m r.m lastM) = false := by
            cases h : Nat.ble thresh (inter3B B y.m r.m lastM)
            · rfl
            · exact absurd (by simpa [Nat.ble_eq] using h) h3
          simp only [hb3, anyPairGe_spec hB0 hB11 hy lastM rs]
          constructor
          · rintro ⟨s, hs, h1, h2⟩; exact ⟨s, List.mem_cons_of_mem r hs, h1, h2⟩
          · rintro ⟨s, hs, h1, h2⟩
            rcases List.mem_cons.mp hs with rfl | hs
            · exact absurd h2 h3
            · exact ⟨s, hs, h1, h2⟩
      · have hble : Nat.ble thresh (interB B r.m lastM) = false := by
          cases h : Nat.ble thresh (interB B r.m lastM)
          · rfl
          · exact absurd (by simpa [Nat.ble_eq] using h) hge
        simp only [hble, anyPairGe_spec hB0 hB11 hy lastM rs]
        constructor
        · rintro ⟨s, hs, h1, h2⟩; exact ⟨s, List.mem_cons_of_mem r hs, h1, h2⟩
        · rintro ⟨s, hs, h1, h2⟩
          rcases List.mem_cons.mp hs with rfl | hs
          · exact absurd h1 hge
          · exact ⟨s, hs, h1, h2⟩

/-! ## Section 4: Canonicality, DFS Soundness, and Final Assembly -/

private theorem MaskOK.eq_of_m_eq {B : ℕ} {a b : Mask}
    (ha : MaskOK B a) (hb : MaskOK B b) (hm : a.m = b.m) : a = b := by
  cases a; cases b
  cases ha; cases hb
  simp only at hm
  subst hm
  simp_all

private theorem mkMask_of_ok {B : ℕ} {r : Mask} (hr : MaskOK B r) :
    mkMask B r.m = r :=
  MaskOK.eq_of_m_eq (mkMask_ok hr.1).1 hr (mkMask_ok hr.1).2

private theorem rowLe_refl (a : ℕ × ℕ) : rowLe a a := Or.inr ⟨rfl, le_refl _⟩

private theorem rowLe_trans {a b c : ℕ × ℕ} (h1 : rowLe a b) (h2 : rowLe b c) : rowLe a c := by
  unfold rowLe at *; omega

private theorem rowLe_antisymm {a b : ℕ × ℕ} (h1 : rowLe a b) (h2 : rowLe b a) : a = b := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  unfold rowLe at *; simp only at *; exact Prod.ext (by omega) (by omega)

private theorem rowLe_total (a b : ℕ × ℕ) : rowLe a b ∨ rowLe b a := by
  unfold rowLe; omega

private theorem rowLt_irrefl (a : ℕ × ℕ) : ¬ rowLt a a := by
  unfold rowLt; omega

private theorem rowLe_of_lt {a b : ℕ × ℕ} (h : rowLt a b) : rowLe a b := by
  unfold rowLt rowLe at *; omega

private theorem rowLt_of_le_of_lt {a b c : ℕ × ℕ} (h1 : rowLe a b) (h2 : rowLt b c) : rowLt a c := by
  unfold rowLe rowLt at *; omega

private theorem rowLt_of_lt_of_le {a b c : ℕ × ℕ} (h1 : rowLt a b) (h2 : rowLe b c) : rowLt a c := by
  unfold rowLe rowLt at *; omega

private theorem rowLt_of_le_ne {a b : ℕ × ℕ} (h1 : rowLe a b) (hne : a ≠ b) : rowLt a b := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  unfold rowLe rowLt at *; simp only at *
  by_contra h; push Not at h
  apply hne; exact Prod.ext (by omega) (by omega)

private def rowKey (B : ℕ) (p : ℕ × ℕ) : ℕ := (B - p.1) * 2 ^ B + p.2

private theorem rowKey_lt {B : ℕ} {p : ℕ × ℕ} (hp1 : p.1 ≤ B) (hp2 : p.2 < 2 ^ B) :
    rowKey B p < (B + 1) * 2 ^ B := by
  unfold rowKey
  have h1 : (B - p.1) * 2 ^ B + 2 ^ B = (B - p.1 + 1) * 2 ^ B := by ring
  have h2 : (B - p.1 + 1) * 2 ^ B ≤ (B + 1) * 2 ^ B := Nat.mul_le_mul_right _ (by omega)
  omega

private theorem rowLt_iff_rowKey {B : ℕ} {a b : ℕ × ℕ}
    (ha1 : a.1 ≤ B) (ha2 : a.2 < 2 ^ B) (hb1 : b.1 ≤ B) (hb2 : b.2 < 2 ^ B) :
    rowLt a b ↔ rowKey B a < rowKey B b := by
  unfold rowLt rowKey
  constructor
  · rintro (hlt | ⟨heq, hlt⟩)
    · have hsub : B - a.1 + 1 ≤ B - b.1 := by omega
      have hmul : (B - a.1 + 1) * 2 ^ B ≤ (B - b.1) * 2 ^ B := Nat.mul_le_mul_right _ hsub
      have hadd : (B - a.1) * 2 ^ B + 2 ^ B = (B - a.1 + 1) * 2 ^ B := by ring
      omega
    · rw [heq]; omega
  · intro hlt
    by_cases heq : a.1 = b.1
    · right; rw [heq] at hlt; exact ⟨heq, by omega⟩
    · left
      by_contra hle; push Not at hle
      have hsub : B - b.1 + 1 ≤ B - a.1 := by omega
      have hmul : (B - b.1 + 1) * 2 ^ B ≤ (B - a.1) * 2 ^ B := Nat.mul_le_mul_right _ hsub
      have hadd : (B - b.1) * 2 ^ B + 2 ^ B = (B - b.1 + 1) * 2 ^ B := by ring
      omega

private def listRowLt : List (ℕ × ℕ) → List (ℕ × ℕ) → Prop
  | [], _ => False
  | _ :: _, [] => False
  | a :: xs, b :: ys => rowLt a b ∨ (a = b ∧ listRowLt xs ys)

private def listRowKey (B : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | p :: ps => rowKey B p * ((B + 1) * 2 ^ B) ^ ps.length + listRowKey B ps

private theorem listRowKey_lt {B : ℕ} :
    ∀ (L : List (ℕ × ℕ)), (∀ p ∈ L, p.1 ≤ B ∧ p.2 < 2 ^ B) →
      listRowKey B L < ((B + 1) * 2 ^ B) ^ L.length
  | [], _ => by simp [listRowKey]
  | p :: ps, hL => by
      simp only [listRowKey, List.length_cons, pow_succ']
      have hp := rowKey_lt (hL p (List.mem_cons_self ..)).1 (hL p (List.mem_cons_self ..)).2
      have hps := listRowKey_lt ps (fun q hq => hL q (List.mem_cons_of_mem p hq))
      have hmul : (rowKey B p + 1) * ((B + 1) * 2 ^ B) ^ ps.length ≤
          ((B + 1) * 2 ^ B) * ((B + 1) * 2 ^ B) ^ ps.length :=
        Nat.mul_le_mul_right _ hp
      have hadd : rowKey B p * ((B + 1) * 2 ^ B) ^ ps.length + ((B + 1) * 2 ^ B) ^ ps.length =
          (rowKey B p + 1) * ((B + 1) * 2 ^ B) ^ ps.length := by ring
      omega

private theorem listRowLt_iff_key {B : ℕ} :
    ∀ (L₁ L₂ : List (ℕ × ℕ)),
      L₁.length = L₂.length →
      (∀ p ∈ L₁, p.1 ≤ B ∧ p.2 < 2 ^ B) →
      (∀ p ∈ L₂, p.1 ≤ B ∧ p.2 < 2 ^ B) →
      (listRowLt L₁ L₂ ↔ listRowKey B L₁ < listRowKey B L₂)
  | [], [], _, _, _ => by simp [listRowLt, listRowKey]
  | [], _ :: _, hlen, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _ => by simp at hlen
  | a :: xs, b :: ys, hlen, h1, h2 => by
      have hxy : xs.length = ys.length := by simpa using hlen
      have ha := h1 a (List.mem_cons_self ..)
      have hb := h2 b (List.mem_cons_self ..)
      have hxs : ∀ p ∈ xs, p.1 ≤ B ∧ p.2 < 2 ^ B := fun p hp => h1 p (List.mem_cons_of_mem a hp)
      have hys : ∀ p ∈ ys, p.1 ≤ B ∧ p.2 < 2 ^ B := fun p hp => h2 p (List.mem_cons_of_mem b hp)
      have hkx := listRowKey_lt xs hxs
      rw [hxy] at hkx
      have hky := listRowKey_lt ys hys
      have ih := listRowLt_iff_key xs ys hxy hxs hys
      simp only [listRowLt, listRowKey, hxy]
      set base := ((B + 1) * 2 ^ B) ^ ys.length
      constructor
      · rintro (hlt | ⟨rfl, htail⟩)
        · have hka : rowKey B a < rowKey B b := (rowLt_iff_rowKey ha.1 ha.2 hb.1 hb.2).mp hlt
          have hmul : (rowKey B a + 1) * base ≤ rowKey B b * base := Nat.mul_le_mul_right base hka
          have hadd : rowKey B a * base + base = (rowKey B a + 1) * base := by ring
          omega
        · have htail' := ih.mp htail; omega
      · intro hlt
        by_cases hab : a = b
        · right; subst hab; exact ⟨rfl, ih.mpr (by omega)⟩
        · left
          rw [rowLt_iff_rowKey ha.1 ha.2 hb.1 hb.2]
          by_contra hge; push Not at hge
          have hne : rowKey B a ≠ rowKey B b := by
            intro heq
            have h1' : ¬ rowLt a b := by rw [rowLt_iff_rowKey ha.1 ha.2 hb.1 hb.2]; omega
            have h2' : ¬ rowLt b a := by rw [rowLt_iff_rowKey hb.1 hb.2 ha.1 ha.2]; omega
            rcases rowLe_total a b with h | h
            · exact h1' (rowLt_of_le_ne h hab)
            · exact h2' (rowLt_of_le_ne h (Ne.symm hab))
          have hgt : rowKey B b + 1 ≤ rowKey B a := by omega
          have hmul : (rowKey B b + 1) * base ≤ rowKey B a * base := Nat.mul_le_mul_right base hgt
          have hadd : rowKey B b * base + base = (rowKey B b + 1) * base := by ring
          omega

private theorem listRowLt_of_first_diff {L₁ L₂ : List (ℕ × ℕ)} (hlen : L₁.length = L₂.length)
    (j : ℕ) (hj : j < L₁.length)
    (hpre : ∀ i (hi : i < j), L₁[i]'(by omega) = L₂[i]'(by omega))
    (hlt : rowLt (L₁[j]'hj) (L₂[j]'(by omega))) :
    listRowLt L₁ L₂ := by
  induction L₁ generalizing L₂ j with
  | nil => simp at hj
  | cons a xs ih =>
    cases L₂ with
    | nil => simp at hlen
    | cons b ys =>
      cases j with
      | zero => exact Or.inl hlt
      | succ j' =>
        have hab : a = b := hpre 0 (Nat.zero_lt_succ j')
        subst hab
        refine Or.inr ⟨rfl, ih (by simpa using hlen) j' (by simpa using hj) ?_ (by simpa using hlt)⟩
        intro i hi
        exact hpre (i + 1) (Nat.succ_lt_succ hi)

private theorem insertRow_perm (x : ℕ × ℕ) : ∀ L, (insertRow x L).Perm (x :: L)
  | [] => List.Perm.refl _
  | y :: ys => by
      unfold insertRow
      dsimp only
      cases (match Nat.ble (Nat.add y.1 1) x.1 with
        | true => true
        | false => match Nat.beq x.1 y.1 with | false => false | true => Nat.ble x.2 y.2)
      · exact (List.Perm.cons y (insertRow_perm x ys)).trans (List.Perm.swap x y ys)
      · exact List.Perm.refl _

private theorem insertRow_sorted (x : ℕ × ℕ) :
    ∀ {L}, L.Pairwise rowLe → (insertRow x L).Pairwise rowLe
  | [], _ => by simp [insertRow]
  | y :: ys, hpw => by
      unfold insertRow
      dsimp only
      have hcond : (match Nat.ble (Nat.add y.1 1) x.1 with
          | true => true
          | false => match Nat.beq x.1 y.1 with | false => false | true => Nat.ble x.2 y.2) = true ↔
          rowLe x y := by
        unfold rowLe
        change (match Nat.ble (y.1 + 1) x.1 with
          | true => true
          | false => match Nat.beq x.1 y.1 with | false => false | true => Nat.ble x.2 y.2) = true ↔ _
        by_cases h1 : y.1 + 1 ≤ x.1
        · have hb1 : Nat.ble (y.1 + 1) x.1 = true := by simpa [Nat.ble_eq] using h1
          simp [hb1, show y.1 < x.1 by omega]
        · have hb1 : Nat.ble (y.1 + 1) x.1 = false := by
            cases h : Nat.ble (y.1 + 1) x.1
            · rfl
            · exact absurd (by simpa [Nat.ble_eq] using h) h1
          simp only [hb1]
          by_cases h2 : x.1 = y.1
          · have hbq : Nat.beq x.1 y.1 = true := Nat.beq_eq.mpr h2
            simp only [hbq, Nat.ble_eq]; omega
          · have hbq : Nat.beq x.1 y.1 = false := by
              cases h : Nat.beq x.1 y.1
              · rfl
              · exact absurd (Nat.eq_of_beq_eq_true h) h2
            simp [hbq, h2, show ¬ y.1 < x.1 by omega]
      cases hc : (match Nat.ble (Nat.add y.1 1) x.1 with
        | true => true
        | false => match Nat.beq x.1 y.1 with | false => false | true => Nat.ble x.2 y.2)
      · dsimp only
        have hnotle : ¬ rowLe x y := fun h => by rw [← hcond] at h; rw [hc] at h; cases h
        have hyx : rowLe y x := by rcases rowLe_total x y with h | h; exact absurd h hnotle; exact h
        rcases List.pairwise_cons.mp hpw with ⟨hy_ys, hys_pw⟩
        refine List.pairwise_cons.mpr ⟨fun z hz => ?_, insertRow_sorted x hys_pw⟩
        rcases List.mem_cons.mp ((insertRow_perm x ys).subset hz) with rfl | hzy
        · exact hyx
        · exact hy_ys z hzy
      · dsimp only
        have hxy : rowLe x y := hcond.mp hc
        rcases List.pairwise_cons.mp hpw with ⟨hy_ys, hys_pw⟩
        refine List.pairwise_cons.mpr ⟨fun z hz => ?_, hpw⟩
        rcases List.mem_cons.mp hz with rfl | hzy
        · exact hxy
        · exact rowLe_trans hxy (hy_ys z hzy)

private theorem permAndSort_spec (p2s : List ℕ) :
    ∀ (rs : List Mask) (acc : List (ℕ × ℕ)),
      acc.Pairwise rowLe →
      (permAndSort p2s rs acc).Pairwise rowLe ∧
      (permAndSort p2s rs acc).Perm (rs.map (fun r => (r.d, applyPermMask r.m p2s 0)) ++ acc)
  | [], acc, hacc => ⟨hacc, by simp [permAndSort]⟩
  | r :: rs, acc, hacc => by
      unfold permAndSort
      have ih := permAndSort_spec p2s rs (insertRow (r.d, applyPermMask r.m p2s 0) acc)
        (insertRow_sorted _ hacc)
      refine ⟨ih.1, ih.2.trans ?_⟩
      have hp1 : (rs.map (fun r => (r.d, applyPermMask r.m p2s 0)) ++ insertRow (r.d, applyPermMask r.m p2s 0) acc).Perm
          (rs.map (fun r => (r.d, applyPermMask r.m p2s 0)) ++ (r.d, applyPermMask r.m p2s 0) :: acc) :=
        List.Perm.append_left _ (insertRow_perm _ acc)
      exact hp1.trans List.perm_middle

private theorem revMasks_eq : ∀ (L acc : List Mask), revMasks L acc = L.reverse ++ acc
  | [], acc => by simp [revMasks]
  | x :: xs, acc => by simp [revMasks, revMasks_eq xs (x :: acc)]

private theorem lexLt_iff :
    ∀ (xs : List (ℕ × ℕ)) (ys : List Mask),
      xs.length = ys.length →
      (lexLt xs ys = true ↔ listRowLt xs (ys.map maskPair))
  | [], [], _ => by simp [lexLt, listRowLt]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | (d1, m1) :: xs, r :: ys, hlen => by
      unfold lexLt
      simp only [List.map_cons, listRowLt, maskPair, rowLt]
      by_cases hd : d1 = r.d
      · have hbq : Nat.beq d1 r.d = true := Nat.beq_eq.mpr hd
        simp only [hbq]
        by_cases hm : m1 = r.m
        · have hbm : Nat.beq m1 r.m = true := Nat.beq_eq.mpr hm
          simp only [hbm]
          rw [lexLt_iff xs ys (by simpa using hlen), hd, hm]
          simp
        · have hbm : Nat.beq m1 r.m = false := by
            cases h : Nat.beq m1 r.m
            · rfl
            · exact absurd (Nat.eq_of_beq_eq_true h) hm
          simp only [hbm]
          change Nat.ble (m1 + 1) r.m = true ↔ _
          rw [Nat.ble_eq]
          constructor
          · intro hlt; left; right; exact ⟨hd, by omega⟩
          · rintro ((hlt | ⟨_, hlt⟩) | ⟨heq, _⟩)
            · omega
            · omega
            · exact absurd (Prod.mk.inj heq).2 hm
      · have hbq : Nat.beq d1 r.d = false := by
          cases h : Nat.beq d1 r.d
          · rfl
          · exact absurd (Nat.eq_of_beq_eq_true h) hd
        simp only [hbq]
        change Nat.ble (r.d + 1) d1 = true ↔ _
        rw [Nat.ble_eq]
        constructor
        · intro hlt; left; left; omega
        · rintro ((hlt | ⟨heq, _⟩) | ⟨heq, _⟩)
          · omega
          · exact absurd heq hd
          · exact absurd (Prod.mk.inj heq).1 hd

private theorem checkSymWitness_sound {B code : ℕ} (hB : B = 9 ∨ B = 10 ∨ B = 11)
    {prev : List Mask}
    (hok : checkSymWitness B (all16t B) (triSumt B) code prev = true) :
    ∃ (π : Equiv.Perm (Fin B)) (Q : List (ℕ × ℕ)),
      Q.Pairwise rowLe ∧
      Q.Perm (prev.reverse.map fun r => (r.d, permMask B π r.m)) ∧
      listRowLt Q (prev.reverse.map maskPair) := by
  unfold checkSymWitness at hok
  rcases hup : unpackPermShortGo B (all16t B) (triSumt B) (Nat.sub B 1) code 0 0 with ⟨ok, p2s⟩
  rw [hup] at hok
  cases ok
  · cases hok
  · dsimp only at hok
    rcases unpackPermShort_equiv hB hup with ⟨π, rfl⟩
    have hps := permAndSort_spec (List.ofFn fun j : Fin B => 2 ^ (π j).val) prev [] (by simp)
    rw [List.append_nil] at hps
    have hlen : (permAndSort (List.ofFn fun j : Fin B => 2 ^ (π j).val) prev []).length =
        (revMasks prev []).length := by
      rw [hps.2.length_eq, revMasks_eq, List.append_nil]; simp
    have hlt := (lexLt_iff _ _ hlen).mp hok
    rw [revMasks_eq, List.append_nil] at hlt
    refine ⟨π, permAndSort (List.ofFn fun j : Fin B => 2 ^ (π j).val) prev [], hps.1, ?_, hlt⟩
    have hperm_rev : (prev.map fun r => (r.d, applyPermMask r.m (List.ofFn fun j : Fin B => 2 ^ (π j).val) 0)).Perm
        (prev.reverse.map fun r => (r.d, permMask B π r.m)) := by
      have heq_fn : (fun r : Mask => (r.d, applyPermMask r.m (List.ofFn fun j : Fin B => 2 ^ (π j).val) 0)) =
          (fun r : Mask => (r.d, permMask B π r.m)) := by
        funext r; rw [applyPermMask_eq_permMask]
      rw [heq_fn]
      exact (List.reverse_perm prev).symm.map _
    exact hps.2.trans hperm_rev

private theorem sublist_of_sorted_of_perm_append :
    ∀ {R' Q T : List (ℕ × ℕ)},
      Q.Pairwise rowLe → R'.Pairwise rowLe → (Q ++ T).Perm R' → Q.Sublist R'
  | [], Q, T, _, _, hperm => by
      have hlen := hperm.length_eq
      simp at hlen
      cases Q with
      | nil => exact List.Sublist.slnil
      | cons _ _ => simp at hlen
  | a :: R'', [], _, _, _, _ => List.nil_sublist _
  | a :: R'', q :: Q', T, hQ, hR, hperm => by
      rcases List.pairwise_cons.mp hR with ⟨ha_R, hR''⟩
      rcases List.pairwise_cons.mp hQ with ⟨hq_Q, hQ'⟩
      by_cases hqa : q = a
      · subst hqa
        have hperm' : (Q' ++ T).Perm R'' := List.Perm.cons_inv hperm
        exact List.Sublist.cons_cons q (sublist_of_sorted_of_perm_append hQ' hR'' hperm')
      · have hq_mem : q ∈ a :: R'' := hperm.subset (List.mem_cons_self ..)
        rcases List.mem_cons.mp hq_mem with rfl | hq_R
        · exact absurd rfl hqa
        · have haq : rowLe a q := ha_R q hq_R
          have ha_not_Q' : a ∉ Q' := fun haQ => hqa (rowLe_antisymm (hq_Q a haQ) haq)
          have ha_mem : a ∈ q :: Q' ++ T := hperm.symm.subset (List.mem_cons_self ..)
          have ha_T : a ∈ T := by
            rcases List.mem_cons.mp ha_mem with h | h
            · exact absurd h.symm hqa
            · rcases List.mem_append.mp h with h | h
              · exact absurd h ha_not_Q'
              · exact h
          have hTperm : T.Perm (a :: T.erase a) := List.perm_cons_erase ha_T
          have hperm1 : (a :: ((q :: Q') ++ T.erase a)).Perm (a :: R'') := by
            have h1 : (a :: ((q :: Q') ++ T.erase a)).Perm ((q :: Q') ++ a :: T.erase a) := List.perm_middle.symm
            exact h1.trans ((List.Perm.append_left (q :: Q') hTperm.symm).trans hperm)
          have hperm2 : ((q :: Q') ++ T.erase a).Perm R'' := List.Perm.cons_inv hperm1
          exact List.Sublist.cons a (sublist_of_sorted_of_perm_append (List.pairwise_cons.mpr ⟨hq_Q, hQ'⟩) hR'' hperm2)

private theorem sublist_getElem_le_of_sorted {S L : List (ℕ × ℕ)}
    (hL : L.Pairwise rowLe) (hsub : S.Sublist L) :
    ∀ (i : ℕ) (hi : i < S.length), rowLe (L[i]'(Nat.lt_of_lt_of_le hi hsub.length_le)) S[i] := by
  induction hsub with
  | slnil => intro i hi; simp at hi
  | cons_cons a hsub' ih =>
    intro i hi
    cases i with
    | zero => exact rowLe_refl a
    | succ i' =>
      exact ih (List.pairwise_cons.mp hL).2 i' (by simpa using hi)
  | cons a hsub' ih =>
    rcases List.pairwise_cons.mp hL with ⟨ha_L, hL'⟩
    intro i hi
    cases i with
    | zero =>
      exact ha_L _ (hsub'.subset (List.getElem_mem hi))
    | succ i' =>
      have hS_pw : _ := hL'.sublist hsub'
      have h1 := ih hL' i' (by omega)
      have h2 : rowLe _ _ := (List.pairwise_iff_getElem.mp hS_pw) i' (i' + 1) (by omega) hi (Nat.lt_succ_self i')
      exact rowLe_trans h1 h2

private theorem listRowLt_of_pointwise_le {R' R Q : List (ℕ × ℕ)} {k : ℕ}
    (hRlen : R'.length = R.length) (hk : k ≤ R.length)
    (hQlen : Q.length = k)
    (hle : ∀ i (hi : i < k), rowLe (R'[i]'(by omega)) (Q[i]'(by omega)))
    (hlt : listRowLt Q (R.take k)) :
    listRowLt R' R := by
  have hex : ∃ j, ∃ (hj : j < k), (∀ i (hi : i < j), Q[i]'(by omega) = R[i]'(by omega)) ∧
      rowLt (Q[j]'(by omega)) (R[j]'(by omega)) := by
    clear hle hRlen
    induction k generalizing Q R with
    | zero =>
      cases Q with | nil => simp [listRowLt] at hlt | cons _ _ => simp at hQlen
    | succ k' ih =>
      cases Q with
      | nil => simp at hQlen
      | cons q Q' =>
        cases R with
        | nil => simp at hk
        | cons r R1 =>
          simp only [List.take_succ_cons, listRowLt] at hlt
          rcases hlt with hqr | ⟨rfl, htail⟩
          · exact ⟨0, Nat.zero_lt_succ k', fun _ h => by omega, hqr⟩
          · rcases ih (by simpa using hk) (by simpa using hQlen) htail with ⟨j', hj', hpre, hltj⟩
            refine ⟨j' + 1, Nat.succ_lt_succ hj', fun i hi => ?_, by simpa using hltj⟩
            cases i with
            | zero => rfl
            | succ i' => exact hpre i' (Nat.lt_of_succ_lt_succ hi)
  rcases hex with ⟨j, hj, hpreQ, hltQ⟩
  have hleR : ∀ i (hi : i ≤ j), rowLe (R'[i]'(by omega)) (R[i]'(by omega)) := by
    intro i hi
    by_cases hij : i = j
    · subst hij; exact rowLe_of_lt (rowLt_of_le_of_lt (hle i hj) hltQ)
    · have := hpreQ i (by omega)
      rw [← this]; exact hle i (by omega)
  have hltR : rowLt (R'[j]'(by omega)) (R[j]'(by omega)) := rowLt_of_le_of_lt (hle j hj) hltQ
  have hneR : R'[j]'(by omega) ≠ R[j]'(by omega) := fun heq => rowLt_irrefl _ (heq ▸ hltR)
  have hex2 : ∃ i₀, ∃ (_ : i₀ ≤ j), R'[i₀]'(by omega) ≠ R[i₀]'(by omega) := ⟨j, le_refl j, hneR⟩
  let i₀ := Nat.find hex2
  have hi₀_spec : ∃ (_ : i₀ ≤ j), R'[i₀]'(by omega) ≠ R[i₀]'(by omega) := Nat.find_spec hex2
  rcases hi₀_spec with ⟨hi₀_le, hi₀_ne⟩
  have hi₀_min : ∀ i (hi : i < i₀), R'[i]'(by omega) = R[i]'(by omega) := by
    intro i hi
    by_contra hne
    exact Nat.find_min hex2 hi ⟨by omega, hne⟩
  exact listRowLt_of_first_diff hRlen i₀ (by omega) hi₀_min
    (rowLt_of_le_ne (hleR i₀ hi₀_le) hi₀_ne)

private structure ValidFull (B M W minRow maxRow minCol maxPair : ℕ) (full : List Mask) : Prop where
  len : full.length = M
  ok : ∀ r ∈ full, MaskOK B r ∧ minRow ≤ r.d ∧ r.d ≤ maxRow
  sumW : (full.map (fun r => r.d)).sum = W
  quad : (full.map (fun r => c4 r.d)).sum ≤ 2 * c4 B
  colLb : ∀ c < B, minCol ≤ (full.map (fun r => bitNat r.m c)).sum
  pairUb : ∀ i j, (hi : i < full.length) → (hj : j < full.length) → i < j →
    interB B full[i].m full[j].m ≤ maxPair
  noK34 : ∀ i j k, (hi : i < full.length) → (hj : j < full.length) → (hk : k < full.length) →
    i < j → j < k → inter3B B full[i].m full[j].m full[k].m < 4
  sorted : full.Pairwise (fun a b => rowLe (maskPair a) (maskPair b))
  ties : ∀ (P tail : List Mask) (r : Mask), full = P ++ r :: tail →
    ∀ c < B - 1, (∀ p ∈ P, bitAt p.m c = bitAt p.m (c + 1)) →
      ¬ (bitAt r.m c = false ∧ bitAt r.m (c + 1) = true)
  canon : ∀ (P tail : List Mask), full = P ++ tail →
    ∀ (π : Equiv.Perm (Fin B)) (Q : List (ℕ × ℕ)),
      Q.Pairwise rowLe →
      Q.Perm (P.map fun r => (r.d, permMask B π r.m)) →
      ¬ listRowLt Q (P.map maskPair)

private theorem exists_eq_weight_of_ge {m n s t W : ℕ}
    (M : Fin m → Fin n → Bool) (hfree : ¬ HasKst s t M) (hW : W ≤ onesRect M) :
    ∃ M' : Fin m → Fin n → Bool, ¬ HasKst s t M' ∧ onesRect M' = W := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hW
  induction k generalizing M with
  | zero => exact ⟨M, hfree, by omega⟩
  | succ k ih =>
    have hpos : 0 < onesRect M := by omega
    unfold onesRect at hpos
    obtain ⟨rc, hrc⟩ := Finset.card_pos.mp hpos
    let M1 : Fin m → Fin n → Bool := fun r c => if (r, c) = rc then false else M r c
    have hfree1 : ¬ HasKst s t M1 := by
      rintro ⟨rs, cs, hrs, hcs, hall⟩
      refine hfree ⟨rs, cs, hrs, hcs, fun r hr c hc => ?_⟩
      have h1 := hall r hr c hc
      simp only [M1] at h1
      split at h1 <;> simp_all only [Bool.false_eq_true]
    have hones1 : onesRect M1 = onesRect M - 1 := by
      unfold onesRect
      have heq : (Finset.univ.filter fun p : Fin m × Fin n => M1 p.1 p.2 = true) =
          (Finset.univ.filter fun p : Fin m × Fin n => M p.1 p.2 = true).erase rc := by
        ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, M1]
        by_cases hp : p = rc
        · subst hp; simp
        · simp [hp]
      rw [heq, Finset.card_erase_of_mem hrc]
    exact ih M1 hfree1 (by omega) (by omega)

private theorem c4_eq_choose (d : ℕ) (hd : d ≤ 12) : c4 d = d.choose 4 := by
  interval_cases d <;> rfl

private theorem exists_validFull_of_mat {m B W minRow maxRow minCol maxPair : ℕ}
    (hB11 : B ≤ 11)
    (M : Fin m → Fin B → Bool) (hfree : ¬ HasKst 3 4 M) (hW : onesRect M = W)
    (hminR : ∀ r : Fin m, minRow ≤ rowDeg M r)
    (hmaxR : ∀ r : Fin m, rowDeg M r ≤ maxRow)
    (hminC : ∀ c : Fin B, minCol ≤ colDeg M c)
    (hpair : ∀ r₁ r₂ : Fin m, r₁ ≠ r₂ →
      (Finset.univ.filter fun c : Fin B => M r₁ c = true ∧ M r₂ c = true).card ≤ maxPair) :
    ∃ full : List Mask, ValidFull B m W minRow maxRow minCol maxPair full := by
  let rowMaskOf : (Fin m → Fin B → Bool) → Fin m → ℕ := fun A i =>
    ∑ c : Fin B, (if A i c = true then 1 else 0) * 2 ^ c.val
  have hrowMask_lt : ∀ (A : Fin m → Fin B → Bool) (i : Fin m), rowMaskOf A i < 2 ^ B := by
    intro A i
    unfold rowMaskOf
    have heq : ∑ c : Fin B, (if A i c = true then 1 else 0) * 2 ^ c.val =
        ∑ c ∈ Finset.range B, (if h : c < B then if A i ⟨c, h⟩ = true then 1 else 0 else 0) * 2 ^ c := by
      rw [← Fin.sum_univ_eq_sum_range]; refine Finset.sum_congr rfl fun c _ => by simp [c.isLt]
    rw [heq]
    exact sum_base_lt (base := 2) (by omega) B _ fun c hc => by simp [hc]; split_ifs <;> omega
  have hrowMask_bit : ∀ (A : Fin m → Fin B → Bool) (i : Fin m) (c : Fin B),
      bitAt (rowMaskOf A i) c.val = A i c := by
    intro A i c
    unfold rowMaskOf
    have heq : ∑ j : Fin B, (if A i j = true then 1 else 0) * 2 ^ j.val =
        ∑ j ∈ Finset.range B, (if h : j < B then if A i ⟨j, h⟩ = true then 1 else 0 else 0) * 2 ^ j := by
      rw [← Fin.sum_univ_eq_sum_range]; refine Finset.sum_congr rfl fun j _ => by simp [j.isLt]
    have hdig := sum_base_div_mod (base := 2) (by omega) c.isLt
      (fun j => if h : j < B then if A i ⟨j, h⟩ = true then 1 else 0 else 0)
      (fun j hj => by simp [hj]; split_ifs <;> omega)
    rw [← heq] at hdig
    simp only [c.isLt, ↓reduceDIte] at hdig
    change ((∑ j : Fin B, (if A i j = true then 1 else 0) * 2 ^ j.val) / 2 ^ c.val % 2 == 1) = A i c
    rw [hdig]
    cases h : A i c <;> simp
  have hrowMask_pop : ∀ (A : Fin m → Fin B → Bool) (i : Fin m), popB B (rowMaskOf A i) = rowDeg A i := by
    intro A i
    unfold popB rowDeg
    rw [← Fin.sum_univ_eq_sum_range, Finset.card_filter]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp [bitNat, hrowMask_bit A i c]
  let applyST : Equiv.Perm (Fin m) × Equiv.Perm (Fin B) → (Fin m → Fin B → Bool) :=
    fun st i j => M (st.1 i) (st.2 j)
  let pairsOf : (Fin m → Fin B → Bool) → List (ℕ × ℕ) :=
    fun A => List.ofFn fun i : Fin m => (rowDeg A i, rowMaskOf A i)
  have hpairs_valid : ∀ A p, p ∈ pairsOf A → p.1 ≤ B ∧ p.2 < 2 ^ B := by
    intro A p hp
    rcases List.mem_ofFn.mp hp with ⟨i, rfl⟩
    exact ⟨rowDeg_le A i, hrowMask_lt A i⟩
  obtain ⟨st, _, hmin⟩ := Finset.exists_min_image
    (Finset.univ : Finset (Equiv.Perm (Fin m) × Equiv.Perm (Fin B)))
    (fun st => listRowKey B (pairsOf (applyST st))) Finset.univ_nonempty
  let A : Fin m → Fin B → Bool := applyST st
  let full : List Mask := List.ofFn fun i : Fin m => mkMask B (rowMaskOf A i)
  have hA_free : ¬ HasKst 3 4 A := by
    rintro ⟨rs, cs, hrs, hcs, hall⟩
    refine hfree ⟨rs.map st.1.toEmbedding, cs.map st.2.toEmbedding, by simp [hrs], by simp [hcs], ?_⟩
    intro r hr c hc
    rcases Finset.mem_map.mp hr with ⟨i, hi, rfl⟩
    rcases Finset.mem_map.mp hc with ⟨j, hj, rfl⟩
    exact hall i hi j hj
  have hA_ones : onesRect A = W := by
    rw [← hW]; unfold onesRect
    refine Finset.card_bij (fun p _ => (st.1 p.1, st.2 p.2)) ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
    · intro p₁ _ p₂ _ h; exact Prod.ext (st.1.injective (Prod.mk.inj h).1) (st.2.injective (Prod.mk.inj h).2)
    · intro q hq; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      exact ⟨(st.1.symm q.1, st.2.symm q.2), by simp [A, applyST, hq], by simp⟩
  have hfull_len : full.length = m := by simp [full]
  have hfull_get : ∀ i : Fin m, full[i.val]'(by simp [full]) = mkMask B (rowMaskOf A i) := fun i => by simp [full]
  have hfull_m : ∀ i : Fin m, (full[i.val]'(by simp [full])).m = rowMaskOf A i := fun i => by
    rw [hfull_get i]; exact (mkMask_ok (hrowMask_lt A i)).2
  have hfull_d : ∀ i : Fin m, (full[i.val]'(by simp [full])).d = rowDeg A i := fun i => by
    have hok := (mkMask_ok (hrowMask_lt A i)).1
    rw [hfull_get i, hok.hd, (mkMask_ok (hrowMask_lt A i)).2, hrowMask_pop]
  have hpairs_eq : full.map maskPair = pairsOf A := by
    apply List.ext_getElem (by simp [full, pairsOf])
    intro i hi1 hi2
    simp only [List.getElem_map, maskPair, pairsOf, List.getElem_ofFn]
    exact Prod.ext (hfull_d ⟨i, by simpa [full] using hi1⟩) (hfull_m ⟨i, by simpa [full] using hi1⟩)
  have hmin_lt : ∀ (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin B)),
      ¬ listRowLt (pairsOf fun i j => A (σ i) (τ j)) (pairsOf A) := by
    intro σ τ hlt
    have hkey := (listRowLt_iff_key _ _ (by simp [pairsOf]) (hpairs_valid _) (hpairs_valid _)).mp hlt
    have hle := hmin (σ.trans st.1, τ.trans st.2) (Finset.mem_univ _)
    have heq : applyST (σ.trans st.1, τ.trans st.2) = fun i j => A (σ i) (τ j) := rfl
    rw [heq] at hle
    change listRowKey B (pairsOf A) ≤ listRowKey B (pairsOf fun i j => A (σ i) (τ j)) at hle
    omega
  have hA_rowDeg : ∀ i : Fin m, rowDeg A i = rowDeg M (st.1 i) := by
    intro i; unfold rowDeg
    refine Finset.card_bij (fun c _ => st.2 c) ?_ ?_ ?_
    · intro c hc; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢; exact hc
    · intro c₁ _ c₂ _ h; exact st.2.injective h
    · intro c hc; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      exact ⟨st.2.symm c, by simp [A, applyST, hc], by simp⟩
  have hA_colDeg : ∀ c : Fin B, colDeg A c = colDeg M (st.2 c) := by
    intro c; unfold colDeg
    refine Finset.card_bij (fun r _ => st.1 r) ?_ ?_ ?_
    · intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; exact hr
    · intro r₁ _ r₂ _ h; exact st.1.injective h
    · intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      exact ⟨st.1.symm r, by simp [A, applyST, hr], by simp⟩
  refine ⟨full, hfull_len, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    rcases List.mem_ofFn.mp hr with ⟨i, rfl⟩
    have hok := (mkMask_ok (hrowMask_lt A i)).1
    have hd : (mkMask B (rowMaskOf A i)).d = rowDeg A i := by
      rw [hok.hd, (mkMask_ok (hrowMask_lt A i)).2, hrowMask_pop]
    rw [hd, hA_rowDeg i]
    exact ⟨hok, hminR (st.1 i), hmaxR (st.1 i)⟩
  · rw [← hA_ones, ← sum_rowDeg A]
    have : full.map (fun r => r.d) = List.ofFn (fun i : Fin m => rowDeg A i) := by
      apply List.ext_getElem (by simp [full])
      intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_ofFn]
      exact hfull_d ⟨i, by simpa [full] using hi1⟩
    rw [this, List.sum_ofFn]
  · have hq := sum_choose4_le A hA_free
    have : full.map (fun r => c4 r.d) = List.ofFn (fun i : Fin m => (rowDeg A i).choose 4) := by
      apply List.ext_getElem (by simp [full])
      intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_ofFn]
      rw [hfull_d ⟨i, by simpa [full] using hi1⟩, c4_eq_choose _ (by have := rowDeg_le A ⟨i, by simpa [full] using hi1⟩; omega)]
    rw [this, List.sum_ofFn, c4_eq_choose B (by omega)]
    exact hq
  · intro c hc
    have h1 : (full.map (fun r => bitNat r.m c)).sum = colDeg A ⟨c, hc⟩ := by
      have : full.map (fun r => bitNat r.m c) = List.ofFn (fun i : Fin m => if A i ⟨c, hc⟩ = true then 1 else 0) := by
        apply List.ext_getElem (by simp [full])
        intro i hi1 hi2
        simp only [List.getElem_map, List.getElem_ofFn]
        rw [hfull_m ⟨i, by simpa [full] using hi1⟩]
        simpa [bitNat] using congrArg (fun b => if b = true then 1 else 0)
          (hrowMask_bit A ⟨i, by simpa [full] using hi1⟩ ⟨c, hc⟩)
      rw [this, List.sum_ofFn]; unfold colDeg; rw [Finset.card_filter]
    rw [h1, hA_colDeg ⟨c, hc⟩]
    exact hminC (st.2 ⟨c, hc⟩)
  · intro i j hi hj hij
    rw [hfull_m ⟨i, by simpa [full] using hi⟩, hfull_m ⟨j, by simpa [full] using hj⟩]
    have hinter : interB B (rowMaskOf A ⟨i, by simpa [full] using hi⟩) (rowMaskOf A ⟨j, by simpa [full] using hj⟩) =
        (Finset.univ.filter fun c : Fin B => A ⟨i, by simpa [full] using hi⟩ c = true ∧ A ⟨j, by simpa [full] using hj⟩ c = true).card := by
      unfold interB; rw [← Fin.sum_univ_eq_sum_range, Finset.card_filter]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp [bitNat, hrowMask_bit]
      cases A ⟨i, by simpa [full] using hi⟩ c <;> cases A ⟨j, by simpa [full] using hj⟩ c <;> simp
    rw [hinter]
    have hcard_eq : (Finset.univ.filter fun c : Fin B => A ⟨i, by simpa [full] using hi⟩ c = true ∧ A ⟨j, by simpa [full] using hj⟩ c = true).card =
        (Finset.univ.filter fun c : Fin B => M (st.1 ⟨i, by simpa [full] using hi⟩) c = true ∧ M (st.1 ⟨j, by simpa [full] using hj⟩) c = true).card := by
      refine Finset.card_bij (fun c _ => st.2 c) ?_ ?_ ?_
      · intro c hc; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢; exact hc
      · intro c₁ _ c₂ _ h; exact st.2.injective h
      · intro c hc; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
        exact ⟨st.2.symm c, by simp [A, applyST, hc], by simp⟩
    rw [hcard_eq]
    exact hpair _ _ (fun heq => by have := st.1.injective heq; simp [Fin.ext_iff] at this; omega)
  · intro i j k hi hj hk hij hjk
    rw [hfull_m ⟨i, by simpa [full] using hi⟩, hfull_m ⟨j, by simpa [full] using hj⟩, hfull_m ⟨k, by simpa [full] using hk⟩]
    let ci : Fin m := ⟨i, by simpa [full] using hi⟩
    let cj : Fin m := ⟨j, by simpa [full] using hj⟩
    let ck : Fin m := ⟨k, by simpa [full] using hk⟩
    have hinter3 : inter3B B (rowMaskOf A ci) (rowMaskOf A cj) (rowMaskOf A ck) =
        (Finset.univ.filter fun c : Fin B => A ci c = true ∧ A cj c = true ∧ A ck c = true).card := by
      unfold inter3B; rw [← Fin.sum_univ_eq_sum_range, Finset.card_filter]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp [bitNat, hrowMask_bit]
      cases A ci c <;> cases A cj c <;> cases A ck c <;> simp
    rw [hinter3]
    by_contra hge; push Not at hge
    obtain ⟨cs, hcs_sub, hcs_card⟩ := Finset.exists_subset_card_eq hge
    let rs : Finset (Fin m) := {ci, cj, ck}
    have hrs_card : rs.card = 3 := by
      have h1 : ci ≠ cj := fun h => by simp [ci, cj, Fin.ext_iff] at h; omega
      have h2 : ci ≠ ck := fun h => by simp [ci, ck, Fin.ext_iff] at h; omega
      have h3 : cj ≠ ck := fun h => by simp [cj, ck, Fin.ext_iff] at h; omega
      simp [rs, Finset.card_insert_of_notMem, h1, h2, h3]
    refine hA_free ⟨rs, cs, hrs_card, hcs_card, fun r hr c hc => ?_⟩
    have hcf := (Finset.mem_filter.mp (hcs_sub hc)).2
    simp only [rs, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl
    · exact hcf.1
    · exact hcf.2.1
    · exact hcf.2.2
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    by_contra hnotle
    have hlt : rowLt (maskPair full[j]) (maskPair full[i]) := by
      rcases rowLe_total (maskPair full[i]) (maskPair full[j]) with h | h
      · exact absurd h hnotle
      · exact rowLt_of_le_ne h (fun heq => hnotle (heq ▸ rowLe_refl _))
    let fi : Fin m := ⟨i, by simpa [full] using hi⟩
    let fj : Fin m := ⟨j, by simpa [full] using hj⟩
    let σ : Equiv.Perm (Fin m) := Equiv.swap fi fj
    apply hmin_lt σ (Equiv.refl (Fin B))
    refine listRowLt_of_first_diff (by simp [pairsOf]) i (by simp [pairsOf]; exact fi.isLt) ?_ ?_
    · intro idx hidx
      have hne1 : (⟨idx, by omega⟩ : Fin m) ≠ fi := fun h => by simp [fi, Fin.ext_iff] at h; omega
      have hne2 : (⟨idx, by omega⟩ : Fin m) ≠ fj := fun h => by simp [fj, Fin.ext_iff] at h; omega
      simp only [pairsOf, List.getElem_ofFn, Equiv.refl_apply]
      have hsw : σ ⟨idx, by omega⟩ = ⟨idx, by omega⟩ := Equiv.swap_apply_of_ne_of_ne hne1 hne2
      exact Prod.ext (by unfold rowDeg; simp [hsw]) (by unfold rowMaskOf; simp [hsw])
    · simp only [pairsOf, List.getElem_ofFn, Equiv.refl_apply]
      have hsw : σ fi = fj := Equiv.swap_apply_left fi fj
      have h1 : (rowDeg (fun i j => A (σ i) j) fi, rowMaskOf (fun i j => A (σ i) j) fi) = maskPair full[j] := by
        have h1d : rowDeg (fun i j => A (σ i) j) fi = rowDeg A fj := by unfold rowDeg; simp [hsw]
        have h1m : rowMaskOf (fun i j => A (σ i) j) fi = rowMaskOf A fj := by unfold rowMaskOf; simp [hsw]
        exact Prod.ext (h1d.trans (hfull_d fj).symm) (h1m.trans (hfull_m fj).symm)
      have h2 : (rowDeg A fi, rowMaskOf A fi) = maskPair full[i] :=
        Prod.ext (hfull_d fi).symm (hfull_m fi).symm
      rw [h1, h2]; exact hlt
  · intro P tail r heq c hc htie ⟨h0, h1⟩
    let k := P.length
    have hk_lt : k < m := by
      have := congrArg List.length heq; simp [hfull_len] at this; omega
    let c0 : Fin B := ⟨c, by omega⟩
    let c1 : Fin B := ⟨c + 1, by omega⟩
    let τ : Equiv.Perm (Fin B) := Equiv.swap c0 c1
    apply hmin_lt (Equiv.refl (Fin m)) τ
    have hperm_mask : ∀ i : Fin m, rowMaskOf (fun a b => A a (τ b)) i = permMask B τ (rowMaskOf A i) := by
      intro i; unfold rowMaskOf permMask
      calc ∑ j : Fin B, (if A i (τ j) = true then 1 else 0) * 2 ^ j.val
          = ∑ j : Fin B, (if A i j = true then 1 else 0) * 2 ^ (τ j).val :=
            Fintype.sum_equiv τ _ _ fun j => by simp [τ]
        _ = ∑ j : Fin B, bitNat (rowMaskOf A i) j.val * 2 ^ (τ j).val :=
            Finset.sum_congr rfl fun j _ => by simp [bitNat, hrowMask_bit]
    have hperm_deg : ∀ i : Fin m, rowDeg (fun a b => A a (τ b)) i = rowDeg A i := by
      intro i; rw [← hrowMask_pop, hperm_mask, permMask_pop, hrowMask_pop]
    refine listRowLt_of_first_diff (by simp [pairsOf]) k (by simp [pairsOf]; exact hk_lt) ?_ ?_
    · intro idx hidx
      let fi : Fin m := ⟨idx, by omega⟩
      simp only [pairsOf, List.getElem_ofFn, Equiv.refl_apply]
      change (rowDeg (fun a b => A a (τ b)) fi, rowMaskOf (fun a b => A a (τ b)) fi) = (rowDeg A fi, rowMaskOf A fi)
      rw [hperm_deg fi, hperm_mask fi]
      congr 1
      apply mask_ext (permMask_lt τ _) (hrowMask_lt A fi)
      intro t ht
      have hmemP : full[idx]'(by omega) ∈ P := by
        have hget : full[idx]'(by omega) = P[idx]'(by omega) := by
          simp only [heq, List.getElem_append_left hidx]
        rw [hget]; exact List.getElem_mem _
      have hbt := permMask_bit τ (rowMaskOf A fi) ⟨t, ht⟩
      rw [hbt]
      by_cases ht0 : (⟨t, ht⟩ : Fin B) = c0
      · have : τ.symm ⟨t, ht⟩ = c1 := by rw [ht0]; simp [τ]
        rw [this]; have hEq := htie _ hmemP; rw [hfull_m fi] at hEq
        have hc0 : t = c := congrArg Fin.val ht0
        subst hc0; exact hEq.symm
      · by_cases ht1 : (⟨t, ht⟩ : Fin B) = c1
        · have : τ.symm ⟨t, ht⟩ = c0 := by rw [ht1]; simp [τ]
          rw [this]; have hEq := htie _ hmemP; rw [hfull_m fi] at hEq
          have hc1 : t = c + 1 := congrArg Fin.val ht1
          subst hc1; exact hEq
        · have : τ.symm ⟨t, ht⟩ = ⟨t, ht⟩ := by simp [τ, Equiv.swap_apply_of_ne_of_ne ht0 ht1]
          rw [this]
    · let fk : Fin m := ⟨k, hk_lt⟩
      simp only [pairsOf, List.getElem_ofFn, Equiv.refl_apply]
      change rowLt (rowDeg (fun a b => A a (τ b)) fk, rowMaskOf (fun a b => A a (τ b)) fk) (rowDeg A fk, rowMaskOf A fk)
      rw [hperm_deg fk, hperm_mask fk]
      right; refine ⟨rfl, ?_⟩
      have hfk : full[k]'(by omega) = r := by simp [heq, k]
      have hrm : rowMaskOf A fk = r.m := by rw [← hfull_m fk, hfk]
      rw [hrm]
      have hnew_lt : permMask B τ r.m + 2 ^ c = r.m := by
        unfold permMask
        have hrm_ok : r.m < 2 ^ B := by rw [← hrm]; exact hrowMask_lt A fk
        have hrm_sum := mask_eq_sum_bits B _ hrm_ok
        rw [← Fin.sum_univ_eq_sum_range] at hrm_sum
        have hsplit : ∀ f : Fin B → ℕ, ∑ j : Fin B, f j =
            f c0 + f c1 + ∑ j ∈ (Finset.univ.erase c0).erase c1, f j := by
          intro f
          have hne : c1 ≠ c0 := fun h => by simp [c0, c1, Fin.ext_iff] at h
          have h1 := Finset.add_sum_erase Finset.univ f (Finset.mem_univ c0)
          have h2 := Finset.add_sum_erase (Finset.univ.erase c0) f (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ c1⟩)
          omega
        rw [hsplit (fun j => bitNat r.m j.val * 2 ^ (τ j).val)]
        conv_rhs => rw [hrm_sum, hsplit (fun j => bitNat r.m j.val * 2 ^ j.val)]
        have hrest : ∑ j ∈ (Finset.univ.erase c0).erase c1, bitNat r.m j.val * 2 ^ (τ j).val =
            ∑ j ∈ (Finset.univ.erase c0).erase c1, bitNat r.m j.val * 2 ^ j.val := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have h1 : j ≠ c1 := (Finset.mem_erase.mp hj).1
          have h0' : j ≠ c0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          simp [τ, Equiv.swap_apply_of_ne_of_ne h0' h1]
        rw [hrest]
        have hτ0 : (τ c0).val = c + 1 := by simp [τ, c0, c1]
        have hτ1 : (τ c1).val = c := by simp [τ, c0, c1]
        have hb0 : bitNat r.m c0.val = 0 := by simp [bitNat, c0, h0]
        have hb1 : bitNat r.m c1.val = 1 := by simp [bitNat, c1, h1]
        rw [hτ0, hτ1, hb0, hb1]
        change 0 * 2 ^ (c + 1) + 1 * 2 ^ c + _ + 2 ^ c = 0 * 2 ^ c + 1 * 2 ^ (c + 1) + _
        have : 2 ^ (c + 1) = 2 ^ c + 2 ^ c := by rw [pow_succ]; ring
        omega
      have hpos : 0 < 2 ^ c := Nat.two_pow_pos c
      omega
  · intro P tail heq π Q hQ_pw hQ_perm hQ_lt
    let A' : Fin m → Fin B → Bool := fun i j => A i (π.symm j)
    have hA'_mask : ∀ i : Fin m, rowMaskOf A' i = permMask B π (rowMaskOf A i) := by
      intro i; unfold rowMaskOf permMask
      calc ∑ j : Fin B, (if A i (π.symm j) = true then 1 else 0) * 2 ^ j.val
          = ∑ j : Fin B, (if A i j = true then 1 else 0) * 2 ^ (π j).val :=
            (Fintype.sum_equiv π (fun j => (if A i j = true then 1 else 0) * 2 ^ (π j).val)
              (fun j => (if A i (π.symm j) = true then 1 else 0) * 2 ^ j.val) (fun j => by simp)).symm
        _ = ∑ j : Fin B, bitNat (rowMaskOf A i) j.val * 2 ^ (π j).val :=
            Finset.sum_congr rfl fun j _ => by simp [bitNat, hrowMask_bit]
    have hA'_deg : ∀ i : Fin m, rowDeg A' i = rowDeg A i := by
      intro i; rw [← hrowMask_pop, hA'_mask, permMask_pop, hrowMask_pop]
    obtain ⟨σ, _, hσmin⟩ := Finset.exists_min_image
      (Finset.univ : Finset (Equiv.Perm (Fin m)))
      (fun σ' => listRowKey B (pairsOf (fun i j => A' (σ' i) j))) Finset.univ_nonempty
    let R' : List (ℕ × ℕ) := pairsOf (fun i j => A' (σ i) j)
    have hR'_pw : R'.Pairwise rowLe := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      by_contra hnotle
      let fi : Fin m := ⟨i, by simpa [R', pairsOf] using hi⟩
      let fj : Fin m := ⟨j, by simpa [R', pairsOf] using hj⟩
      have hlt : rowLt (R'[j]'hj) (R'[i]'hi) := by
        rcases rowLe_total (R'[i]'hi) (R'[j]'hj) with h | h
        · exact absurd h hnotle
        · exact rowLt_of_le_ne h (fun h' => hnotle (h' ▸ rowLe_refl _))
      let σ2 : Equiv.Perm (Fin m) := (Equiv.swap fi fj).trans σ
      have hlt2 : listRowLt (pairsOf fun a b => A' (σ2 a) b) R' := by
        refine listRowLt_of_first_diff (by simp [R', pairsOf]) i (by simp [pairsOf]; exact fi.isLt) ?_ ?_
        · intro idx hidx
          have hiM : i < m := fi.isLt
          have hne1 : (⟨idx, by omega⟩ : Fin m) ≠ fi := fun h => by simp [fi, Fin.ext_iff] at h; omega
          have hne2 : (⟨idx, by omega⟩ : Fin m) ≠ fj := fun h => by simp [fj, Fin.ext_iff] at h; omega
          simp only [R', pairsOf, List.getElem_ofFn]
          unfold rowDeg rowMaskOf
          simp only [σ2, Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
        · simp only [R', pairsOf, List.getElem_ofFn] at hlt ⊢
          unfold rowDeg rowMaskOf at *
          simp only [σ2, Equiv.trans_apply, show (⟨i, by exact fi.isLt⟩ : Fin m) = fi from rfl, Equiv.swap_apply_left]
          exact hlt
      have hkey := (listRowLt_iff_key _ _ (by simp [pairsOf]) (hpairs_valid _) (hpairs_valid _)).mp hlt2
      have hle := hσmin σ2 (Finset.mem_univ _)
      change listRowKey B R' ≤ listRowKey B (pairsOf fun a b => A' (σ2 a) b) at hle
      exact (Nat.not_lt_of_le hle) hkey
    have hR'_perm : (full.map fun r => (r.d, permMask B π r.m)).Perm R' := by
      have h1 : full.map (fun r => (r.d, permMask B π r.m)) = pairsOf A' := by
        apply List.ext_getElem (by simp [full, pairsOf])
        intro i hi1 hi2
        simp only [List.getElem_map, pairsOf, List.getElem_ofFn]
        exact Prod.ext (by rw [hfull_d ⟨i, by simpa [full] using hi1⟩, hA'_deg])
          (by rw [hfull_m ⟨i, by simpa [full] using hi1⟩, hA'_mask])
      rw [h1]
      have h2 : R' = List.ofFn (fun i : Fin m => (rowDeg A' (σ i), rowMaskOf A' (σ i))) := by
        apply List.ext_getElem (by simp [R', pairsOf])
        intro i hi1 hi2
        simp only [R', pairsOf, List.getElem_ofFn]
        rfl
      rw [h2]
      exact (Equiv.Perm.ofFn_comp_perm σ (fun i : Fin m => (rowDeg A' i, rowMaskOf A' i))).symm
    have hQ_sub : Q.Sublist R' := by
      refine sublist_of_sorted_of_perm_append (T := tail.map (fun r => (r.d, permMask B π r.m))) hQ_pw hR'_pw ?_
      have h1 : (Q ++ tail.map (fun r => (r.d, permMask B π r.m))).Perm
          (P.map (fun r => (r.d, permMask B π r.m)) ++ tail.map (fun r => (r.d, permMask B π r.m))) :=
        List.Perm.append_right _ hQ_perm
      rw [← List.map_append, ← heq] at h1
      exact h1.trans hR'_perm
    have htake : (pairsOf A).take P.length = P.map maskPair := by
      rw [← hpairs_eq, heq, List.map_append, List.take_left' (by simp)]
    have hR'_lt : listRowLt R' (pairsOf A) := by
      refine listRowLt_of_pointwise_le (k := P.length) (by simp [R', pairsOf])
        (by have := congrArg List.length heq; simp [pairsOf, hfull_len] at this ⊢; omega)
        (by rw [hQ_perm.length_eq]; simp) ?_ (by rwa [htake])
      intro i hi
      exact sublist_getElem_le_of_sorted hR'_pw hQ_sub i (by rw [hQ_perm.length_eq]; simpa using hi)
    exact hmin_lt σ π.symm hR'_lt

/-- The final reduction only needs two rectangular bounds. The width-nine
    search is useful for deriving the first, but is not a separate premise. -/
private theorem upper_18_4_202_of_rect
    (ten : UpperRect 15 10 3 4 94) (eleven : UpperRect 15 11 3 4 100) :
    UpperBound 18 4 202 := by
  have t16 : UpperRect 16 10 3 4 100 := upperRect_rowDel ten (by decide)
  have t17 : UpperRect 17 10 3 4 106 := upperRect_rowDel t16 (by decide)
  have e16 : UpperRect 16 11 3 4 106 := upperRect_rowDel eleven (by decide)
  have e17 : UpperRect 17 11 3 4 112 := upperRect_rowDel e16 (by decide)
  have c12 : UpperRect 17 12 3 4 122 := upperRect_colDel e17 (by decide)
  have c13 : UpperRect 17 13 3 4 132 := upperRect_colDel c12 (by decide)
  have c14 : UpperRect 17 14 3 4 142 := upperRect_colDel c13 (by decide)
  have c15 : UpperRect 17 15 3 4 152 := upperRect_colDel c14 (by decide)
  have c16 : UpperRect 17 16 3 4 162 := upperRect_colDel c15 (by decide)
  have c17 : UpperRect 17 17 3 4 172 := upperRect_colDel c16 (by decide)
  have c18 : UpperRect 17 18 3 4 182 := upperRect_colDel c17 (by decide)
  let L : ℕ → ℕ := fun d =>
    [0,17,34,51,53,61,71,81,90,101,106,112,122,132,142,152,162,172,182].getD d 0
  refine upperBound_neighLoad L ?_ 13 146 (by decide) ?_ (by decide)
  · intro d hd
    interval_cases d
    · exact upperRect_trivial 17 0 3 4
    · exact upperRect_trivial 17 1 3 4
    · exact upperRect_trivial 17 2 3 4
    · exact upperRect_trivial 17 3 3 4
    · exact upperRect_rowRoman (by decide) (by decide)
    · exact upperRect_rowRoman (by decide) (by decide)
    · exact upperRect_rowRoman (by decide) (by decide)
    · exact upperRect_rowRoman (by decide) (by decide)
    · exact upperRect_rowRoman (by decide) (by decide)
    · exact upperRect_rowRoman (by decide) (by decide)
    · exact t17
    · exact e17
    · exact c12
    · exact c13
    · exact c14
    · exact c15
    · exact c16
    · exact c17
    · exact c18
  · intro d hd
    interval_cases d <;> decide

#print axioms exists_validFull_of_mat
#print axioms upper_18_4_202_of_rect

end LeapsInBounds.Proofs.ZarankiewiczUpper18_202
