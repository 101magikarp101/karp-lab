module

public import LeapsInBounds.Statements.Zarankiewicz
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Powerset

/-!
Zeros are neighborhoods. Every t rows must cover at least t+2 columns when n = 2t+1.
Deleting a singleton neighborhood preserves the required surplus of two.
When every row costs at least two zeros, many rows cost exactly two.
These two-element sets form small tree components, as quantified below.
-/

namespace LeapsInBounds.Proofs.ZarankiewiczOdd
open LeapsInBounds.Zarankiewicz Finset
variable {n : ℕ}
private abbrev Family (m : ℕ) := Fin m → Finset (Fin m)

private def expands (f : Family n) (S : Finset (Fin n)) (k : ℕ) :=
  ∀ A ⊆ S, A.card = k → k + 2 ≤ (A.biUnion f).card

private lemma restrict_expansion {f : Family n} {S A : Finset (Fin n)} {k : ℕ}
    (h : expands f S k) (ha : A ⊆ S) (hak : A.card ≤ k)
    (hc : (A.biUnion f).card ≤ A.card) :
    expands (fun i => f i \ A.biUnion f) (S \ A) (k - A.card) := by
  intro B hb he
  have hd : Disjoint A B := by
    exact disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp (hb hy)).2 hx
  have hu := h (A ∪ B) (union_subset ha (hb.trans sdiff_subset))
    (by rw [card_union_of_disjoint hd]; omega)
  have sub : (A ∪ B).biUnion f ⊆ A.biUnion f ∪ B.biUnion (fun i => f i \ A.biUnion f) := by
    intro x hx
    obtain ⟨i, hi, hix⟩ := mem_biUnion.mp hx
    by_cases hxA : x ∈ A.biUnion f
    · exact mem_union_left _ hxA
    refine mem_union_right _ (mem_biUnion.mpr ⟨i, ?_, mem_sdiff.mpr ⟨hix,hxA⟩⟩)
    exact (mem_union.mp hi).resolve_left fun hia => hxA (mem_biUnion.mpr ⟨i,hia,hix⟩)
  have := (card_le_card sub).trans (card_union_le _ _)
  omega

/-- Peel a largest group of at most k rows covering at most one extra column.
Every remaining row is disjoint from its columns, by maximality or expansion. -/
private lemma forest (f : Family n) (k : ℕ) (S : Finset (Fin n))
    (small : ∀ i ∈ S, (f i).card ≤ 2)
    (exp : expands f S (k+1))
    (tree : ∀ A ⊆ S, A.Nonempty → A.card ≤ k → A.card + 1 ≤ (A.biUnion f).card) :
    (k+1) * S.card ≤ k * (S.biUnion f).card := by
  classical
  by_cases he : S = ∅
  · simp [he]
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr he
  have hk : 0 < k := by
    by_contra! h
    have := exp {i} (singleton_subset_iff.mpr hi) (by simp; omega)
    simp at this
    have := small i hi
    omega
  let P := S.powerset.filter fun A => A.card ≤ k ∧ (A.biUnion f).card ≤ A.card + 1
  have hp : {i} ∈ P := by simp [P,hi,small i hi]; omega
  obtain ⟨A,hA,hmax⟩ := exists_max_image P card ⟨_,hp⟩
  obtain ⟨ha, hak, hc⟩ := show A ⊆ S ∧ A.card ≤ k ∧ (A.biUnion f).card ≤ A.card + 1 by
    simpa [P] using hA
  have hn : 0 < A.card := by simpa using hmax _ hp
  have eq := tree A ha (card_pos.mp hn) hak
  have hd : Disjoint (A.biUnion f) ((S \ A).biUnion f) := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨j,hj,hxj⟩ := mem_biUnion.mp hy
    obtain ⟨hjS,hjA⟩ := mem_sdiff.mp hj
    have hcard : (insert j A).card = A.card + 1 := card_insert_of_notMem hjA
    have hsub : insert j A ⊆ S := insert_subset hjS ha
    have hu : ((insert j A).biUnion f).card ≤ (insert j A).card + 1 := by
      rw [biUnion_insert]
      have hi' := card_pos.mpr (show (f j ∩ A.biUnion f).Nonempty from
        ⟨x,mem_inter.mpr ⟨hxj,hx⟩⟩)
      have := card_union_add_card_inter (f j) (A.biUnion f)
      have := small j hjS
      omega
    by_cases h : (insert j A).card ≤ k
    · have := hmax (insert j A) (mem_filter.mpr ⟨mem_powerset.mpr hsub,h,hu⟩)
      omega
    · have := exp _ hsub (by omega)
      omega
  have dec : (S \ A).card < S.card := by rw [card_sdiff_of_subset ha]; have := card_le_card ha; omega
  have ih := forest f k (S \ A) (fun i h => small i (mem_sdiff.mp h).1)
    (fun B h => exp B (h.trans sdiff_subset)) (fun B h => tree B (h.trans sdiff_subset))
  have split : (S.biUnion f).card = (A.biUnion f).card + ((S \ A).biUnion f).card := by
    rw [← card_union_of_disjoint hd, ← union_biUnion, union_sdiff_of_subset ha]
  have hs : S.card = A.card + (S \ A).card := by
    rw [card_sdiff_of_subset ha]; have := card_le_card ha; omega
  rw [split,hs,Nat.mul_add,Nat.mul_add]
  apply Nat.add_le_add _ ih
  rw [Nat.add_mul,one_mul]
  exact (Nat.add_le_add_left hak _).trans (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ eq)
termination_by S.card

/-- A smaller set with no surplus would leave an even stronger obstruction
on its complement. Only thresholds one through five are needed. -/
private lemma packing (f : Family n) (S : Finset (Fin n)) (k : ℕ)
    (hk : 1 ≤ k) (h4 : k ≤ 5) (hn : 2*k ≤ S.card)
    (small : ∀ i ∈ S, (f i).card ≤ 2) (exp : expands f S k)
    (hm : (S.biUnion f).card + k ≤ S.card + 5) : False := by
  have tree : ∀ A ⊆ S, A.Nonempty → A.card < k → A.card + 1 ≤ (A.biUnion f).card := by
    intro A ha hne hak
    by_contra! hc
    have hp := card_pos.mpr hne
    have sub := restrict_expansion exp ha (by omega) (by omega)
    have H := packing _ _ _ (by show 1 ≤ k - A.card; omega) (by omega)
      (by rw [card_sdiff_of_subset ha]; omega)
      (fun i h => (card_le_card sdiff_subset).trans (small i (mem_sdiff.mp h).1)) sub
    apply H
    have hsub : (S \ A).biUnion (fun i => f i \ A.biUnion f) ⊆ S.biUnion f \ A.biUnion f := by
      intro x hx
      obtain ⟨i, hi, hx⟩ := mem_biUnion.mp hx
      exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨i, (mem_sdiff.mp hi).1, (mem_sdiff.mp hx).1⟩,
        (mem_sdiff.mp hx).2⟩
    have hu : A.biUnion f ⊆ S.biUnion f := by
      intro x hx
      obtain ⟨i, hi, hx⟩ := mem_biUnion.mp hx
      exact mem_biUnion.mpr ⟨i, ha hi, hx⟩
    have bound := card_le_card hsub
    rw [card_sdiff_of_subset hu] at bound
    rw [card_sdiff_of_subset ha]
    omega
  cases k with
  | zero => omega
  | succ k =>
    have h := forest f k S small exp (fun A ha hne h => tree A ha hne (by omega))
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl <;> omega
termination_by k

/-- Project away a used column containing the singleton if present.
Even when the selected row is empty, at least one zero is saved. -/
private lemma peel (f : Family n) (S : Finset (Fin n)) (k : ℕ)
    (exp : expands f S (k+1)) (hn : k+1 ≤ S.card)
    (i : Fin n) (hi : i ∈ S) (hl : (f i).card ≤ 1) :
    ∃ g : Family n, expands g (S.erase i) k ∧
      ((S.erase i).biUnion g).card + 1 ≤ (S.biUnion f).card ∧
      (∑ j ∈ S.erase i, (g j).card) + 1 ≤ ∑ j ∈ S, (f j).card := by
  have hu : (S.biUnion f).Nonempty := by
    obtain ⟨A,ha,hc⟩ := exists_subset_card_eq hn
    obtain ⟨x,hx⟩ := card_pos.mp (lt_of_lt_of_le (by omega) (exp A ha hc))
    obtain ⟨j,hj,hx⟩ := mem_biUnion.mp hx
    exact ⟨x,mem_biUnion.mpr ⟨j,ha hj,hx⟩⟩
  obtain ⟨x,hx,hix⟩ : ∃ x ∈ S.biUnion f, f i ⊆ {x} := by
    by_cases he : f i = ∅
    · obtain ⟨x,hx⟩ := hu
      exact ⟨x,hx,by simp [he]⟩
    obtain ⟨x,h⟩ := card_eq_one.mp (show (f i).card = 1 by
      have := card_pos.mpr (nonempty_iff_ne_empty.mpr he); omega)
    exact ⟨x,mem_biUnion.mpr ⟨i,hi,by simp [h]⟩,h.le⟩
  let g : Family n := fun j => (f j).erase x
  have hg : ∀ j, g j ⊆ f j := fun _ => erase_subset _ _
  refine ⟨g, ?_, ?_, ?_⟩
  · intro A ha hc
    have hia : i ∉ A := fun h => (mem_erase.mp (ha h)).1 rfl
    have h := exp (insert i A) (insert_subset hi (ha.trans (erase_subset _ _)))
      (by rw [card_insert_of_notMem hia,hc])
    have sub : (insert i A).biUnion f ⊆ insert x (A.biUnion g) := by
      intro y hy
      obtain ⟨j,hj,hyj⟩ := mem_biUnion.mp hy
      rcases mem_insert.mp hj with rfl|hj
      · exact mem_insert.mpr (.inl (mem_singleton.mp (hix hyj)))
      by_cases hyx : y = x
      · exact mem_insert.mpr (.inl hyx)
      exact mem_insert.mpr (.inr (mem_biUnion.mpr ⟨j,hj,mem_erase.mpr ⟨hyx,hyj⟩⟩))
    have := (card_le_card sub).trans (card_insert_le _ _)
    omega
  · have sub : (S.erase i).biUnion g ⊆ (S.biUnion f).erase x := by
      intro y hy
      obtain ⟨j,hj,hy⟩ := mem_biUnion.mp hy
      exact mem_erase.mpr ⟨(mem_erase.mp hy).1,mem_biUnion.mpr ⟨j,(mem_erase.mp hj).2,hg j hy⟩⟩
    have := card_le_card sub
    rw [card_erase_of_mem hx] at this
    have := card_pos.mpr hu
    omega
  · obtain ⟨j,hj,hxj⟩ := mem_biUnion.mp hx
    have hlt : ∑ a ∈ S, (g a).card < ∑ a ∈ S, (f a).card :=
      sum_lt_sum (fun a _ => card_le_card (hg a)) ⟨j,hj,card_erase_lt_of_mem hxj⟩
    exact Nat.succ_le_of_lt (lt_of_le_of_lt
      (sum_le_sum_of_subset (erase_subset i S)) hlt)

private lemma obstruction (b k : ℕ) (hb : 5 ≤ b) (hk : k ≤ 5) (hp : 1 ≤ k)
    (f : Family n) (S : Finset (Fin n)) (hn : S.card = k+b)
    (hu : (S.biUnion f).card ≤ k+b) (exp : expands f S k)
    (cost : ∑ i ∈ S, (f i).card ≤ k+2*b+5) : False := by
  by_cases light : ∃ i ∈ S, (f i).card ≤ 1
  · obtain ⟨i, hi, hl⟩ := light
    cases k with
    | zero => omega
    | succ k =>
      have hk' : 1 ≤ k := by
        by_contra! h
        have := exp {i} (singleton_subset_iff.mpr hi) (by simp; omega)
        simp at this
        omega
      obtain ⟨g, hg, hm, hc⟩ := peel f S k exp (by omega) i hi hl
      exact obstruction b k hb (by omega) hk' g (S.erase i)
        (by rw [card_erase_of_mem hi]; omega) (by omega) hg (by omega)
  push Not at light
  let T := S.filter fun i => (f i).card ≤ 2
  have ht : T ⊆ S := filter_subset _ _
  have count : 3 * S.card ≤ (∑ i ∈ S, (f i).card) + T.card := by
    unfold T
    rw [card_filter, ← sum_add_distrib]
    calc
      _ = ∑ _i ∈ S, 3 := by simp [Nat.mul_comm]
      _ ≤ _ := sum_le_sum fun i hi => by have := light i hi; split <;> omega
  have hsub : T.biUnion f ⊆ S.biUnion f := by
    intro x hx
    obtain ⟨i,hi,hix⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨i,ht hi,hix⟩
  exact packing f T k hp hk (by omega) (fun _ h => (mem_filter.mp h).2)
    (fun A ha => exp A (ha.trans ht)) (by have := card_le_card hsub; omega)
termination_by k

private theorem odd_bound (n t u : ℕ) (hn : n = 2*t+1)
    (ht : 4 ≤ t) (ht' : t ≤ 5) (hsize : n*n ≤ u+1 + (t+2*(t+1)+5)) :
    UpperBound n t u := by
  intro M hM
  let f : Family n := fun i => univ.filter fun j => M i j = false
  have exp : expands f univ t := by
    intro A _ ha
    by_contra! h
    have hc : t ≤ (univ \ A.biUnion f).card := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
      omega
    obtain ⟨B,hb,hc'⟩ := exists_subset_card_eq hc
    apply hM
    refine ⟨A,B,ha,hc',fun i hi j hj => ?_⟩
    have hf := (mem_sdiff.mp (hb hj)).2
    cases he : M i j with
    | true => rfl
    | false => exact False.elim (hf (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,he⟩⟩))
  have total : (∑ i, (f i).card) + ones M = n*n := by
    simp only [f, ones, card_filter, Fintype.sum_prod_type]
    rw [← sum_add_distrib]
    calc
      _ = ∑ _i : Fin n, ∑ _j : Fin n, 1 := by
        refine sum_congr rfl fun i _ => ?_
        rw [← sum_add_distrib]
        exact sum_congr rfl fun j _ => by cases M i j <;> simp
      _ = n*n := by simp
  by_contra! h
  apply obstruction (t+1) t (by omega) (by omega) (by omega) f univ _ _ exp (by omega)
  · simp; omega
  · have := card_le_univ (univ.biUnion f)
    rw [Fintype.card_fin] at this
    omega

public theorem upper_9_4_61 : UpperBound 9 4 61 :=
  odd_bound 9 4 61 rfl (by decide) (by decide) (by decide)

public theorem upper_11_5_98 : UpperBound 11 5 98 :=
  odd_bound 11 5 98 rfl (by decide) (by decide) (by decide)

end LeapsInBounds.Proofs.ZarankiewiczOdd
