import Z18Eq196
namespace Z18Eq196
open Z18

def Free (M : Square) : Prop :=
  ∀ r c : List I, r.Nodup → c.Nodup → 4 ≤ r.length →
    (∀ i ∈ r, ∀ j ∈ c, M i j = true) → c.length ≤ 3

theorem flipFree {M : Square} (h : Free M) : Free (tr M) := by
  intro r c hr hc n full
  by_cases t : 4 ≤ c.length
  · have := h c r hc hr t (fun j hj i hi => full i hi j hj)
    omega
  omega

theorem move (a b : List I) (x : I) : (a ++ x :: b).Perm (x :: (a ++ b)) := by
  induction a with
  | nil => simp
  | cons y ys ih =>
    exact (ih.cons y).trans (.swap x y _)

private theorem countLe {a b : List I} (ha : a.Nodup) (sub : a ⊆ b) :
    a.length ≤ b.length := by
  induction a generalizing b with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨l,r,e⟩ := List.mem_iff_append.mp (sub (by simp : x ∈ x::xs))
    subst b
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp ha
    have t := ih (b := l ++ r) nd (by
      intro y hy
      have t := sub (List.mem_cons_of_mem _ hy)
      have yn : y ≠ x := by intro eq; subst y; contradiction
      simpa [yn] using t)
    simp only [List.length_append, List.length_cons] at *
    omega

theorem allIds : ∀ i : I, i ∈ ids := by decide
theorem distinct : ids.Nodup := by decide

theorem fromSquare {M : Square} (h : RectangleFree M) : Free M := by
  intro r c hr hc n full
  let rs := ids.filter (fun i => decide (i ∈ r))
  have k := countLe (b := rs) hr (by
    intro i hi; exact List.mem_filter.mpr ⟨allIds i, decide_eq_true hi⟩)
  have ordered : rs.Pairwise (· < ·) :=
    List.Pairwise.filter _ (show ids.Pairwise (· < ·) by decide)
  have sub : ∀ i ∈ rs, i ∈ r := fun i hi =>
    of_decide_eq_true (List.mem_filter.mp hi).2
  revert k ordered sub
  generalize rs = z
  intro k ordered sub
  match z with
  | a::b::d::e::rest =>
    simp only [List.pairwise_cons, List.forall_mem_cons] at ordered sub
    have bound := h a b d e ordered.1.1 ordered.2.1.1 ordered.2.2.1.1
    refine Nat.le_trans (countLe hc ?_) bound
    intro j hj
    exact List.mem_filter.mpr ⟨allIds j, by
      simp [full a sub.1 j hj, full b sub.2.1 j hj, full d sub.2.2.1 j hj,
            full e sub.2.2.2.1 j hj]⟩
  | [] | [_] | [_,_] | [_,_,_] => simp only [List.length_cons, List.length_nil] at k; omega

theorem select (f : I → Nat) (a b : List Nat) (l : List I)
    (h : (a ++ b).Perm (l.map f)) :
    ∃ s t : List I, (s ++ t).Perm l ∧ s.map f = a := by
  induction a generalizing l with
  | nil => exact ⟨[],l,.refl _,rfl⟩
  | cons x xs ih =>
    obtain ⟨y,hy,eq⟩ := List.mem_map.mp (h.mem_iff.mp (by simp : x ∈ (x::xs) ++ b))
    obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp hy
    subst x
    have p := move u v y
    obtain ⟨s,t,st,rfl⟩ := ih (u++v) ((h.trans (p.map f)).cons_inv)
    exact ⟨y::s,t,(st.cons y).trans p.symm,rfl⟩

def bin : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1,k+1 => bin n k + bin n (k+1)

def subsets : List I → Nat → List (List I)
  | _, 0 => [[]]
  | [], _+1 => []
  | x::xs,k+1 => (subsets xs k).map (x :: ·) ++ subsets xs (k+1)

theorem howMany (l : List I) (k : Nat) : (subsets l k).length = bin l.length k := by
  induction l generalizing k with
  | nil => cases k <;> rfl
  | cons x xs ih => cases k <;> simp [subsets, bin, ih]

theorem properties {l s : List I} {k : Nat} (h : s ∈ subsets l k) :
    s.Sublist l ∧ s.length = k := by
  induction l generalizing s k with
  | nil => cases k <;> simp [subsets] at h <;> subst s <;> simp
  | cons x xs ih =>
    cases k with
    | zero => simp [subsets] at h; subst s; simp
    | succ k =>
      simp only [subsets, List.mem_append, List.mem_map] at h
      rcases h with ⟨t,ht,rfl⟩ | h
      · obtain ⟨st,le⟩ := ih ht
        exact ⟨st.cons₂ _, by simp [le]⟩
      · obtain ⟨st,le⟩ := ih h
        exact ⟨st.cons _, le⟩

theorem countCovered (l : List I) (p : I → Bool) (k : Nat) :
    ((subsets l k).filter (fun s => s.all p)).length =
    bin (l.filter p).length k := by
  induction l generalizing k with
  | nil => cases k <;> rfl
  | cons x xs ih =>
    cases k with
    | zero => simp [subsets, bin]
    | succ k =>
      cases e : p x <;>
        simp [subsets, List.filter_map, Function.comp_def, e, ih, bin]

def tot {α : Type} (l : List α) (f : α → Nat) := (l.map f).sum

theorem splitTotal {α : Type} (l : List α) (f g : α → Nat) :
    tot l (fun i => f i + g i) = tot l f + tot l g := by
  induction l with
  | nil => simp [tot]
  | cons _ _ ih => simp only [tot, List.map_cons, List.sum_cons] at *; omega

theorem swapCount {α β : Type} (l : List α) (r : List β) (p : α → β → Bool) :
    tot l (fun x => (r.filter (p x)).length) =
    tot r (fun y => (l.filter (fun x => p x y)).length) := by
  induction l with
  | nil =>
    induction r with
    | nil => rfl
    | cons _ _ ih => simp only [tot, List.map_nil, List.sum_nil, List.filter_nil,
        List.length_nil, List.map_cons, List.sum_cons, Nat.zero_add] at *; exact ih
  | cons x xs ih =>
    have add (y : β) : ((x::xs).filter (fun i => p i y)).length =
        (if p x y then 1 else 0) + (xs.filter (fun i => p i y)).length := by
      cases e : p x y <;> simp [e, Nat.add_comm]
    have cnt : tot r (fun y => if p x y then 1 else 0) = (r.filter (p x)).length := by
      clear ih
      induction r with
      | nil => rfl
      | cons y ys t => cases e : p x y <;> simp [tot, e] at * <;> omega
    change (r.filter (p x)).length + tot xs _ = _
    simp only [add, splitTotal, cnt, ih]

private theorem totLe {α : Type} (l : List α) (f : α → Nat) (m : Nat)
    (h : ∀ i ∈ l, f i ≤ m) : tot l f ≤ m * l.length := by
  induction l with
  | nil => simp [tot]
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at h
    have := ih h.2
    simp only [tot, List.map_cons, List.sum_cons, List.length_cons,
      Nat.mul_add, Nat.mul_one] at *
    omega

def slope (k : Nat) := if k < 6 then 1 else if k < 8 then 4 else 10
def intercept (k : Nat) := if k < 6 then min k 3 else if k < 8 then 15 else 45

private theorem linear : ∀ k r : Fin 9, r.val ≤ k.val →
    slope k * r.val ≤ bin r 4 + intercept k := by decide

private theorem limits : ∀ k : Fin 9,
    2 * bin k 4 + 17 * intercept k < slope k * (cap k + 1) := by decide

private theorem balance (l : List I) (f : I → Nat) (k : Nat) (hk : k ≤ 8)
    (h : ∀ i, f i ≤ k) :
    slope k * tot l f ≤ tot l (fun i => bin (f i) 4) + l.length * intercept k := by
  induction l with
  | nil => simp [tot]
  | cons x xs ih =>
    have v := linear ⟨k,by omega⟩ ⟨f x,by have := h x; omega⟩ (h x)
    simp only [tot, List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add,
      Nat.add_mul, Nat.one_mul] at *
    omega

theorem smallBound (M : Square) (free : Free M) (i : I) (c : List I) (nd : c.Nodup)
    (hit : ∀ j ∈ c, M i j = true) (hk : c.length ≤ 8) :
    (c.map (deg (tr M))).sum ≤ cap c.length + c.length := by
  let f := fun a => (c.filter (M a)).length
  have col : (c.map (deg (tr M))).sum = tot ids f := swapCount c ids (tr M)
  have bound : tot ids (fun a => bin (f a) 4) ≤ 3 * bin c.length 4 := by
    have t := swapCount ids (subsets c 4) (fun a s => s.all (M a))
    simp only [countCovered] at t
    rw [show tot ids (fun a => bin (f a) 4) = _ from t, ← howMany]
    apply totLe
    intro s hs
    obtain ⟨sub,len⟩ := properties hs
    have hf := flipFree free
    apply hf s _ (nd.sublist sub) (distinct.sublist List.filter_sublist) (by omega)
    intro j hj a ha
    exact List.all_eq_true.mp (List.mem_filter.mp ha).2 j hj
  obtain ⟨u,v,eq⟩ := List.mem_iff_append.mp (allIds i)
  have p : ids.Perm (i::(u++v)) := eq ▸ move u v i
  have len := p.length_eq
  simp only [ids, List.length_finRange, List.length_cons] at len
  have fi : f i = c.length := by unfold f; rw [List.filter_eq_self.mpr hit]
  have split (g : I → Nat) : tot ids g = g i + tot (u++v) g := by
    exact permSum (p.map g)
  rw [split, fi] at bound
  rw [col,split,fi]
  have t := balance (u++v) f c.length hk (fun a => List.length_filter_le _ _)
  rw [show (u++v).length = 17 by omega] at t
  have lim := limits ⟨c.length,by omega⟩
  change 2 * bin c.length 4 + 17 * intercept c.length < slope c.length * (cap c.length + 1) at lim
  by_cases e : tot (u++v) f ≤ cap c.length
  · omega
  have := Nat.mul_le_mul_left (slope c.length) (show cap c.length + 1 ≤ tot (u++v) f by omega)
  have ub : tot (u++v) (fun i => bin (f i) 4) ≤ 2 * bin c.length 4 := by
    apply Nat.le_of_add_le_add_left (a := bin c.length 4)
    exact Nat.le_trans bound (by omega)
  exact False.elim ((Nat.not_le_of_gt lim) (Nat.le_trans this (Nat.le_trans t (Nat.add_le_add_right ub _))))

/-- Only widths 9, 10 and 11 remain. This hypothesis concerns a single
orientation. The transpose follows by rectangle symmetry. -/
def Large := ∀ M : Square, Free M → weight M = 197 →
  ∀ (i : I) (c : List I), c.Nodup → (∀ j ∈ c, M i j = true) →
    9 ≤ c.length → c.length ≤ 11 →
    (c.map (deg (tr M))).sum ≤ cap c.length + c.length

theorem capsFromLarge (large : Large) (M : Square) (free : Free M)
    (w : weight M = 197) : SelectedCaps M := by
  intro i a b p n
  obtain ⟨c,t,perm,rfl⟩ := select (deg (tr M)) a b (ids.filter (M i)) p
  have nd := (List.nodup_append.mp
    (perm.symm.nodup (distinct.sublist List.filter_sublist))).1
  have hit : ∀ j ∈ c, M i j = true := by
    intro j hj
    exact (List.mem_filter.mp (perm.mem_iff.mp (List.mem_append.mpr (.inl hj)))).2
  simp only [List.length_map] at n ⊢
  by_cases sm : c.length ≤ 8
  · exact smallBound M free i c nd hit sm
  exact large M free w i c nd hit (by omega) n

theorem finiteFromLarge (large : Large) : FiniteChecks := by
  intro M h w
  have free := fromSquare h
  exact ⟨capsFromLarge large M free w,
    capsFromLarge large (tr M) (flipFree free) ((transposeWeight M).trans w)⟩

theorem exactFromLarge (large : Large) :
    (∃ M : Square, RectangleFree M ∧ weight M = 196) ∧
    (∀ M : Square, RectangleFree M → weight M ≤ 196) :=
  exact_value_196 (finiteFromLarge large)
end Z18Eq196
