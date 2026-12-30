import Rect
import PackSound

/-!
Bridge between an arbitrary 18×18 K_{4,4}-free square matrix `M` of weight 197
and the bitmask packing checker `Pack.Admissible`, plus column lower bounds.
-/
namespace Z18Eq196.Bridge
open Z18 Z18Eq196 Z18Eq196.Rect

/-- Encode a single column `j` over 17 rows `r` plus anchor `a` at bit 17. -/
def colMask (M : Square) (r : List I) (a j : I) : Nat :=
  r.foldr (fun i acc => 2 * acc + (if M i j then 1 else 0)) (if M a j then 1 else 0)

theorem colMask_cons (M : Square) (i : I) (rs : List I) (a j : I) :
    colMask M (i :: rs) a j = 2 * colMask M rs a j + (if M i j then 1 else 0) := rfl

theorem colMask_lt (M : Square) (r : List I) (a j : I) :
    colMask M r a j < 2 ^ (r.length + 1) := by
  induction r with
  | nil =>
    simp only [colMask, List.foldr_nil, List.length_nil, Nat.zero_add, Nat.pow_one]
    split <;> omega
  | cons i rs ih =>
    rw [colMask_cons, List.length_cons, Nat.pow_succ]
    split <;> omega

theorem colMask_testBit_lt (M : Square) (r : List I) (a j : I) (t : Nat) (ht : t < r.length) :
    (colMask M r a j).testBit t = M (r[t]'ht) j := by
  induction r generalizing t with
  | nil => simp at ht
  | cons i rs ih =>
    cases t with
    | zero =>
      rw [colMask_cons, List.getElem_cons_zero, Nat.testBit_zero]
      cases M i j <;> simp
    | succ t =>
      rw [colMask_cons, List.getElem_cons_succ, Nat.testBit_succ]
      have hdiv : (2 * colMask M rs a j + if M i j then 1 else 0) / 2 = colMask M rs a j := by
        split <;> omega
      rw [hdiv]
      exact ih t (by simp at ht; omega)

theorem colMask_testBit_top (M : Square) (r : List I) (a j : I) :
    (colMask M r a j).testBit r.length = M a j := by
  induction r with
  | nil =>
    simp only [colMask, List.foldr_nil, List.length_nil, Nat.testBit_zero]
    cases M a j <;> simp
  | cons i rs ih =>
    rw [colMask_cons, List.length_cons, Nat.testBit_succ]
    have hdiv : (2 * colMask M rs a j + if M i j then 1 else 0) / 2 = colMask M rs a j := by
      split <;> omega
    rw [hdiv]
    exact ih

theorem packBits_eq_count (n x : Nat) :
    Pack.bits n x = ((List.range n).filter fun t => x.testBit t).length := by
  induction n generalizing x with
  | zero => simp [Pack.bits]
  | succ n ih =>
    simp only [Pack.bits, ih (x >>> 1)]
    rw [List.range_succ_eq_map, List.filter_cons, List.filter_map]
    simp only [Nat.testBit_zero, Function.comp_def]
    have hland : (x &&& 1) = x % 2 := Nat.and_one_is_mod x
    have hsh : x >>> 1 = x / 2 := Nat.shiftRight_eq_div_pow x 1
    have hfilt : ((List.range n).filter (fun t => (x >>> 1).testBit t)) =
        ((List.range n).filter (fun t => x.testBit (t + 1))) := by
      congr 1; funext t; rw [hsh, Nat.testBit_succ]
    rw [hland, hfilt]
    cases h : decide (x % 2 = 1) with
    | false =>
      have : x % 2 = 0 := by simp at h; omega
      simp [this]
    | true =>
      have : x % 2 = 1 := by simp at h; omega
      simp [this]; omega

theorem colMask_size (M : Square) (r : List I) (a j : I) (hr : r.length = 17)
    (hp : ids.Perm (a :: r)) :
    Pack.size (colMask M r a j) = deg (tr M) j := by
  unfold Pack.size
  rw [packBits_eq_count]
  have h18 : List.range 18 = List.range 17 ++ [17] := List.range_succ
  rw [h18, List.filter_append, List.length_append]
  have h17 : ((List.range 17).filter fun t => (colMask M r a j).testBit t).length =
      (r.filter fun i => M i j).length := by
    have aux : ∀ (l : List I),
        ((List.range l.length).filter fun t => (colMask M l a j).testBit t).length =
        (l.filter fun i => M i j).length := by
      intro l
      induction l with
      | nil => simp
      | cons i rs ih =>
        rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_map,
          List.filter_cons]
        have h0 : (colMask M (i :: rs) a j).testBit 0 = M i j :=
          colMask_testBit_lt M (i :: rs) a j 0 (by simp)
        have hstep : ∀ t, (colMask M (i :: rs) a j).testBit (t + 1) = (colMask M rs a j).testBit t := by
          intro t
          rw [colMask_cons, Nat.testBit_succ]
          have hdiv : (2 * colMask M rs a j + if M i j then 1 else 0) / 2 = colMask M rs a j := by
            split <;> omega
          rw [hdiv]
        have heq : (List.range rs.length).filter ((fun t => (colMask M (i :: rs) a j).testBit t) ∘ Nat.succ) =
            (List.range rs.length).filter (fun t => (colMask M rs a j).testBit t) := by
          congr 1; funext t; exact hstep t
        rw [h0]
        cases M i j <;> simp [heq, ih]
    rw [← hr]
    exact aux r
  rw [h17]
  have htop : ([17].filter fun t => (colMask M r a j).testBit t).length =
      if M a j then 1 else 0 := by
    have := colMask_testBit_top M r a j
    rw [hr] at this
    cases h : M a j <;> simp [this, h]
  rw [htop]
  unfold deg tr
  rw [(hp.filter fun i => M i j).length_eq, List.filter_cons]
  cases M a j <;> simp [Nat.add_comm]

theorem packColumn_eq_colMask (M : Square) (r c : List I) (a : I)
    (hit : ∀ j ∈ c, M a j = true) (idx : Nat) (hidx : idx < c.length) :
    Pack.column (encode M r c) idx = colMask M r a (c[idx]'hidx) := by
  have htop : (if M a (c[idx]'hidx) then 1 else 0) = 1 := by
    simp [hit (c[idx]'hidx) (List.getElem_mem hidx)]
  have hbit : ∀ (p : I → Bool) (cs : List I) (t : Nat) (ht : t < cs.length),
      ((mask p cs >>> t) &&& 1) = if p (cs[t]'ht) then 1 else 0 := by
    intro p cs
    induction cs with
    | nil => intro t ht; simp at ht
    | cons j js ih =>
      intro t ht
      cases t with
      | zero =>
        simp only [mask, Nat.shiftRight_zero, List.getElem_cons_zero, Nat.and_one_is_mod]
        split <;> omega
      | succ t =>
        have hsh : mask p (j :: js) >>> (t + 1) = (mask p (j :: js) / 2) >>> t := by
          rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.pow_succ', ← Nat.div_div_eq_div_mul]
        have hdiv : mask p (j :: js) / 2 = mask p js := by
          simp only [mask]; split <;> omega
        rw [hsh, hdiv]
        exact ih t (by simp at ht; omega)
  unfold Pack.column encode colMask
  rw [htop]
  induction r with
  | nil => rfl
  | cons i rs ih =>
    simp only [List.map_cons, List.foldr_cons, ih, hbit (M i) c idx hidx]

private theorem nodup_getElem_inj {α : Type} {l : List α} (h : l.Nodup)
    {i j : Nat} (hi : i < l.length) (hj : j < l.length) (heq : l[i]'hi = l[j]'hj) : i = j := by
  induction l generalizing i j with
  | nil => simp at hi
  | cons x xs ih =>
    have ⟨hx, hxs⟩ := List.nodup_cons.mp h
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact False.elim (hx (heq ▸ List.getElem_mem _))
    | succ i =>
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact False.elim (hx (heq.symm ▸ List.getElem_mem _))
      | succ j =>
        simp only [List.getElem_cons_succ] at heq
        exact congrArg Nat.succ (ih hxs _ _ heq)

private theorem nodup_map_on {α β : Type} {l : List α} {f : α → β}
    (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) (h : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have ⟨hx, hxs⟩ := List.nodup_cons.mp h
    apply List.nodup_cons.mpr
    refine ⟨?_, ih (fun a ha b hb => hinj a (by simp [ha]) b (by simp [hb])) hxs⟩
    intro hmem
    obtain ⟨y, hy, hfy⟩ := List.mem_map.mp hmem
    have := hinj y (by simp [hy]) x (by simp) hfy
    exact hx (this ▸ hy)

private theorem perm_of_nodup_iff {α : Type} {l₁ l₂ : List α}
    (h1 : l₁.Nodup) (h2 : l₂.Nodup) (hiff : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁.Perm l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => exact .refl _
    | cons y ys => exact False.elim ((hiff y).mpr (by simp) |> List.not_mem_nil)
  | cons x xs ih =>
    have ⟨hx, hxs⟩ := List.nodup_cons.mp h1
    have hxin : x ∈ l₂ := (hiff x).mp (by simp)
    obtain ⟨u, v, rfl⟩ := List.mem_iff_append.mp hxin
    have hp : (x :: (u ++ v)).Perm (u ++ x :: v) := List.perm_middle.symm
    have hndUV : (u ++ v).Nodup := (List.nodup_cons.mp (hp.nodup_iff.mpr h2)).2
    have hxNotUV : x ∉ u ++ v := (List.nodup_cons.mp (hp.nodup_iff.mpr h2)).1
    have hsub : xs.Perm (u ++ v) := ih hxs hndUV (fun y => by
      have hy := hiff y
      simp only [List.mem_cons, List.mem_append] at hy ⊢
      constructor
      · intro hyxs
        have hne : y ≠ x := fun e => hx (e ▸ hyxs)
        rcases hy.mp (Or.inr hyxs) with h | rfl | h
        · exact Or.inl h
        · exact False.elim (hne rfl)
        · exact Or.inr h
      · intro hyuv
        have hne : y ≠ x := fun e => hxNotUV (e ▸ (List.mem_append.mpr hyuv))
        have hmem : y ∈ u ++ x :: v := by
          rcases hyuv with h | h <;> simp [h]
        rcases hy.mpr (by simpa using hmem) with rfl | h
        · exact False.elim (hne rfl)
        · exact h)
    exact (hsub.cons x).trans hp

theorem colMask_inter_le3 (M : Square) (free : Free M) (r : List I) (a : I)
    (hr : r.length = 17) (hp : ids.Perm (a :: r))
    (j1 j2 j3 j4 : I) (hnd : [j1, j2, j3, j4].Nodup) :
    Pack.size (colMask M r a j1 &&& colMask M r a j2 &&& colMask M r a j3 &&& colMask M r a j4) ≤ 3 := by
  let x := colMask M r a j1 &&& colMask M r a j2 &&& colMask M r a j3 &&& colMask M r a j4
  unfold Pack.size
  rw [packBits_eq_count]
  let idxToI : Nat → I := fun t => if h : t < r.length then r[t]'h else a
  let rowsSel := ((List.range 18).filter fun t => x.testBit t).map idxToI
  have hlen : rowsSel.length = ((List.range 18).filter fun t => x.testBit t).length :=
    List.length_map _
  rw [← hlen]
  have hndAR : (a :: r).Nodup := hp.nodup distinct
  have hndRows : rowsSel.Nodup := by
    apply nodup_map_on
    · intro t1 ht1 t2 ht2 heq
      have h1 : t1 < 18 := List.mem_range.mp (List.mem_filter.mp ht1).1
      have h2 : t2 < 18 := List.mem_range.mp (List.mem_filter.mp ht2).1
      simp only [idxToI] at heq
      by_cases lt1 : t1 < r.length <;> by_cases lt2 : t2 < r.length
      · simp only [lt1, lt2, ↓reduceDIte] at heq
        exact nodup_getElem_inj (List.nodup_cons.mp hndAR).2 lt1 lt2 heq
      · simp only [lt1, lt2, ↓reduceDIte] at heq
        exact False.elim ((List.nodup_cons.mp hndAR).1 (heq ▸ List.getElem_mem lt1))
      · simp only [lt1, lt2, ↓reduceDIte] at heq
        exact False.elim ((List.nodup_cons.mp hndAR).1 (heq.symm ▸ List.getElem_mem lt2))
      · omega
    · exact List.nodup_range.filter _
  have hrect : ∀ i ∈ rowsSel, ∀ j ∈ [j1, j2, j3, j4], M i j = true := by
    intro i hi j hj
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hi
    have ⟨htRange, htBit⟩ := List.mem_filter.mp ht
    have ht18 : t < 18 := List.mem_range.mp htRange
    simp only [x, Nat.testBit_and, Bool.and_eq_true] at htBit
    have hM (k : I) (hb : (colMask M r a k).testBit t = true) : M (idxToI t) k = true := by
      simp only [idxToI]
      by_cases hlt : t < r.length
      · simp only [hlt, ↓reduceDIte]
        rwa [← colMask_testBit_lt M r a k t hlt]
      · simp only [hlt, ↓reduceDIte]
        have heq : t = r.length := by omega
        subst heq
        rwa [← colMask_testBit_top M r a k]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl
    · exact hM j htBit.1.1.1
    · exact hM j htBit.1.1.2
    · exact hM j htBit.1.2
    · exact hM j htBit.2
  exact flipFree free [j1, j2, j3, j4] rowsSel hnd hndRows (by simp) (fun j hj i hi => hrect i hi j hj)

private theorem mem_pairs (l : List Nat) (t : Nat) (ht : t ∈ Pack.pairs l) :
    ∃ (i j : Nat) (hi : i < l.length) (hj : j < l.length),
      i < j ∧ t = (l[i]'hi &&& l[j]'hj) := by
  induction l with
  | nil => simp [Pack.pairs] at ht
  | cons x xs ih =>
    simp only [Pack.pairs, List.mem_append, List.mem_map] at ht
    rcases ht with ⟨y, hy, rfl⟩ | ht
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
      exact ⟨0, j + 1, by simp, by simp; omega, by omega, rfl⟩
    · obtain ⟨i, j, hi, hj, hij, rfl⟩ := ih ht
      exact ⟨i + 1, j + 1, by simp; omega, by simp; omega, by omega, rfl⟩

private theorem mem_triples (l : List Nat) (t : Nat) (ht : t ∈ Pack.triples l) :
    ∃ (i j k : Nat) (hi : i < l.length) (hj : j < l.length) (hk : k < l.length),
      i < j ∧ j < k ∧ t = (l[i]'hi &&& (l[j]'hj &&& l[k]'hk)) := by
  induction l with
  | nil => simp [Pack.triples] at ht
  | cons x xs ih =>
    simp only [Pack.triples, List.mem_append, List.mem_map] at ht
    rcases ht with ⟨y, hy, rfl⟩ | ht
    · obtain ⟨j, k, hj, hk, hjk, rfl⟩ := mem_pairs xs y hy
      exact ⟨0, j + 1, k + 1, by simp, by simp; omega, by simp; omega, by omega, by omega, rfl⟩
    · obtain ⟨i, j, k, hi, hj, hk, hij, hjk, rfl⟩ := ih ht
      exact ⟨i + 1, j + 1, k + 1, by simp; omega, by simp; omega, by simp; omega,
        by omega, by omega, rfl⟩

/-- Column weight in the 17-row core `ms` (excluding the anchor). -/
def colWeight (ms : List Nat) (j : Nat) : Nat :=
  (ms.filter fun m => m.testBit j).length

/-- Main bridge theorem: for any K_{4,4}-free square `M`, anchor `a`,
and `k` selected neighbours `cs` (where every `(k-1)`-subset is capped by `capPrev`),
there is a canonical 17-row width-`k` core `ms` and `18 - k` admissible outside-column masks
whose sizes sum to `weight M - k - coreWeight`, with every core column weight `≥ coreWeight - capPrev`. -/
theorem coreAndOutside (M : Square) (free : Free M) (a : I) (cs : List I)
    (hc : cs.Nodup) (hit : ∀ j ∈ cs, M a j = true) (capPrev : Nat)
    (hprev : ∀ sub : List I, sub.Nodup → (∀ j ∈ sub, M a j = true) →
      sub.length + 1 = cs.length → (sub.map (deg (tr M))).sum ≤ capPrev + sub.length) :
    ∃ (ms outs : List Nat),
      (∃ r c, r.length = 17 ∧ c.length = cs.length ∧ (a :: r).Nodup ∧ c.Nodup ∧ (∀ j ∈ c, M a j = true) ∧ Canon M r c ∧ ms = encode M r c) ∧
      Form cs.length ms ∧
      ms.length = 17 ∧
      outs.length = 18 - cs.length ∧
      Pack.Admissible (Pack.rules ms cs.length) outs ∧
      (outs.map Pack.size).sum + (ms.map (Rect.bits cs.length)).sum + cs.length = weight M ∧
      (ms.map (Rect.bits cs.length)).sum + cs.length = (cs.map (deg (tr M))).sum ∧
      (∀ j < cs.length, (ms.map (Rect.bits cs.length)).sum ≤ capPrev + colWeight ms j) := by
  obtain ⟨u, v, e⟩ := List.mem_iff_append.mp (allIds a)
  have p : ids.Perm (a :: (u ++ v)) := e ▸ move u v a
  obtain ⟨r, c, pr, pc, can⟩ := canonical M (u ++ v) cs
  have q : ids.Perm (a :: r) := p.trans (pr.symm.cons a)
  have ndAR : (a :: r).Nodup := q.nodup distinct
  have ndC : c.Nodup := pc.symm.nodup hc
  have hrLen : r.length = 17 := by
    have := q.length_eq
    simp [ids] at this
    omega
  have hcLen : c.length = cs.length := pc.length_eq
  have hitC : ∀ j ∈ c, M a j = true := fun j hj => hit j (pc.subset hj)
  let ms := encode M r c
  let outCols := ids.filter fun j => !(j ∈ c)
  let outs := outCols.map fun j => colMask M r a j
  have hdisj : ∀ j ∈ outCols, j ∉ c := by
    intro j hj
    have := (List.mem_filter.mp hj).2
    simpa using this
  have hpermCols : ids.Perm (c ++ outCols) := by
    have hsplit : ids.Perm (ids.filter (fun j => decide (j ∈ c)) ++ outCols) := by
      have aux (l : List I) (f : I → Bool) :
          l.Perm (l.filter f ++ l.filter (fun x => !f x)) := by
        induction l with
        | nil => simp
        | cons x xs ih =>
          cases h : f x
          · simp only [List.filter_cons, h, Bool.not_false, ↓reduceIte, Bool.false_eq_true]
            exact (ih.cons x).trans List.perm_middle.symm
          · simp only [List.filter_cons, h, Bool.not_true, ↓reduceIte, Bool.false_eq_true]
            exact ih.cons x
      exact aux ids (fun j => decide (j ∈ c))
    have hcPerm : c.Perm (ids.filter fun j => decide (j ∈ c)) :=
      perm_of_nodup_iff ndC (distinct.filter _) (fun j => by simp [allIds j])
    exact hsplit.trans (hcPerm.symm.append_right outCols)
  have houtLen : outs.length = 18 - cs.length := by
    have h := hpermCols.length_eq
    simp only [ids, List.length_finRange, List.length_append, hcLen] at h
    simp only [outs, List.length_map]
    omega
  have hform : Form cs.length ms := by
    rw [← hcLen]
    refine ⟨?_, safeCore free ndAR ndC hitC, rowOrder can, colOrder can⟩
    intro m hm
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hm
    exact fits _ _
  have hmsLen : ms.length = 17 := by simp [ms, encode, hrLen]
  have hcolEq : (List.range cs.length).map (Pack.column ms) =
      c.map (fun j => colMask M r a j) := by
    apply List.ext_getElem
    · simp [hcLen]
    · intro idx h1 h2
      simp only [List.getElem_map, List.getElem_range]
      have hidx : idx < c.length := by simp at h2; exact h2
      exact packColumn_eq_colMask M r c a hitC idx hidx
  have hadm : Pack.Admissible (Pack.rules ms cs.length) outs := by
    constructor
    · intro m hm
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hm
      refine ⟨?_, ?_⟩
      · have := colMask_lt M r a j
        rw [hrLen] at this
        exact this
      · intro t ht
        unfold Pack.rules at ht
        simp only at ht
        rw [hcolEq] at ht
        obtain ⟨i1, i2, i3, h1, h2, h3, h12, h23, rfl⟩ := mem_triples _ t ht
        simp only [List.length_map] at h1 h2 h3
        simp only [List.getElem_map]
        have hjNot : j ∉ c := hdisj j hj
        have hnd4 : [j, c[i1]'h1, c[i2]'h2, c[i3]'h3].Nodup := by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            List.nodup_nil, not_false_eq_true, and_true]
          refine ⟨⟨fun e => hjNot (e ▸ List.getElem_mem h1),
                   fun e => hjNot (e ▸ List.getElem_mem h2),
                   fun e => hjNot (e ▸ List.getElem_mem h3)⟩,
                  ⟨fun e => by have := nodup_getElem_inj ndC h1 h2 e; omega,
                   fun e => by have := nodup_getElem_inj ndC h1 h3 e; omega⟩,
                  fun e => by have := nodup_getElem_inj ndC h2 h3 e; omega⟩
        have hle := colMask_inter_le3 M free r a hrLen q j (c[i1]'h1) (c[i2]'h2) (c[i3]'h3) hnd4
        have hassoc : (colMask M r a j &&& (colMask M r a (c[i1]'h1) &&&
            (colMask M r a (c[i2]'h2) &&& colMask M r a (c[i3]'h3)))) =
            (colMask M r a j &&& colMask M r a (c[i1]'h1) &&&
            colMask M r a (c[i2]'h2) &&& colMask M r a (c[i3]'h3)) := by
          simp [Nat.and_assoc]
        rwa [hassoc]
    · have hndOut : outCols.Nodup := distinct.filter _
      apply List.pairwise_map.mpr
      have aux : ∀ (l : List I), l.Nodup → (∀ j ∈ l, j ∉ c) →
          l.Pairwise (fun j1 j2 => ∀ t ∈ (Pack.rules ms cs.length).two,
            Pack.size (colMask M r a j1 &&& colMask M r a j2 &&& t) ≤ 3) := by
        intro l hndl hnotc
        induction l with
        | nil => simp
        | cons j1 js ih =>
          have ⟨h1not, hjsnd⟩ := List.nodup_cons.mp hndl
          apply List.pairwise_cons.mpr
          refine ⟨?_, ih hjsnd (fun x hx => hnotc x (by simp [hx]))⟩
          intro j2 hj2 t ht
          unfold Pack.rules at ht
          simp only at ht
          rw [hcolEq] at ht
          obtain ⟨i1, i2, h1, h2, h12, rfl⟩ := mem_pairs _ t ht
          simp only [List.length_map] at h1 h2
          simp only [List.getElem_map]
          have h12ne : j1 ≠ j2 := fun e => h1not (e ▸ hj2)
          have h1notC : j1 ∉ c := hnotc j1 (by simp)
          have h2notC : j2 ∉ c := hnotc j2 (by simp [hj2])
          have hnd4 : [j1, j2, c[i1]'h1, c[i2]'h2].Nodup := by
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
              List.nodup_nil, not_false_eq_true, and_true]
            refine ⟨⟨h12ne, fun e => h1notC (e ▸ List.getElem_mem h1),
                     fun e => h1notC (e ▸ List.getElem_mem h2)⟩,
                    ⟨fun e => h2notC (e ▸ List.getElem_mem h1),
                     fun e => h2notC (e ▸ List.getElem_mem h2)⟩,
                    fun e => by have := nodup_getElem_inj ndC h1 h2 e; omega⟩
          have hle := colMask_inter_le3 M free r a hrLen q j1 j2 (c[i1]'h1) (c[i2]'h2) hnd4
          have hassoc : (colMask M r a j1 &&& colMask M r a j2 &&&
              (colMask M r a (c[i1]'h1) &&& colMask M r a (c[i2]'h2))) =
              (colMask M r a j1 &&& colMask M r a j2 &&&
              colMask M r a (c[i1]'h1) &&& colMask M r a (c[i2]'h2)) := by
            simp [Nat.and_assoc]
          rwa [hassoc]
      exact aux outCols hndOut hdisj
  have hcoreSumC : (ms.map (Rect.bits cs.length)).sum + cs.length = (c.map (deg (tr M))).sum := by
    rw [← hcLen]
    have t1 : (c.map (deg (tr M))).sum = tot ids (fun i => (c.filter (M i)).length) :=
      swapCount c ids (tr M)
    have s := permSum (q.map (fun i => (c.filter (M i)).length))
    rw [t1, encodeTotal]
    simp only [tot, List.map_cons, List.sum_cons, List.filter_eq_self.mpr hitC] at s ⊢
    exact (Nat.add_comm _ _).trans s.symm
  have hcoreSumCS : (ms.map (Rect.bits cs.length)).sum + cs.length = (cs.map (deg (tr M))).sum := by
    rw [hcoreSumC]
    exact permSum (pc.map (deg (tr M)))
  have hsum : (outs.map Pack.size).sum + (ms.map (Rect.bits cs.length)).sum + cs.length = weight M := by
    have houtMap : outs.map Pack.size = outCols.map (deg (tr M)) := by
      unfold outs
      rw [List.map_map]
      apply List.map_congr_left
      intro j _
      exact colMask_size M r a j hrLen q
    have houtSum : (outs.map Pack.size).sum = (outCols.map (deg (tr M))).sum :=
      congrArg List.sum houtMap
    have hsumApp (x y : List Nat) : (x ++ y).sum = x.sum + y.sum := by
      induction x with
      | nil => simp
      | cons a as ih => simp [ih, Nat.add_assoc]
    have htot : (c.map (deg (tr M))).sum + (outCols.map (deg (tr M))).sum = weight M := by
      have h1 := permSum (hpermCols.map (deg (tr M)))
      rw [List.map_append, hsumApp] at h1
      have htr : (ids.map (deg (tr M))).sum = weight (tr M) := rfl
      rw [htr, transposeWeight] at h1
      exact h1.symm
    omega
  have hminCol : ∀ j < cs.length, (ms.map (Rect.bits cs.length)).sum ≤ capPrev + colWeight ms j := by
    intro j hj
    have hjc : j < c.length := hcLen ▸ hj
    let cj := c[j]'hjc
    have hcjMem : cj ∈ c := List.getElem_mem hjc
    obtain ⟨u1, v1, heqC⟩ := List.mem_iff_append.mp hcjMem
    have hpC : c.Perm (cj :: (u1 ++ v1)) := heqC ▸ move u1 v1 cj
    have hndSub : (u1 ++ v1).Nodup := (List.nodup_cons.mp (hpC.nodup_iff.mp ndC)).2
    have hhitSub : ∀ x ∈ u1 ++ v1, M a x = true := fun x hx =>
      hitC x (hpC.symm.subset (by simp [hx]))
    have hlenSub : (u1 ++ v1).length + 1 = cs.length := by
      have := hpC.length_eq
      simp only [List.length_cons, hcLen] at this
      omega
    have hcapSub := hprev (u1 ++ v1) hndSub hhitSub hlenSub
    have hsumSplit := permSum (hpC.map (deg (tr M)))
    simp only [List.map_cons, List.sum_cons] at hsumSplit
    have hcolDeg : colWeight ms j + 1 = deg (tr M) cj := by
      have hcw : colWeight ms j = (r.filter fun i => M i cj).length := by
        unfold colWeight ms encode
        rw [List.filter_map, List.length_map]
        have hbitTest : ∀ (p : I → Bool) (l : List I) (t : Nat) (ht : t < l.length),
            (mask p l).testBit t = p (l[t]'ht) := by
          intro p l
          induction l with
          | nil => intro t ht; simp at ht
          | cons x xs ih =>
            intro t ht
            cases t with
            | zero =>
              simp only [mask, Nat.testBit_zero, List.getElem_cons_zero]
              cases p x <;> simp
            | succ t =>
              simp only [Nat.testBit_succ, List.getElem_cons_succ]
              have hdiv : mask p (x :: xs) / 2 = mask p xs := by
                simp only [mask]; split <;> omega
              rw [hdiv]
              exact ih t (by simp at ht; omega)
        congr 1
        apply List.filter_congr
        intro i _
        exact hbitTest (M i) c j hjc
      rw [hcw]
      unfold deg tr
      rw [(q.filter fun i => M i cj).length_eq, List.filter_cons, hitC cj hcjMem]
      simp
    omega
  exact ⟨ms, outs, ⟨r, c, hrLen, hcLen, ndAR, ndC, hitC, can, rfl⟩, hform, hmsLen, houtLen, hadm, hsum, hcoreSumCS, hminCol⟩

end Z18Eq196.Bridge
