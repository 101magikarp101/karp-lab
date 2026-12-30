import Canon

namespace Z18Eq196.Rect
open Z18

theorem pickPerm {α : Type} (l : List α) (x : α) (xs : List α)
    (h : (x,xs) ∈ choices l) : (x::xs).Perm l := by
  induction l generalizing xs with
  | nil => simp [choices] at h
  | cons a l ih =>
    simp only [choices,List.mem_cons,List.mem_map,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩|⟨⟨m,r⟩,hm,rfl,rfl⟩
    · exact .refl _
    · exact (List.Perm.swap _ _ _).trans ((ih _ hm).cons a)

theorem lexPrefix (a b : List Nat) (u v : List Nat)
    (h : a.lex (b.take a.length) = true) : Less (a ++ u) (b ++ v) := by
  induction a generalizing b with
  | nil => simp [List.lex] at h
  | cons x xs ih =>
    cases b with
    | nil => simp [List.lex] at h
    | cons y ys =>
      simp only [List.length_cons,List.take_succ_cons,List.lex_cons_cons,
        Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
      rcases h with lt|⟨rfl,he⟩
      · exact .rel lt
      · exact .cons (ih ys he)

theorem improvePerm (k : Nat) (target src todo rev groups : List Nat)
    (h : stepBetter k (target.map (key k)) src todo rev groups = true) :
    ∃ a b js : List Nat, (a ++ b).Perm (rev.reverse ++ src) ∧
      js.Perm (List.range k) ∧
      (a.map (fun t => key k (shuffleMask js t))).lex
        ((target.map (key k)).take a.length) = true := by
  induction todo generalizing src rev groups with
  | nil => simp [stepBetter] at h
  | cons x xs ih =>
    rw [stepBetter] at h
    obtain ⟨⟨m,rest⟩,pick,better⟩ := List.any_eq_true.mp h
    have p := (pickPerm src m rest pick).append_left rev.reverse
    dsimp only at better
    split at better
    · contradiction
    split at better
    · contradiction
    split at better
    · obtain ⟨a,b,js,q,z,v⟩ := ih rest (m::rev) _ better
      exact ⟨a,b,js,q.trans (by simpa using p),z,v⟩
    · refine ⟨(m::rev).reverse, rest, _, ?_, List.mergeSort_perm _ (fun i j => hist (m::rev) i ≥ hist (m::rev) j), ?_⟩
      · simpa using p
      · simpa only [List.length_map] using better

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

def atCol (c : List I) (j : Nat) := c.getD j 0

theorem atCol_eq (c : List I) (j : Nat) (h : j < c.length) :
    atCol c j = c[j] := by simp [atCol, List.getD_eq_getElem?_getD, h]

theorem shuffle_eq (p : I → Bool) (c : List I) (js : List Nat)
    (h : ∀ j ∈ js, j < c.length) :
    shuffleMask js (mask p c) = mask p (js.map (atCol c)) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    simp only [List.forall_mem_cons] at h
    simp only [shuffleMask,List.foldr_cons,List.map_cons,mask,atCol_eq c j h.1,
      mask_testBit_eq p c j h.1]
    rw [← ih h.2]; rfl

theorem canonicalPrefix (M : Square) (a b c : List I) (can : Canon M (a++b) c) :
    improves c.length (encode M a c) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨r,s,js,p,q,lt⟩ := improvePerm c.length (encode M a c) (encode M a c)
    (encode M a c) [] _ h
  obtain ⟨u,v,hp,hu⟩ := select (fun i => mask (M i) c) r s a p
  have idc : (List.range c.length).map (atCol c) = c := by
    apply List.ext_getElem (by simp)
    intro i hi hc
    simp [atCol_eq c i hc]
  let d := js.map (atCol c)
  have hd : d.Perm c := by simpa only [idc] using q.map (atCol c)
  have t : (r.map (fun m => key c.length (shuffleMask js m))) = keys M u d := by
    rw [← hu,List.map_map]
    unfold keys
    rw [hd.length_eq]
    exact List.map_congr_left fun i _ => congrArg _ (shuffle_eq (M i) c js
      (fun j hj => List.mem_range.mp (q.subset hj)))
  apply can ((u++v)++b) d (hp.append_right _) hd
  rw [List.append_assoc]
  have e : keys M a c = (encode M a c).map (key c.length) := by
    simp [keys,encode,Function.comp_def]
  have z := lexPrefix (keys M u d) (keys M a c) (keys M (v++b) d) (keys M b c)
  simp only [keys,List.map_append] at *
  apply z
  rw [e,← t,List.length_map]
  exact lt

end Z18Eq196.Rect
