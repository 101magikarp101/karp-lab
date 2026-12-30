import Small

/-! Canonical ordering for rectangular core searches. -/
namespace Z18Eq196.Rect
open Z18

def mask (p : I → Bool) : List I → Nat
  | [] => 0
  | x::xs => (if p x then 1 else 0) + 2 * mask p xs

theorem fits (p : I → Bool) (cs : List I) : mask p cs < 2^cs.length := by
  induction cs with
  | nil => simp [mask]
  | cons j cs ih =>
    simp only [mask, List.length_cons, Nat.pow_succ]
    split <;> omega

def bits : Nat → Nat → Nat
  | 0, _ => 0
  | k+1,m => m%2 + bits k (m/2)

theorem count (p : I → Bool) (cs : List I) :
    bits cs.length (mask p cs) = (cs.filter p).length := by
  induction cs with
  | nil => rfl
  | cons j cs ih =>
    simp only [mask, List.length_cons, bits]
    cases e : p j <;> simp [e, ih] <;>
      rw [show (1+2*mask p cs)/2 = mask p cs by omega] <;> omega

private theorem leastNat (P : Nat → Prop) (x : Nat) (h : P x) :
    ∃ y, P y ∧ ∀ z, P z → ¬z < y := by
  classical
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases e : ∃ z, P z ∧ z < x
    · obtain ⟨z,hz,l⟩ := e; exact ih z l hz
    exact ⟨x,h,fun z hz l => e ⟨z,hz,l⟩⟩

abbrev Less := List.Lex (fun a b : Nat => a < b)

theorem least (n : Nat) (P : List Nat → Prop)
    (len : ∀ l, P l → l.length = n) (h : ∃ l, P l) :
    ∃ y, P y ∧ ∀ z, P z → ¬Less z y := by
  induction n generalizing P with
  | zero =>
    obtain ⟨l,hl⟩ := h
    have e := List.eq_nil_of_length_eq_zero (len l hl)
    subst l
    exact ⟨[],hl,fun z _ t => by cases t⟩
  | succ n ih =>
    obtain ⟨l,hl⟩ := h
    cases l with
    | nil => have := len [] hl; simp at this
    | cons a l =>
      obtain ⟨b,hb,min⟩ := leastNat (fun x => ∃ t, P (x::t)) a ⟨l,hl⟩
      obtain ⟨t,ht,mt⟩ := ih (fun t => P (b::t)) (fun t h =>
        Nat.succ.inj (len (b::t) h)) hb
      refine ⟨b::t,ht,?_⟩
      intro z hz lt
      cases lt with
      | nil => have := len [] hz; simp at this
      | rel h => exact min _ ⟨_,hz⟩ h
      | cons h => exact mt _ hz h

def key (k m : Nat) := (k - bits k m) * 2^k + m
def keys (M : Square) (rs cs : List I) :=
  rs.map (fun i => key cs.length (mask (M i) cs))

def Canon (M : Square) (rs cs : List I) :=
  ∀ r c, r.Perm rs → c.Perm cs → ¬Less (keys M r c) (keys M rs cs)

theorem canonical (M : Square) (rs cs : List I) :
    ∃ r c, r.Perm rs ∧ c.Perm cs ∧ Canon M r c := by
  let P := fun l => ∃ r c : List I, r.Perm rs ∧ c.Perm cs ∧ l = keys M r c
  have len : ∀ l, P l → l.length = rs.length := by
    rintro l ⟨r,c,pr,_,rfl⟩
    simpa [keys] using pr.length_eq
  obtain ⟨l,⟨r,c,pr,pc,rfl⟩,min⟩ :=
    least rs.length P len ⟨_,rs,cs,.refl _,.refl _,rfl⟩
  exact ⟨r,c,pr,pc,fun u v hu hv => min _ ⟨u,v,hu.trans pr,hv.trans pc,rfl⟩⟩

def cols (j : Nat) : List Nat → Bool
  | [] => true
  | m::ms =>
    if m.testBit j == m.testBit (j+1) then cols j ms else m.testBit j

def swapAt : Nat → List I → List I
  | 0, x::y::zs => y::x::zs
  | n+1, x::xs => x::swapAt n xs
  | _, l => l

theorem swapped (j : Nat) (cs : List I) : (swapAt j cs).Perm cs := by
  induction j generalizing cs with
  | zero => match cs with
    | [] | [_] => exact .refl _
    | x::y::zs => exact .swap _ _ _
  | succ j ih => cases cs with
    | nil => exact .refl _
    | cons x xs => exact (ih xs).cons x

theorem swapMask (j : Nat) (cs : List I) (p : I → Bool) (h : j+1 < cs.length) :
    let m := mask p cs
    (m.testBit j = m.testBit (j+1) → mask p (swapAt j cs) = m) ∧
    (m.testBit j = false → m.testBit (j+1) = true → mask p (swapAt j cs) < m) := by
  induction j generalizing cs with
  | zero =>
    match cs with
    | [] | [_] => simp at h
    | x::y::zs =>
      cases e : p x <;> cases f : p y <;>
        simp [swapAt, mask, Nat.testBit_succ, Nat.testBit_zero, e, f] <;> omega
  | succ j ih =>
    cases cs with
    | nil => simp at h
    | cons x xs =>
      have a := ih xs (by simp at h; omega)
      have d : mask p (x::xs) / 2 = mask p xs := by
        simp only [mask]; split <;> omega
      simp only [Nat.testBit_succ _ (j+1), Nat.testBit_succ _ j,d]
      simp only [swapAt,mask]
      simp only [Nat.testBit_succ _ j] at a
      constructor
      · intro e; rw [a.1 e]
      · intro e f; have := a.2 e f; omega

def encode (M : Square) (rs cs : List I) := rs.map fun i => mask (M i) cs

theorem colOrder {M : Square} {rs cs : List I} (can : Canon M rs cs)
    (j : Nat) (h : j + 1 < cs.length) : cols j (encode M rs cs) = true := by
  have p := swapped j cs
  have t (rs : List I) (e : cols j (encode M rs cs) ≠ true) :
      Less (keys M rs (swapAt j cs)) (keys M rs cs) := by
    induction rs with
    | nil => exact False.elim (e rfl)
    | cons x xs ih =>
      have a := swapMask j cs (M x) h
      have eq := (p.filter (M x)).length_eq
      simp only [encode,List.map_cons,cols] at e
      change Less (key (swapAt j cs).length (mask (M x) (swapAt j cs)) :: keys M xs (swapAt j cs)) (key cs.length (mask (M x) cs) :: keys M xs cs)
      unfold key
      rw [count,count,eq,p.length_eq]
      split at e
      · rename_i same
        rw [a.1 (eq_of_beq same)]
        exact .cons (ih e)
      · rename_i diff
        have z : (mask (M x) cs).testBit j = false := by simpa using e
        have o : (mask (M x) cs).testBit (j+1) = true := by simpa [z] using diff
        exact .rel (Nat.add_lt_add_left (a.2 z o) _)
  exact Classical.byContradiction (fun e => can _ _ (.refl _) p (t rs e))


theorem rowOrder {M : Square} {rs cs : List I} (can : Canon M rs cs) :
    (encode M rs cs).Pairwise (fun x y => key cs.length x ≤ key cs.length y) := by
  have aux (r : List I) (h : ∀ u : List I, u.Perm r → ¬Less (keys M u cs) (keys M r cs)) :
      (encode M r cs).Pairwise (fun x y => key cs.length x ≤ key cs.length y) := by
    induction r with
    | nil => simp [encode]
    | cons x xs ih =>
      apply List.pairwise_cons.mpr
      constructor
      · intro m hm
        obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hm
        obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp hy
        have p := ((move u v y).cons x).trans (List.Perm.swap _ _ _)
        exact Nat.le_of_not_lt (fun e => h _ p.symm (.rel e))
      · exact ih (fun u p e => h _ (p.cons x) (.cons e))
  exact aux rs (fun u p => can u cs p (.refl _))

theorem maskAnd (p q : I → Bool) (cs : List I) :
    mask (fun j => p j && q j) cs = mask p cs &&& mask q cs := by
  induction cs with
  | nil => simp [mask]
  | cons j cs ih =>
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and]
    cases k with
    | zero =>
      cases e : p j <;> cases f : q j <;>
        simp [Nat.testBit_zero, mask, e, f] <;> omega
    | succ k =>
      have t (r : I → Bool) : mask r (j::cs) / 2 = mask r cs := by
        simp only [mask]; split <;> omega
      rw [Nat.testBit_succ,t,ih,Nat.testBit_and,Nat.testBit_succ,t,Nat.testBit_succ,t]

def Safe (k : Nat) (ms : List Nat) : Prop :=
  ∀ x y z, [x,y,z].Sublist ms → bits k (x &&& y &&& z) ≤ 3

theorem pull {α β : Type} {f : α → β} {l : List α} {s : List β}
    (h : s.Sublist (l.map f)) : ∃ t : List α, t.Sublist l ∧ t.map f = s := by
  induction l generalizing s with
  | nil =>
    have : s = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h.length_le)
    exact ⟨[],.slnil,this.symm⟩
  | cons x xs ih =>
    simp only [List.map_cons] at h
    cases h with
    | cons _ h =>
      obtain ⟨t,ht,rfl⟩ := ih h
      exact ⟨t,ht.cons _,rfl⟩
    | cons₂ _ h =>
      obtain ⟨t,ht,rfl⟩ := ih h
      exact ⟨x::t,ht.cons₂ _,rfl⟩

theorem safeCore {M : Square} {rs cs : List I} {a : I} (free : Free M)
    (hd : (a::rs).Nodup) (hc : cs.Nodup) (hit : ∀ j ∈ cs, M a j = true) :
    Safe cs.length (encode M rs cs) := by
  intro x y z sub
  obtain ⟨t,st,e⟩ := pull (f := fun i => mask (M i) cs) (l := rs) sub
  match t with
  | [i,j,k] =>
    simp only [List.map_cons,List.map_nil,List.cons.injEq] at e
    rcases e with ⟨rfl,rfl,rfl,_⟩
    rw [← maskAnd, ← maskAnd, count]
    apply free [a,i,j,k] _ (hd.sublist (st.cons₂ a)) (hc.sublist List.filter_sublist) (by simp)
    intro b hb l hl
    have hi := hit l (List.mem_filter.mp hl).1
    have t := (List.mem_filter.mp hl).2
    simp only [Bool.and_eq_true] at t
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl|rfl|rfl|rfl <;> simp_all
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at e

theorem encodeTotal (M : Square) (rs cs : List I) :
    ((encode M rs cs).map (bits cs.length)).sum =
    tot rs (fun i => (cs.filter (M i)).length) := by
  simp [encode, tot, Function.comp_def, count]

structure Form (k : Nat) (ms : List Nat) : Prop where
  domain : ∀ m ∈ ms, m < 2^k
  safe : Safe k ms
  sorted : ms.Pairwise (fun x y => key k x ≤ key k y)
  aligned : ∀ j, j+1 < k → cols j ms = true

theorem getForm (M : Square) (free : Free M) (a : I) (cs : List I) (hc : cs.Nodup)
    (hit : ∀ j ∈ cs, M a j = true) :
    ∃ ms : List Nat, Form cs.length ms ∧ ms.length = 17 ∧
      (ms.map (bits cs.length)).sum + cs.length = (cs.map (deg (tr M))).sum := by
  obtain ⟨u,v,e⟩ := List.mem_iff_append.mp (allIds a)
  have p : ids.Perm (a::(u++v)) := e ▸ move u v a
  obtain ⟨r,c,pr,pc,can⟩ := canonical M (u++v) cs
  have q := p.trans (pr.symm.cons a)
  have nd := q.nodup distinct
  have hit' : ∀ j ∈ c, M a j = true := fun j hj => hit j (pc.subset hj)
  have t : (cs.map (deg (tr M))).sum = tot ids (fun i => (cs.filter (M i)).length) :=
    swapCount cs ids (tr M)
  have s := permSum (q.map (fun i => (cs.filter (M i)).length))
  refine ⟨encode M r c, ?_, ?_, ?_⟩
  · rw [← pc.length_eq]
    refine ⟨?_,safeCore free nd (pc.symm.nodup hc) hit',rowOrder can,colOrder can⟩
    intro m hm
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hm
    exact fits _ _
  · have := q.length_eq
    simp [ids] at this
    simp [encode]; omega
  · rw [t,← pc.length_eq,encodeTotal]
    have eq : (fun i => (c.filter (M i)).length) = (fun i => (cs.filter (M i)).length) :=
      funext fun i => (pc.filter (M i)).length_eq
    rw [eq,pc.length_eq]
    simp only [List.map_cons,List.sum_cons,List.filter_eq_self.mpr hit] at s
    exact (Nat.add_comm _ _).trans s.symm
end Z18Eq196.Rect
