import Light
/-!
Rows of size at least 7. The matrix is taken with its list of row keys minimal over all
orders of rows and columns. A prefix is rejected when a stored relabelling makes it
smaller. `Tr` is the stored search tree. Every surviving prefix must appear in a table.
-/
namespace Karp
open Z18 Z18Eq196 Z18Eq196.Rect

/-! ### relabelling -/

/-- Column `s` of the new order is column `l[s]` of the old one. -/
noncomputable def permute (x : Nat) : List Nat → Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun s _ r => Nat.add (Nat.mod (Nat.shiftRight x s) 2) (Nat.mul 2 r))

noncomputable def permOk (k : Nat) : List Nat → Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun used => Nat.beq used (Nat.sub (Nat.pow 2 k) 1))
    (fun s _ ih used => cond (Nat.blt s k) (cond (Nat.beq (Nat.land used (Nat.pow 2 s)) 0)
      (force (Nat.lor used (Nat.pow 2 s)) ih) false) false)

theorem permute_mask (p : I → Bool) (cs : List I) (d : I) (l : List Nat) (h : ∀ s ∈ l, s < cs.length) :
    permute (mask p cs) l = mask p (l.map fun s => cs.getD s d) := by
  have bit : ∀ (cs : List I) s, s < cs.length → (mask p cs).testBit s = p (cs.getD s d) := by
    intro cs
    induction cs with
    | nil => intro s h; simp at h
    | cons c cs ih =>
      intro s h
      cases s with
      | zero => rw [Nat.testBit_zero]; cases e : p c <;> simp [mask, e]
      | succ s =>
        have : mask p (c::cs) / 2 = mask p cs := by simp only [mask]; split <;> omega
        rw [Nat.testBit_succ, this, ih s (by simpa using h)]; simp
  induction l with
  | nil => rfl
  | cons s l ih =>
    have a := ih fun s hs => h s (by simp [hs])
    have b := bit cs s (h s (by simp))
    show (mask p cs >>> s) % 2 + 2 * permute (mask p cs) l = _
    rw [a]; simp only [List.map_cons, mask]
    congr 1
    rw [← b, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
    have := Nat.mod_two_eq_zero_or_one (mask p cs / 2^s)
    rcases this with e | e <;> simp [e]

theorem used_bit {used s : Nat} (h : Nat.beq (Nat.land used (Nat.pow 2 s)) 0 = true) : used.testBit s = false := by
  have e : used &&& 2^s = 0 := Nat.eq_of_beq_eq_true h
  have := congrArg (fun n => n.testBit s) e
  simpa [Nat.testBit_and, Nat.testBit_two_pow_self] using this

theorem permOk_sound {k : Nat} : ∀ (l : List Nat) used, permOk k l used = true →
    l.Nodup ∧ (∀ s ∈ l, s < k ∧ used.testBit s = false) ∧ ∀ j < k, used.testBit j = true ∨ j ∈ l := by
  intro l
  induction l with
  | nil =>
    intro used h
    have e : used = 2^k - 1 := Nat.eq_of_beq_eq_true h
    refine ⟨List.nodup_nil, by simp, fun j hj => Or.inl ?_⟩
    rw [e, Nat.testBit_two_pow_sub_one]; simpa using hj
  | cons s l ih =>
    intro used h
    have h : cond (Nat.blt s k) (cond (Nat.beq (Nat.land used (Nat.pow 2 s)) 0)
      (force (Nat.lor used (Nat.pow 2 s)) (permOk k l)) false) false = true := h
    obtain ⟨h1, h⟩ := cond_and h
    obtain ⟨h2, h⟩ := cond_and h
    rw [force_eq] at h
    have sk : s < k := Nat.le_of_ble_eq_true h1
    have us := used_bit h2
    obtain ⟨a, b, c⟩ := ih _ h
    have bit : ∀ j, (Nat.lor used (Nat.pow 2 s)).testBit j = (used.testBit j || decide (s = j)) := by
      intro j; show (used ||| 2^s).testBit j = _; rw [Nat.testBit_or, Nat.testBit_two_pow]
    refine ⟨List.nodup_cons.mpr ⟨?_, a⟩, ?_, ?_⟩
    · intro hs; have := (b s hs).2; rw [bit] at this; simp at this
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact ⟨sk, us⟩
      · have := b r hr; rw [bit, Bool.or_eq_false_iff] at this; exact ⟨this.1, this.2.1⟩
    · intro j hj
      rcases c j hj with e | e
      · rw [bit, Bool.or_eq_true] at e
        rcases e with e | e
        · exact Or.inl e
        · right; simp at e; simp [e]
      · right; simp [e]

theorem perm_cols {cs : List I} (d : I) {l : List Nat} (h : permOk cs.length l 0 = true) :
    (l.map fun s => cs.getD s d).Perm cs := by
  obtain ⟨a, b, c⟩ := permOk_sound l 0 h
  have p : l.Perm (List.range cs.length) := by
    apply (List.perm_ext_iff_of_nodup a List.nodup_range).mpr
    intro j; rw [List.mem_range]
    exact ⟨fun h => (b j h).1, fun h => (c j h).resolve_left (by simp)⟩
  have q := p.map fun s => cs.getD s d
  have e : (List.range cs.length).map (fun s => cs.getD s d) = cs := by
    apply List.ext_getElem (by simp)
    intro i h1 h2; simp at h1; simp [h1]
  rwa [e] at q

/-- Compare relabelled rows, in the order `r1, r2, ...`, with the prefix. -/
noncomputable def cmp (k : Nat) (p sig : List Nat) : List Nat → List Nat → Nat → Bool :=
  List.rec (motive := fun _ => List Nat → Nat → Bool) (fun _ _ => false)
    (fun r _ ih ys used => List.rec (motive := fun _ => Bool) false
      (fun y ys _ => cond (Nat.blt r p.length) (cond (Nat.beq (Nat.land used (Nat.pow 2 r)) 0)
        (force (permute (p.getD r 0) sig) fun z => cond (Nat.beq z y) (ih ys (Nat.lor used (Nat.pow 2 r)))
          (Nat.blt (key k z) (key k y))) false) false) ys)

theorem cmp_sound {k : Nat} {p sig : List Nat} : ∀ rho ys used, cmp k p sig rho ys used = true →
    ∃ l : List Nat, l.Nodup ∧ (∀ r ∈ l, r < p.length ∧ used.testBit r = false) ∧
      ∀ u v, Less (l.map (fun r => key k (permute (p.getD r 0) sig)) ++ u) (ys.map (key k) ++ v) := by
  intro rho
  induction rho with
  | nil => intro ys used h; simp [cmp] at h
  | cons r rho ih =>
    intro ys used h
    cases ys with
    | nil => simp [cmp] at h
    | cons y ys =>
      have h : cond (Nat.blt r p.length) (cond (Nat.beq (Nat.land used (Nat.pow 2 r)) 0)
        (force (permute (p.getD r 0) sig) fun z => cond (Nat.beq z y) (cmp k p sig rho ys (Nat.lor used (Nat.pow 2 r)))
          (Nat.blt (key k z) (key k y))) false) false = true := h
      obtain ⟨h1, h⟩ := cond_and h
      obtain ⟨h2, h⟩ := cond_and h
      rw [force_eq] at h
      have rl : r < p.length := Nat.le_of_ble_eq_true h1
      have us := used_bit h2
      cases e : Nat.beq (permute (p.getD r 0) sig) y with
      | true =>
        rw [e, Bool.cond_true] at h
        have e := Nat.eq_of_beq_eq_true e
        obtain ⟨l, a, b, c⟩ := ih ys _ h
        have bit : ∀ j, (Nat.lor used (Nat.pow 2 r)).testBit j = (used.testBit j || decide (r = j)) := by
          intro j; show (used ||| 2^r).testBit j = _; rw [Nat.testBit_or, Nat.testBit_two_pow]
        refine ⟨r::l, List.nodup_cons.mpr ⟨?_, a⟩, ?_, ?_⟩
        · intro hr; have := (b r hr).2; rw [bit] at this; simp at this
        · intro s hs
          rcases List.mem_cons.mp hs with rfl | hs
          · exact ⟨rl, us⟩
          · have := b s hs; rw [bit, Bool.or_eq_false_iff] at this; exact ⟨this.1, this.2.1⟩
        · intro u v
          simp only [List.map_cons, List.cons_append, e]
          exact List.Lex.cons (c u v)
      | false =>
        rw [e, Bool.cond_false] at h
        refine ⟨[r], by simp, ?_, ?_⟩
        · intro s hs; rcases List.mem_singleton.mp hs with rfl; exact ⟨rl, us⟩
        · intro u v
          exact List.Lex.rel (Nat.le_of_ble_eq_true h)

noncomputable def lower (k : Nat) (p rho sig : List Nat) : Bool :=
  cond (permOk k sig 0) (cmp k p sig rho p 0) false

theorem not_lower {M : Square} {rs cs : List I} (can : Canon M rs cs) (nd : rs.Nodup) {p t rho sig : List Nat}
    (e : encode M rs cs = p ++ t) (h : lower cs.length p rho sig = true) : False := by
  obtain ⟨h1, h2⟩ := cond_and h
  obtain ⟨l, a, b, c⟩ := cmp_sound rho p 0 h2
  have d : I := 0
  have pc := perm_cols d h1
  have len : p.length ≤ rs.length := by
    have := congrArg List.length e; simp [encode] at this; omega
  let rr := l.map fun r => rs.getD r d
  have inj : rr.Nodup := by
    refine List.Nodup.map_on ?_ a
    intro x hx y hy exy
    have hx := (b x hx).1; have hy := (b y hy).1
    have e1 : rs.getD x d = rs[x]'(by omega) := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem]; rfl
    have e2 : rs.getD y d = rs[y]'(by omega) := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem]; rfl
    rw [e1, e2] at exy
    exact (List.Nodup.getElem_inj_iff nd).mp exy
  have sub : rr ⊆ rs := by
    intro i hi
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hi
    have := (b r hr).1
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; exact List.getElem_mem _
  obtain ⟨rest, pr⟩ : ∃ l, rs.Perm (rr ++ l) := by
    obtain ⟨l', p1, s1⟩ := List.subperm_of_subset inj sub
    obtain ⟨m, hm⟩ := s1.exists_perm_append
    exact ⟨m, hm.trans (p1.append_right m)⟩
  refine can (rr ++ rest) _ pr.symm pc ?_
  have k1 : keys M (rr ++ rest) (sig.map fun s => cs.getD s d) =
      l.map (fun r => key cs.length (permute (p.getD r 0) sig)) ++
        keys M rest (sig.map fun s => cs.getD s d) := by
    unfold keys
    rw [List.map_append, pc.length_eq]
    congr 1
    rw [List.map_map]
    apply List.map_congr_left
    intro r hr
    have hr := (b r hr).1
    have g : p.getD r 0 = mask (M (rs.getD r d)) cs := by
      have q := congrArg (fun z => z.getD r 0) e
      simp only [encode] at q
      rw [List.getD_eq_getElem?_getD (l := p ++ t), List.getElem?_append_left hr, ← List.getD_eq_getElem?_getD] at q
      rw [← q]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show r < rs.length by omega)]
    have sb := (permOk_sound sig 0 h1).2.1
    show key cs.length (mask (M (rs.getD r d)) _) = _
    rw [g, permute_mask _ cs d sig fun s hs => (sb s hs).1]
  have k2 : keys M rs cs = p.map (key cs.length) ++ t.map (key cs.length) := by
    rw [← List.map_append, ← e]; simp [keys, encode]
  rw [k1, k2]; exact c _ _


/-! ### the stored tree -/

/-- Positions where columns `j` and `j+1` agree, or have a 0 before a 1. -/
def tie (k x : Nat) : Nat := Nat.sub (Nat.sub (Nat.pow 2 (Nat.sub k 1)) 1)
  (Nat.mod (Nat.xor x (Nat.shiftRight x 1)) (Nat.pow 2 (Nat.sub k 1)))
def bad (k x : Nat) : Nat := Nat.land (Nat.shiftRight x 1) (Nat.sub (Nat.sub (Nat.pow 2 k) 1) x)

def tieOf (k : Nat) : List Nat → Nat
  | [] => 2^(k-1) - 1
  | x::a => tieOf k a &&& tie k x

theorem tie_bit {k x j : Nat} (h : (tie k x).testBit j = true) : x.testBit j = x.testBit (j+1) := by
  have e : tie k x = 2^(k-1) - ((x ^^^ (x >>> 1)) % 2^(k-1) + 1) := by
    show 2^(k-1) - 1 - _ = _; rw [Nat.sub_sub, Nat.add_comm]; rfl
  rw [e, Nat.testBit_two_pow_sub_succ (Nat.mod_lt _ (Nat.pow_pos (by omega)))] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Nat.testBit_mod_two_pow, Nat.testBit_xor,
    Nat.testBit_shiftRight, Bool.and_eq_false_iff, decide_eq_false_iff_not] at h
  rcases h with ⟨lt, h | h⟩
  · omega
  · rw [Nat.add_comm 1 j] at h
    revert h; cases x.testBit j <;> cases x.testBit (j+1) <;> simp

theorem tieOf_bit {k j : Nat} (a : List Nat) (h : (tieOf k a).testBit j = true) :
    j < k - 1 ∧ ∀ x ∈ a, x.testBit j = x.testBit (j+1) := by
  induction a with
  | nil => rw [tieOf, Nat.testBit_two_pow_sub_one] at h; exact ⟨by simpa using h, by simp⟩
  | cons x a ih =>
    rw [tieOf, Nat.testBit_and, Bool.and_eq_true] at h
    obtain ⟨l, g⟩ := ih h.1
    refine ⟨l, ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact tie_bit h.2
    · exact g y hy

theorem cols_next {j : Nat} {a t : List Nat} {x : Nat} (h : ∀ y ∈ a, y.testBit j = y.testBit (j+1))
    (c : cols j (a ++ x::t) = true) : x.testBit j = true ∨ x.testBit (j+1) = false := by
  induction a with
  | nil =>
    rw [List.nil_append, cols] at c
    split at c
    · rename_i e; have := eq_of_beq e; rw [this]; cases x.testBit (j+1) <;> simp
    · exact Or.inl c
  | cons y a ih =>
    rw [List.cons_append, cols, h y (by simp)] at c
    simp only [beq_self_eq_true, if_true] at c
    exact ih (fun z hz => h z (by simp [hz])) c

theorem bad_free {k : Nat} {a t : List Nat} {x : Nat} (hx : x < 2^k)
    (c : ∀ j, j + 1 < k → cols j (a.reverse ++ x::t) = true) : bad k x &&& tieOf k a = 0 := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [Nat.zero_testBit, Nat.testBit_and]
  cases e : (tieOf k a).testBit j with
  | false => simp
  | true =>
    obtain ⟨l, g⟩ := tieOf_bit a e
    have := cols_next (fun y hy => g y (List.mem_reverse.mp hy)) (c j (by omega))
    have b : (bad k x).testBit j = (x.testBit (j+1) && (decide (j < k) && !x.testBit j)) := by
      show ((x >>> 1) &&& (2^k - 1 - x)).testBit j = _
      rw [Nat.sub_sub, Nat.add_comm 1 x, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_succ hx, Nat.add_comm 1 j]
    rw [b]; rcases this with h | h <;> simp [h]

inductive Tr where
  | stop
  | cut
  | wit (rho sig : List Nat) (next : Tr)
  | node (f : Nat) (child next : Tr)

/-- Data shared by the whole check. `W`, `F`, `cnt`: table of surviving prefixes. -/
structure HPar where
  k : Nat
  q : Nat
  B : Nat
  need : Nat
  W : Nat
  F : Nat
  cnt : Nat
  P : Nat
  R : Nat
  H : Nat
  X : Nat

section
variable (k q B W F cnt P R H X : Nat)

/-- State: candidates, rows left, weight left, ties, once, twice, prefix, its code. -/
noncomputable def hv : Tr → Nat → Nat → Nat → Nat → Nat → Nat → List Nat → Nat → Bool :=
  Tr.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat → Nat → List Nat → Nat → Bool)
    (fun S _ _ _ _ _ _ _ => isZero (Nat.div (Nat.log2 S) B) true false)
    (fun S L need _ _ _ _ _ => force (Nat.div (Nat.log2 S) B) fun i => isZero i true
      (force (bits k (Nat.mod (Nat.shiftRight X (Nat.mul k i)) (Nat.pow 2 k))) fun c =>
        cond (Nat.blt 0 c) (Nat.blt (Nat.mul L c) need) false))
    (fun rho sig _ ih S L need ti on tw a code => force S fun S => force (Nat.log2 S) fun b => force (Nat.div b B) fun i =>
      isZero i false (force (Nat.mod (Nat.shiftRight X (Nat.mul k i)) (Nat.pow 2 k)) fun x =>
        cond (lower k (List.reverse (x::a)) rho sig) (ih (Nat.xor S (Nat.pow 2 b)) L need ti on tw a code) false))
    (fun f _ _ ihc ihn S L need ti on tw a code => force S fun S => force (Nat.log2 S) fun b => force (Nat.div b B) fun i =>
      isZero i false (force (Nat.mod (Nat.shiftRight X (Nat.mul k i)) (Nat.pow 2 k)) fun x =>
        force (Nat.mod (Nat.shiftRight P (Nat.mul B i)) (Nat.pow 2 q)) fun g =>
        force (Nat.sub L 1) fun L' => force (Nat.sub need (bits k x)) fun need' =>
        force (Nat.add (Nat.mul code (Nat.pow 2 k)) x) fun code' =>
        force (Nat.lor tw (Nat.land on g)) fun tw' => force (Nat.lor on g) fun on' =>
        force (Nat.land ti (tie k x)) fun ti' =>
        cond (cond (Nat.ble need' (Nat.mul 6 L')) (cond (Nat.blt f cnt) (Nat.beq (fld W F f) code') false) true)
          (cond (ihc (next P R H (Nat.add tw' (Nat.mul (Nat.pow 2 q) ti')) (Nat.succ b)) L' need' ti' on' tw' (x::a) code')
            (ihn (Nat.xor S (Nat.pow 2 b)) L need ti on tw a code) false) false))

theorem hv_wit (rho sig : List Nat) (n : Tr) (S L need ti on tw : Nat) (a : List Nat) (code : Nat) :
    hv k q B W F cnt P R H X (.wit rho sig n) S L need ti on tw a code =
      if Nat.log2 S / B = 0 then false else
        cond (lower k (List.reverse ((Nat.mod (Nat.shiftRight X (Nat.mul k (Nat.log2 S / B))) (Nat.pow 2 k))::a)) rho sig)
          (hv k q B W F cnt P R H X n (S ^^^ 2^Nat.log2 S) L need ti on tw a code) false := by
  have e : hv k q B W F cnt P R H X (.wit rho sig n) S L need ti on tw a code =
    force S (fun S => force (Nat.log2 S) fun b => force (Nat.div b B) fun i =>
      isZero i false (force (Nat.mod (Nat.shiftRight X (Nat.mul k i)) (Nat.pow 2 k)) fun x =>
        cond (lower k (List.reverse (x::a)) rho sig) (hv k q B W F cnt P R H X n (Nat.xor S (Nat.pow 2 b)) L need ti on tw a code) false)) := rfl
  rw [e]; simp only [force_eq, isZero_eq]; rfl

theorem hv_node (f : Nat) (c n : Tr) (S L need ti on tw : Nat) (a : List Nat) (code : Nat) (i x g : Nat)
    (hi : Nat.log2 S / B = i+1) (hx : Nat.mod (Nat.shiftRight X (Nat.mul k (i+1))) (Nat.pow 2 k) = x)
    (hg : Nat.mod (Nat.shiftRight P (Nat.mul B (i+1))) (Nat.pow 2 q) = g)
    (h : hv k q B W F cnt P R H X (.node f c n) S L need ti on tw a code = true) :
    (need - bits k x ≤ 6*(L-1) → f < cnt ∧ fld W F f = code * 2^k + x) ∧
    hv k q B W F cnt P R H X c (next P R H ((tw ||| (on &&& g)) + 2^q * (ti &&& tie k x)) (Nat.log2 S + 1)) (L-1)
      (need - bits k x) (ti &&& tie k x) (on ||| g) (tw ||| (on &&& g)) (x::a) (code * 2^k + x) = true ∧
    hv k q B W F cnt P R H X n (S ^^^ 2^Nat.log2 S) L need ti on tw a code = true := by
  have e : hv k q B W F cnt P R H X (.node f c n) S L need ti on tw a code =
    force S (fun S => force (Nat.log2 S) fun b => force (Nat.div b B) fun i =>
      isZero i false (force (Nat.mod (Nat.shiftRight X (Nat.mul k i)) (Nat.pow 2 k)) fun x =>
        force (Nat.mod (Nat.shiftRight P (Nat.mul B i)) (Nat.pow 2 q)) fun g =>
        force (Nat.sub L 1) fun L' => force (Nat.sub need (bits k x)) fun need' =>
        force (Nat.add (Nat.mul code (Nat.pow 2 k)) x) fun code' =>
        force (Nat.lor tw (Nat.land on g)) fun tw' => force (Nat.lor on g) fun on' =>
        force (Nat.land ti (tie k x)) fun ti' =>
        cond (cond (Nat.ble need' (Nat.mul 6 L')) (cond (Nat.blt f cnt) (Nat.beq (fld W F f) code') false) true)
          (cond (hv k q B W F cnt P R H X c (next P R H (Nat.add tw' (Nat.mul (Nat.pow 2 q) ti')) (Nat.succ b)) L' need' ti' on' tw' (x::a) code')
            (hv k q B W F cnt P R H X n (Nat.xor S (Nat.pow 2 b)) L need ti on tw a code) false) false)) := rfl
  rw [e] at h; simp only [force_eq, isZero_eq] at h
  have hi' : Nat.div (Nat.log2 S) B = i+1 := hi
  rw [hi', if_neg (by omega), hx, hg] at h
  obtain ⟨h1, h⟩ := cond_and h
  obtain ⟨h2, h3⟩ := cond_and h
  refine ⟨?_, h2, h3⟩
  intro le
  rw [show Nat.ble (Nat.sub need (bits k x)) (Nat.mul 6 (Nat.sub L 1)) = true from Nat.ble_eq_true_of_le le, Bool.cond_true] at h1
  obtain ⟨h4, h5⟩ := cond_and h1
  exact ⟨Nat.le_of_ble_eq_true h4, Nat.eq_of_beq_eq_true h5⟩
end

/-- Field of a heavy row: signature, then the tie positions it may not use. -/
noncomputable def hsig (sg : Nat → Nat) (q k x : Nat) : Nat := sg x + 2^q * bad k x

theorem wt_le (k : Nat) (t : List Nat) (c : Nat) (h : ∀ x ∈ t, bits k x ≤ c) : wt k t ≤ t.length * c := by
  induction t with
  | nil => simp [wt]
  | cons x t ih =>
    have a := ih (fun y hy => h y (by simp [hy]))
    have b := h x (by simp)
    simp only [wt, List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul] at a ⊢; omega

theorem top_bit {S q i m : Nat} (hb : S.testBit ((q+1)*(i+1)+q) = true) (hm : Nat.log2 S / (q+1) = m+1) :
    i ≤ m ∧ (S ^^^ 2^Nat.log2 S).testBit ((q+1)*(i+1)+q) = true ∨ i = m := by
  have nz : S ≠ 0 := by intro e; subst e; simp at hb
  have le := (Nat.le_log2 nz).mpr (Nat.ge_two_pow_of_testBit hb)
  have d := Nat.div_le_div_right (c := q+1) le
  rw [div_field, hm] at d
  by_cases e : (q+1)*(i+1)+q = Nat.log2 S
  · right; rw [← e, div_field] at hm; omega
  · left; exact ⟨by omega, by rw [Nat.testBit_xor, hb, Nat.testBit_two_pow_of_ne (Ne.symm e)]; rfl⟩

theorem hv_sound {sg : Nat → Nat} {q m W F cnt P R H X : Nat} {hs : List Nat} {M : Square} {rs cs : List I}
    (hq : 60 ≤ q) (hk : 1 ≤ cs.length) (can : Canon M rs cs) (nd : rs.Nodup)
    (hm : q + cs.length - 1 = m)
    (hp : Holds (hsig sg q cs.length) m cs.length hs P R H X)
    (ord : hs.Pairwise fun x y => key cs.length y < key cs.length x)
    (cov : ∀ x, x < 2^cs.length → 7 ≤ bits cs.length x → x ∈ hs)
    (fit : ∀ x ∈ encode M rs cs, x < 2^cs.length ∧ sg x < 2^q)
    (sgfit : ∀ x ∈ hs, sg x < 2^q)
    (tri : Tri sg (encode M rs cs)) (trir : ∀ l, l.Perm (encode M rs cs) → Tri sg l)
    (sorted : (encode M rs cs).Pairwise fun x y => key cs.length x ≤ key cs.length y)
    (col : ∀ j, j + 1 < cs.length → cols j (encode M rs cs) = true) :
    ∀ tr S L need a, hv cs.length q (m+1) W F cnt P R H X tr S L need (tieOf cs.length a) (onOf sg a) (twOf sg a) a
        (codeOf cs.length a) = true →
      ∀ x t, encode M rs cs = a.reverse ++ x::t → (x::t).length = L → need ≤ wt cs.length (x::t) →
      (∃ i, Loc m hs S x i) →
      ∃ f a' t', f < cnt ∧ fld W F f = codeOf cs.length a' ∧ encode M rs cs = a'.reverse ++ t' ∧
        ∀ y ∈ t', bits cs.length y ≤ 6 := by
  intro tr
  induction tr with
  | stop =>
    intro S L need a h x t _ _ _ ⟨i, hi, _, hb⟩
    have h : isZero (Nat.div (Nat.log2 S) (m+1)) true false = true := h
    rw [isZero_eq] at h
    split at h
    · rename_i z
      have nz : S ≠ 0 := by intro e; subst e; simp at hb
      have le := (Nat.le_log2 nz).mpr (Nat.ge_two_pow_of_testBit hb)
      have := Nat.div_le_div_right (c := m+1) le
      rw [div_field] at this
      have z : Nat.log2 S / (m+1) = 0 := z
      omega
    · simp at h
  | cut =>
    intro S L need a h x t e len hw ⟨i, hi, ex, hb⟩
    have h : force (Nat.div (Nat.log2 S) (m+1)) (fun i => isZero i true
      (force (bits cs.length (Nat.mod (Nat.shiftRight X (Nat.mul cs.length i)) (Nat.pow 2 cs.length))) fun c =>
        cond (Nat.blt 0 c) (Nat.blt (Nat.mul L c) need) false)) = true := h
    rw [force_eq, isZero_eq, force_eq] at h
    have nz : S ≠ 0 := by intro e; subst e; simp at hb
    have le := (Nat.le_log2 nz).mpr (Nat.ge_two_pow_of_testBit hb)
    have d := Nat.div_le_div_right (c := m+1) le
    rw [div_field] at d
    obtain ⟨n, hn⟩ : ∃ n, Nat.log2 S / (m+1) = n+1 := ⟨Nat.log2 S / (m+1) - 1, by omega⟩
    have hn' : Nat.div (Nat.log2 S) (m+1) = n+1 := hn
    rw [hn', if_neg (by omega)] at h
    obtain ⟨h0, h⟩ := cond_and h
    have h0 : 0 < bits cs.length (Nat.mod (Nat.shiftRight X (Nat.mul cs.length (n+1))) (Nat.pow 2 cs.length)) :=
      Nat.le_of_ble_eq_true h0
    have h : L * bits cs.length (Nat.mod (Nat.shiftRight X (Nat.mul cs.length (n+1))) (Nat.pow 2 cs.length)) + 1 ≤ need :=
      Nat.le_of_ble_eq_true h
    by_cases lt : n < hs.length
    · rw [hp.cell lt] at h
      have kx : key cs.length hs[n] ≤ key cs.length x := by
        rw [← ex]
        by_cases q : i = n
        · subst q; exact Nat.le_refl _
        · exact Nat.le_of_lt (List.pairwise_iff_getElem.mp ord i n hi lt (by omega))
      have bx := Quad.key_le_bits (fit x (by rw [e]; simp)).1 kx
      have all : ∀ y ∈ x::t, bits cs.length y ≤ bits cs.length hs[n] := by
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact bx
        · have s := (List.pairwise_cons.mp (List.pairwise_append.mp (e ▸ sorted)).2.1).1 y hy
          exact Nat.le_trans (Quad.key_le_bits (fit y (by rw [e]; simp [hy])).1 s) bx
      have := wt_le cs.length (x::t) _ all
      rw [len] at this; omega
    · -- the top field lies above the pool, so it reads zero
      have z : Nat.mod (Nat.shiftRight X (Nat.mul cs.length (n+1))) (Nat.pow 2 cs.length) = 0 := by
        have pl : ∀ l : List Nat, (∀ x ∈ l, x < 2^cs.length) → pack cs.length l < 2^(cs.length * l.length) := by
          intro l
          induction l with
          | nil => intro _; simp [pack]
          | cons y l ih =>
            intro h
            have a := ih fun z hz => h z (by simp [hz])
            have b := h y (by simp)
            have := Nat.mul_le_mul_left (2^cs.length) a
            rw [Nat.succ_eq_add_one, Nat.mul_succ] at this
            rw [pack, List.length_cons, Nat.mul_succ, Nat.pow_add, Nat.mul_comm (2^(cs.length * l.length))]; omega
        rw [hp.x]
        have f := fld_shift cs.length (pack cs.length hs) n
        refine f.trans ?_
        show (pack cs.length hs >>> (cs.length * n)) % 2^cs.length = 0
        rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (pl hs hp.fit)
          (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ (by omega)))), Nat.zero_mod]
      have bz : ∀ k, bits k 0 = 0 := by intro k; induction k with
        | zero => rfl
        | succ k ih => simp [bits, ih]
      rw [z, bz] at h0; omega
  | wit rho sig n ih =>
    intro S L need a h x t e len hw ⟨i, hi, ex, hb⟩
    rw [hv_wit] at h
    split at h
    · simp at h
    · rename_i nz
      obtain ⟨n', hn⟩ : ∃ n, Nat.log2 S / (m+1) = n+1 := ⟨Nat.log2 S / (m+1) - 1, by have := Nat.pos_of_ne_zero nz; omega⟩
      obtain ⟨h1, h2⟩ := cond_and h
      rcases top_bit hb hn with ⟨_, b⟩ | eq
      · exact ih _ L need a h2 x t e len hw ⟨i, hi, ex, b⟩
      · subst eq
        rw [hn, hp.cell hi, ex] at h1
        exact (not_lower can nd (p := (x::a).reverse) (t := t) (by rw [e]; simp) h1).elim
  | node f c n ihc ihn =>
    intro S L need a h x t e len hw ⟨i, hi, ex, hb⟩
    have nz : S ≠ 0 := by intro e; subst e; simp at hb
    have le := (Nat.le_log2 nz).mpr (Nat.ge_two_pow_of_testBit hb)
    have d := Nat.div_le_div_right (c := m+1) le
    rw [div_field] at d
    obtain ⟨n', hn⟩ : ∃ n, Nat.log2 S / (m+1) = n+1 := ⟨Nat.log2 S / (m+1) - 1, by omega⟩
    have top := top_bit hb hn
    by_cases eq : i = n'
    · subst eq
      have fx := fit x (by rw [e]; simp)
      have hg : Nat.mod (Nat.shiftRight P (Nat.mul (m+1) (i+1))) (Nat.pow 2 q) = sg x := by
        have f := hp.field hi
        have dv : (2:Nat)^q ∣ 2^(m+1) := Nat.pow_dvd_pow 2 (by omega)
        have : Nat.mod (Nat.mod (Nat.shiftRight P (Nat.mul (m+1) (i+1))) (2^(m+1))) (2^q) =
            Nat.mod (Nat.shiftRight P (Nat.mul (m+1) (i+1))) (2^q) := Nat.mod_mod_of_dvd _ dv
        refine this.symm.trans ?_
        rw [f, ex]; show (sg x + 2^q * bad cs.length x) % 2^q = sg x
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt fx.2]
      obtain ⟨h1, h2, _⟩ := hv_node _ _ _ _ _ _ _ _ _ _ f c n S L need _ _ _ a _ i x (sg x) hn (by rw [hp.cell hi, ex]) hg h
      have wx : wt cs.length (x::t) = bits cs.length x + wt cs.length t := by simp [wt]
      have e' : encode M rs cs = (x::a).reverse ++ t := by rw [e]; simp
      have st := (List.pairwise_cons.mp (List.pairwise_append.mp (e ▸ sorted)).2.1)
      by_cases small : ∀ y ∈ t, bits cs.length y ≤ 6
      · have b := wt_le cs.length t 6 small
        have l : t.length = L - 1 := by simp at len; omega
        obtain ⟨fl, fe⟩ := h1 (by rw [l] at b; omega)
        exact ⟨f, x::a, t, fl, fe, e', small⟩
      · cases t with
        | nil => simp at small
        | cons y t =>
          have y7 : 7 ≤ bits cs.length y := by
            apply Nat.le_of_not_lt; intro lt
            apply small; intro z hz
            rcases List.mem_cons.mp hz with rfl | hz
            · omega
            · have s := (List.pairwise_cons.mp st.2).1 z hz
              have := Quad.key_le_bits (fit z (by rw [e]; simp [hz])).1 s; omega
          have fy := fit y (by rw [e]; simp)
          obtain ⟨j, hj, ey⟩ := List.getElem_of_mem (cov y fy.1 y7)
          have ji : j ≤ i := by
            apply Nat.le_of_not_lt; intro lt
            have o := List.pairwise_iff_getElem.mp ord i j hi hj lt
            rw [ex, ey] at o
            have := st.1 y (by simp); omega
          refine ihc _ (L-1) _ (x::a) h2 y t e' (by simp at len ⊢; omega) (by omega) ⟨j, hj, ey, ?_⟩
          have pr : ((x::a) ++ (y::t)).Perm (encode M rs cs) := by
            rw [e']; exact List.Perm.append_right _ (List.reverse_perm _).symm
          have z1 := disjoint_two sg (trir _ pr) (y := y) (by simp)
          have z2 : bad cs.length y &&& tieOf cs.length (x::a) = 0 := bad_free fy.1 (fun j hj => e' ▸ col j hj)
          have t1 : twOf sg (x::a) < 2^q := twOf_lt sg _ fun z hz => by
            have : z ∈ encode M rs cs := by rw [e']; exact List.mem_append_left _ (List.mem_reverse.mpr hz)
            exact (fit z this).2
          have t2 : tieOf cs.length (x::a) < 2^(cs.length-1) := by
            apply Nat.lt_of_le_of_lt Nat.and_le_right
            apply Nat.lt_of_le_of_lt (Nat.sub_le _ _)
            have := Nat.pow_pos (n := cs.length-1) (by omega : 0 < 2)
            show 2^(cs.length-1) - 1 < _; omega
          have T : twOf sg (x::a) + 2^q * tieOf cs.length (x::a) < 2^m := by
            have a := Nat.mul_le_mul_left (2^q) t2
            rw [Nat.succ_eq_add_one, Nat.mul_succ, ← Nat.pow_add, show q + (cs.length-1) = m by omega] at a; omega
          refine hp.sel (by omega) T hj ?_ ?_
          · rw [ey]
            show (sg y + 2^q * bad cs.length y) &&& (twOf sg (x::a) + 2^q * tieOf cs.length (x::a)) = 0
            rw [split_land fy.2 t1, z1, z2]; simp
          · rcases top with ⟨_, _⟩ | _
            · have q1 := Nat.mul_le_mul_left (m+1) (Nat.succ_le_succ ji); simp only [Nat.succ_eq_add_one] at q1; omega
            · have q1 := Nat.mul_le_mul_left (m+1) (Nat.succ_le_succ ji); simp only [Nat.succ_eq_add_one] at q1; omega
    · obtain ⟨b1, b2⟩ := top.resolve_right eq
      have h3 : hv cs.length q (m+1) W F cnt P R H X n (S ^^^ 2^Nat.log2 S) L need (tieOf cs.length a) (onOf sg a) (twOf sg a) a
          (codeOf cs.length a) = true :=
        (hv_node _ _ _ _ _ _ _ _ _ _ f c n S L need _ _ _ a _ n' _ _ hn rfl rfl h).2.2
      exact ihn _ L need a h3 x t e len hw ⟨i, hi, ex, b2⟩

#print axioms hv_sound
end Karp
