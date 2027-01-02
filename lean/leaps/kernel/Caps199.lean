import SixFacts
import Six105
import Six111
import ReduceH
import Weights199
import Nine
import Match
import Cap11
/-! Caps on loads in a matrix of weight 199, from the two searches. -/
namespace Karp
open Z18 Z18Eq196 Z18Eq196.Rect
set_option maxRecDepth 100000

theorem K10.tree105 : hv 10 14 210 (219+1) 160 B105.front B105.count K10.hP K10.hR K10.hH K10.hX B105.tree
    (next K10.hP K10.hR K10.hH (2^210 * (2^(10-1)-1)) ((219+1)*((heavyList 10).length+1))) 17 105 (2^(10-1)-1) 0 0 1 1 = true := by decide +kernel
namespace K10
theorem load105 (done : ∀ f < B105.count, ∃ tr, chk tr (fld 160 B105.front f) = true) {M : Square} (free : Free M) {a : I} {cs : List I} (hc : cs.Nodup)
    (hit : ∀ j ∈ cs, M a j = true) (len' : cs.length = 10)
    (hleaf : ∀ r c d, c.Perm cs → (a::r).Perm ids → wt 10 (encode M r c) = 105 + d → leaf d (encode M r c) = true → False) :
    (cs.map (deg (tr M))).sum < 105 + 10 := by
  have s : ∀ x, S x < 2^210 := fun x => by rw [← sgEq, ← len]; exact sg4_lt _ _ x
  have ch : Chain (sg4 10 l4) 210 10 (p6::[p5,p4,p3,p2,p1,p0]) 0 := by rw [sgEq]; exact chainOk_sound s _ _ chain
  have six : ∀ x ∈ (layer 10 6).reverse, x < 2^10 := fun x hx => (mem_layer.mp (List.mem_reverse.mp hx)).1
  exact search_cap6 (k := 10) (w := 14) (q := 210) (m := 219) (need := 105) (l4 := l4) (hs := heavyList 10) (h6 := (layer 10 6).reverse) (six := p6) (rest := [p5,p4,p3,p2,p1,p0])
    (fd := fd) (wd := wd) (tx := tx) (st := st) (q4 := q4) (ts := [40,24,16,12,9,7,5,4,3,2]) (leaf := leaf) (tree := B105.tree) (W := 160) (F := B105.front) (cnt := B105.count)
    (P := hP) (R := hR) (H := hH) (X := hX) (P6 := sP) (R6 := sR) (H6 := sH) (X6 := sX) (n6 := p6.n)
    len (by decide) (by decide) rfl (fun T hT => Nat.le_of_ble_eq_true (List.all_eq_true.mp four T hT))
    (by rw [sgEq]; exact tabOk_sound tab (fun x hx => hsig_lt (s x) (heavy_lt hx) (by decide)) (fun x hx => heavy_lt hx))
    (desc_sound _ ord) (fun x hx h => mem_heavy hx h)
    (by rw [sgEq]; exact tabOk_sound sTab (fun x hx => hsig_lt (s x) (six x hx) (by decide)) six)
    sLen (desc_sound _ sOrd) (fun x hx h => List.mem_reverse.mpr (mem_layer.mpr ⟨hx, h⟩))
    (by rw [sgEq]; exact hwd) (by rw [sgEq]; exact fours_sound qOk)
    (by
      obtain ⟨⟨ps, hp, hn, _, _⟩, _⟩ := ch
      have pl : Holds (sg4 10 l4) 210 10 (layer 10 6) p6.P p6.R p6.H p6.X := by
        have c := chain
        simp only [chainOk, poolOk, Bool.and_eq_true] at c
        rw [sgEq]; exact tabOk_sound c.1.1 (fun x _ => s x) (fun x hx => (mem_layer.mp hx).1)
      exact asc_of pl (by have := sLen; rw [List.length_reverse] at this; exact this.symm) (layer_asc 10 6))
    ch (by decide) (by decide) tree105 (by rw [sgEq]; exact done) free hc hit len' hleaf
end K10

theorem K11.tree111 : hv 11 15 330 (340+1) 160 A111.front A111.count K11.hP K11.hR K11.hH K11.hX A111.tree
    (next K11.hP K11.hR K11.hH (2^330 * (2^(11-1)-1)) ((340+1)*((heavyList 11).length+1))) 17 111 (2^(11-1)-1) 0 0 1 1 = true := by decide +kernel
namespace K11
theorem load111 (done : ∀ f < A111.count, ∃ tr, chk tr (fld 160 A111.front f) = true) {M : Square} (free : Free M) {a : I} {cs : List I} (hc : cs.Nodup)
    (hit : ∀ j ∈ cs, M a j = true) (len' : cs.length = 11)
    (hleaf : ∀ r c d, c.Perm cs → (a::r).Perm ids → wt 11 (encode M r c) = 111 + d → leaf d (encode M r c) = true → False) :
    (cs.map (deg (tr M))).sum < 111 + 11 := by
  have s : ∀ x, S x < 2^330 := fun x => by rw [← sgEq, ← len]; exact sg4_lt _ _ x
  have ch : Chain (sg4 11 l4) 330 11 (p6::[p5,p4,p3,p2,p1,p0]) 0 := by rw [sgEq]; exact chainOk_sound s _ _ chain
  have six : ∀ x ∈ (layer 11 6).reverse, x < 2^11 := fun x hx => (mem_layer.mp (List.mem_reverse.mp hx)).1
  exact search_cap6 (k := 11) (w := 15) (q := 330) (m := 340) (need := 111) (l4 := l4) (hs := heavyList 11) (h6 := (layer 11 6).reverse) (six := p6) (rest := [p5,p4,p3,p2,p1,p0])
    (fd := fd) (wd := wd) (tx := tx) (st := st) (q4 := q4) (ts := [40,24,16,12,9,7,5,4,3,2]) (leaf := leaf) (tree := A111.tree) (W := 160) (F := A111.front) (cnt := A111.count)
    (P := hP) (R := hR) (H := hH) (X := hX) (P6 := sP) (R6 := sR) (H6 := sH) (X6 := sX) (n6 := p6.n)
    len (by decide) (by decide) rfl (fun T hT => Nat.le_of_ble_eq_true (List.all_eq_true.mp four T hT))
    (by rw [sgEq]; exact tabOk_sound tab (fun x hx => hsig_lt (s x) (heavy_lt hx) (by decide)) (fun x hx => heavy_lt hx))
    (desc_sound _ ord) (fun x hx h => mem_heavy hx h)
    (by rw [sgEq]; exact tabOk_sound sTab (fun x hx => hsig_lt (s x) (six x hx) (by decide)) six)
    sLen (desc_sound _ sOrd) (fun x hx h => List.mem_reverse.mpr (mem_layer.mpr ⟨hx, h⟩))
    (by rw [sgEq]; exact hwd) (by rw [sgEq]; exact fours_sound qOk)
    (by
      obtain ⟨⟨ps, hp, hn, _, _⟩, _⟩ := ch
      have pl : Holds (sg4 11 l4) 330 11 (layer 11 6) p6.P p6.R p6.H p6.X := by
        have c := chain
        simp only [chainOk, poolOk, Bool.and_eq_true] at c
        rw [sgEq]; exact tabOk_sound c.1.1 (fun x _ => s x) (fun x hx => (mem_layer.mp hx).1)
      exact asc_of pl (by have := sLen; rw [List.length_reverse] at this; exact this.symm) (layer_asc 11 6))
    ch (by decide) (by decide) tree111 (by rw [sgEq]; exact done) free hc hit len' hleaf
end K11


theorem col_split {M : Square} {a : I} {r : List I} (pr : (a::r).Perm ids) (o : I) :
    deg (tr M) o = (if M a o then 1 else 0) + (r.filter fun i => M i o).length := by
  have := (pr.filter (fun i => M i o)).length_eq
  show (ids.filter fun i => M i o).length = _
  rw [← this, List.filter_cons]; split <;> simp <;> omega

theorem core10 {M : Square} (free : Free M) {room : Nat} {plan : List Nat} {rs cs os : List I} (lr : rs.length = 17) (nr : rs.Nodup) (hk : cs.length = 10) (nc : (cs ++ os).Nodup)
    (h : C10.lf room plan (encode M rs cs) = true) : (os.map fun o => (rs.filter fun i => M i o).length).sum ≤ os.length * 10 + room :=
  core_sound (k := 10) Rows.nEq Rows.yEq Rows.fullBit Rows.allBit C10.e3 C10.e3' C10.e2 C10.e2' C10.c3 C10.c2 free lr nr hk nc h
theorem core11 {M : Square} (free : Free M) {room : Nat} {plan : List Nat} {rs cs os : List I} (lr : rs.length = 17) (nr : rs.Nodup) (hk : cs.length = 11) (nc : (cs ++ os).Nodup)
    (h : C11.lf room plan (encode M rs cs) = true) : (os.map fun o => (rs.filter fun i => M i o).length).sum ≤ os.length * 10 + room :=
  core_sound (k := 11) Rows.nEq Rows.yEq Rows.fullBit Rows.allBit C11.e3 C11.e3' C11.e2 C11.e2' C11.c3 C11.c2 free lr nr hk nc h

def Done10 : Prop := ∀ f < B105.count, ∃ tr, K10.chk tr (fld 160 B105.front f) = true
def Done11 : Prop := ∀ f < A111.count, ∃ tr, K11.chk tr (fld 160 A111.front f) = true

theorem cap10' (done : Done10) (M : Square) (free : Free M) (hW : weight M = 199) (a : I) (cs : List I) (hc : cs.Nodup)
    (hit : ∀ j ∈ cs, M a j = true) (lc : cs.length = 10) :
    (cs.map (deg (tr M))).sum ≤ 115 ∧ (deg M a ≤ 13 → (cs.map (deg (tr M))).sum ≤ 114) := by
  have key : 115 ≤ (cs.map (deg (tr M))).sum → (cs.map (deg (tr M))).sum = 115 ∧ 14 ≤ deg M a := by
    intro ge
    apply Classical.byContradiction; intro no
    have := K10.load105 done free hc hit lc (by
      intro r c d pc pr wd h
      obtain ⟨d0, h'⟩ := cond_and (show cond (Nat.beq d 0) (C10.lf 0 [2,1,0] (encode M r c)) false = true from h)
      have d0 : d = 0 := Nat.eq_of_beq_eq_true d0
      subst d0
      have nc := pc.symm.nodup hc
      have nr := (List.nodup_cons.mp (pr.symm.nodup distinct)).2
      have lr : r.length = 17 := by have := pr.length_eq; simp [ids] at this; omega
      obtain ⟨os, po, no'⟩ := split_cols nc
      have lo : os.length = 8 := by
        have := po.length_eq; rw [List.length_append, pc.length_eq, lc] at this; simp [ids] at this; omega
      have l := core10 free lr nr (pc.length_eq.trans lc) no' h'
      have t := outside_total pr po (fun j hj => hit j (pc.subset hj))
      have e := load_eq (M := M) pc pr hit
      have e2 : (c.map (deg (tr M))).sum = (cs.map (deg (tr M))).sum := (pc.map _).sum_eq
      rw [lc] at e; rw [pc.length_eq, lc, hW, e2] at t
      rw [lo] at l
      exact no ⟨by omega, by omega⟩)
    omega
  constructor
  · apply Nat.le_of_not_lt; intro gt; have := key (by omega); omega
  · intro hd; apply Nat.le_of_not_lt; intro gt; have := key (by omega); omega

theorem cap11' (done : Done11) (M : Square) (free : Free M) (hW : weight M = 199) (a : I) (hd : deg M a ≤ 13) (cs : List I) (hc : cs.Nodup)
    (hit : ∀ j ∈ cs, M a j = true) (lc : cs.length = 11) (ge : 122 ≤ (cs.map (deg (tr M))).sum) :
    (cs.map (deg (tr M))).sum = 122 ∧ ∃ j, M a j = true ∧ j ∉ cs ∧ 11 ≤ deg (tr M) j := by
  apply Classical.byContradiction; intro no
  have := K11.load111 done free hc hit lc (by
    intro r c d pc pr wd h
    obtain ⟨d1, h'⟩ := cond_and (show cond (Nat.ble d 1) (C11.lf (Nat.sub 6 (Nat.mul 3 d)) [2,1,0] (encode M r c)) false = true from h)
    have d1 : d ≤ 1 := Nat.le_of_ble_eq_true d1
    have nc := pc.symm.nodup hc
    have nr := (List.nodup_cons.mp (pr.symm.nodup distinct)).2
    have lr : r.length = 17 := by have := pr.length_eq; simp [ids] at this; omega
    obtain ⟨os, po, no'⟩ := split_cols nc
    have lo : os.length = 7 := by
      have := po.length_eq; rw [List.length_append, pc.length_eq, lc] at this; simp [ids] at this; omega
    have t := outside_total pr po (fun j hj => hit j (pc.subset hj))
    have e := load_eq (M := M) pc pr hit
    have e2 : (c.map (deg (tr M))).sum = (cs.map (deg (tr M))).sum := (pc.map _).sum_eq
    rw [lc] at e; rw [pc.length_eq, lc, hW, e2] at t
    rcases (by omega : d = 1 ∨ d = 0) with rfl | rfl
    · have l := core11 free lr nr (pc.length_eq.trans lc) no' h'
      rw [lo] at l
      have : (os.map fun o => (r.filter fun i => M i o).length).sum ≤ 7*10 + 3 := l
      omega
    · have low : ∀ o ∈ os, M a o = true → (r.filter fun i => M i o).length ≤ 9 := by
        intro o ho hm
        have cs' := col_split (M := M) pr o
        rw [hm] at cs'
        apply Nat.le_of_not_lt; intro gt
        refine no ⟨by omega, o, hm, ?_, by simp at cs'; omega⟩
        intro m
        exact (List.nodup_append.mp no').2.2 o (pc.symm.subset m) o ho rfl
      have dg : deg M a = 11 + (os.filter (M a)).length := by
        have := (po.filter (M a)).length_eq
        rw [List.filter_append, List.length_append, List.filter_eq_self.mpr (fun j hj => hit j (pc.subset hj)), pc.length_eq, lc] at this
        exact this.symm
      have l := core11 (os := os.filter fun o => !M a o) free lr nr (pc.length_eq.trans lc)
        (no'.sublist (List.Sublist.append (List.Sublist.refl _) List.filter_sublist)) h'
      have l : ((os.filter fun o => !M a o).map fun o => (r.filter fun i => M i o).length).sum ≤ (os.filter fun o => !M a o).length * 10 + 6 := l
      have sp : ∀ l : List I, (∀ o ∈ l, M a o = true → (r.filter fun i => M i o).length ≤ 9) →
          (l.map fun o => (r.filter fun i => M i o).length).sum ≤ ((l.filter fun o => !M a o).map fun o => (r.filter fun i => M i o).length).sum + 9 * (l.filter (M a)).length ∧
          (l.filter fun o => !M a o).length + (l.filter (M a)).length = l.length := by
        intro l
        induction l with
        | nil => intro _; simp
        | cons o l ih =>
          intro hl
          obtain ⟨i1, i2⟩ := ih fun o h => hl o (by simp [h])
          have h0 := hl o (by simp)
          simp only [List.filter_cons, List.map_cons, List.sum_cons, List.length_cons]
          cases m : M a o with
          | true => have h0 := h0 m; simp; omega
          | false => simp; omega
      obtain ⟨s1, s2⟩ := sp os low
      omega)
  omega

def hole199 (d k s c : Nat) : Bool := cond (Nat.ble 12 d) (cond (Nat.ble d 13) (cond (Nat.beq k 12) (cond (Nat.beq s 122) (Nat.ble c 10) false) false) false) false

theorem capped199 (d10 : Done10) (d11 : Done11) (M : Square) (free : Free M) (w : weight M = 199) : CappedH W199.cap hole199 M := by
  constructor
  · intro i c nd hit pos
    have hd := deg_le M i
    have le : c.length ≤ 18 := by
      have := (List.subperm_of_subset nd (fun j _ => allIds j : c ⊆ ids)).length_le
      simpa [ids] using this
    have big : (c.map (deg (tr M))).sum ≤ 18 * c.length := by
      clear hit pos nd le
      induction c with
      | nil => simp
      | cons j c ih => have := deg_le (tr M) j; simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
    have t : ∀ d : Fin 19, ∀ k : Fin 19, 1 ≤ k.val →
        (if k.val ≤ 8 then cap k.val + k.val else if k.val = 9 then 106 else if k.val = 10 then (if d.val ≤ 13 then 114 else 115) else
          if k.val = 11 ∧ d.val ≤ 13 then (if d.val ≤ 11 then 121 else 122) else 18 * k.val) ≤ entry W199.cap d.val k.val := by decide +kernel
    refine Nat.le_trans ?_ (t ⟨deg M i, by omega⟩ ⟨c.length, by omega⟩ pos)
    show _ ≤ (if c.length ≤ 8 then cap c.length + c.length else if c.length = 9 then 106 else if c.length = 10 then (if deg M i ≤ 13 then 114 else 115) else
          if c.length = 11 ∧ deg M i ≤ 13 then (if deg M i ≤ 11 then 121 else 122) else 18 * c.length)
    split
    · exact smallBound M free i c nd hit (by assumption)
    split
    · exact Quad.width9 M free i c nd hit (by assumption)
    split
    · rename_i h
      have := cap10' d10 M free w i c nd hit h
      split
      · exact this.2 (by assumption)
      · exact this.1
    split
    · rename_i h
      have := cap11' d11 M free w i h.2 c nd hit h.1
      split
      · apply Nat.le_of_not_lt; intro gt
        obtain ⟨_, j, hj, nj, _⟩ := this (by omega)
        have := (List.subperm_of_subset (List.nodup_cons.mpr ⟨nj, nd⟩) (fun x hx => List.mem_filter.mpr ⟨allIds x, by
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hj
          · exact hit x hx⟩ : j::c ⊆ ids.filter (M i))).length_le
        have : c.length + 1 ≤ deg M i := by show _ ≤ (ids.filter (M i)).length; simpa using this
        omega
      · apply Nat.le_of_not_lt; intro gt
        have := (this (by omega)).1; omega
    · exact big
  · intro i c o nd hit mx
    cases e : hole199 (deg M i) (c.length+1) (c.map (deg (tr M))).sum (deg (tr M) o) with
    | false => rfl
    | true =>
      obtain ⟨_, e⟩ := cond_and e
      obtain ⟨h2, e⟩ := cond_and e
      obtain ⟨h3, e⟩ := cond_and e
      obtain ⟨h4, h5⟩ := cond_and e
      have h2 : deg M i ≤ 13 := Nat.le_of_ble_eq_true h2
      have h3 : c.length + 1 = 12 := Nat.eq_of_beq_eq_true h3
      have h4 : (c.map (deg (tr M))).sum = 122 := Nat.eq_of_beq_eq_true h4
      have h5 : deg (tr M) o ≤ 10 := Nat.le_of_ble_eq_true h5
      obtain ⟨_, j, hj, nj, d⟩ := cap11' d11 M free w i h2 c (List.nodup_cons.mp nd).2 (fun j hj => hit j (by simp [hj])) (by omega) (by omega)
      have := mx j hj nj; omega
#print axioms capped199
end Karp
