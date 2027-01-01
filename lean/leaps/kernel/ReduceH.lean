import Reduce
/-!
The degree reduction with one more rule. Besides the caps on loads, `hole` can forbid a
degree for the next line, given the load of the lines before it.
-/
namespace Karp
open Z18 Z18Eq196

/-- Degrees are chosen in decreasing order: `r` more, each at most `c`, `s` and `v` so far.
`hole k s c`: the `k`-th line cannot have degree `c` when those before it have load `s`. -/
def scanH (g mn cap : List Nat) (hole : Nat → Nat → Nat → Bool) (goal d : Nat) : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _ => false
  | f+1, c, r, s, v =>
    cond (Nat.blt goal (Nat.add v (Nat.mul r (mn.getD c 0)))) true
    (match r with
    | 0 => false
    | r'+1 =>
      cond (cond (cond (Nat.blt (cap.getD (Nat.sub d r') 0) (Nat.add s c)) true (hole (Nat.sub d r') s c)) true
          (scanH g mn cap hole goal d f c r' (Nat.add s c) (Nat.add v (g.getD c 0))))
        (match c with
        | 0 => true
        | c'+1 => scanH g mn cap hole goal d f c' (r'+1) s v) false)

theorem scanH_sound {g mn cap : List Nat} {hole : Nat → Nat → Nat → Bool} {goal d : Nat}
    (hmn : ∀ c ≤ 18, ∀ c' ≤ c, mn.getD c 0 ≤ g.getD c' 0) :
    ∀ f c r s v, c ≤ 18 → r ≤ d → scanH g mn cap hole goal d f c r s v = true →
    ∀ ys : List Nat, ys.length = r → ys.Pairwise (fun a b => b ≤ a) → (∀ y ∈ ys, y ≤ c) →
      (∀ k, 1 ≤ k → k ≤ r → s + (ys.take k).sum ≤ cap.getD (d - r + k) 0) →
      (∀ k, k < r → hole (d - r + k + 1) (s + (ys.take k).sum) (ys.getD k 0) = false) →
      goal < v + (ys.map (fun y => g.getD y 0)).sum := by
  intro f
  induction f with
  | zero => intro c r s v _ _ h; simp [scanH] at h
  | succ f ih =>
    intro c r s v hc hr h ys len sorted le caps holes
    have low : ys.length * mn.getD c 0 ≤ (ys.map (fun y => g.getD y 0)).sum := by
      clear len sorted caps holes h
      induction ys with
      | nil => simp
      | cons y ys ih =>
        have a := ih (fun z hz => le z (by simp [hz]))
        have b := hmn c hc y (le y (by simp))
        simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.succ_mul]; omega
    rw [scanH.eq_def] at h; simp only at h
    cases e : Nat.blt goal (Nat.add v (Nat.mul r (mn.getD c 0))) with
    | true =>
      have e : goal + 1 ≤ v + r * mn.getD c 0 := Nat.le_of_ble_eq_true e
      rw [len] at low; omega
    | false =>
      rw [e, cond_false] at h
      cases r with
      | zero => simp at h
      | succ r =>
        try simp only at h
        cases e1 : cond (cond (Nat.blt (cap.getD (Nat.sub d r) 0) (Nat.add s c)) true (hole (Nat.sub d r) s c)) true
          (scanH g mn cap hole goal d f c r (Nat.add s c) (Nat.add v (g.getD c 0))) with
        | false => rw [e1] at h; simp at h
        | true =>
          rw [e1, cond_true] at h
          cases ys with
          | nil => simp at len
          | cons y ys =>
            simp only [List.length_cons, Nat.add_right_cancel_iff] at len
            have sy := List.pairwise_cons.mp sorted
            by_cases eq : y = c
            · subst y
              have c1 := caps 1 (by omega) (by omega)
              have i1 : d - (r+1) + 1 = d - r := by omega
              rw [i1] at c1
              simp at c1
              cases e2 : Nat.blt (cap.getD (Nat.sub d r) 0) (Nat.add s c) with
              | true =>
                have e2 : cap.getD (d - r) 0 + 1 ≤ s + c := Nat.le_of_ble_eq_true e2
                simp at e2; omega
              | false =>
                have c0 := holes 0 (by omega)
                simp only [List.take_zero, List.sum_nil, Nat.add_zero, List.getD_cons_zero, show d - (r+1) + 0 + 1 = d - r by omega] at c0
                have c0 : hole (Nat.sub d r) s c = false := c0
                rw [e2, Bool.cond_false, c0, Bool.cond_false] at e1
                have := ih c r (s+c) (v + g.getD c 0) hc (by omega) e1 ys len sy.2
                  (fun z hz => sy.1 z hz) (by
                    intro k k1 k2
                    have := caps (k+1) (by omega) (by omega)
                    rw [show d - (r+1) + (k+1) = d - r + k by omega] at this
                    simp only [List.take_succ_cons, List.sum_cons] at this
                    omega) (by
                    intro k k1
                    have := holes (k+1) (by omega)
                    simp only [List.take_succ_cons, List.sum_cons, List.getD_cons_succ] at this
                    rw [show d - r + k + 1 = d - (r+1) + (k+1) + 1 by omega, Nat.add_assoc s c]; exact this)
                simp only [List.map_cons, List.sum_cons]; omega
            · have lt : y < c := by have := le y (by simp); omega
              cases c with
              | zero => omega
              | succ c =>
                exact ih c (r+1) s v (by omega) hr h (y::ys) (by simp [len]) sorted (by
                  intro z hz
                  rcases List.mem_cons.mp hz with rfl | hz
                  · omega
                  · have := sy.1 z hz; omega) caps holes

/-- Caps on every set of crossing lines, by degree of the line and size of the set. -/
def CappedH (cap : List (List Nat)) (hole : Nat → Nat → Nat → Nat → Bool) (M : Square) : Prop :=
  (∀ (i : I) (c : List I), c.Nodup → (∀ j ∈ c, M i j = true) → 1 ≤ c.length →
    (c.map (deg (tr M))).sum ≤ entry cap (deg M i) c.length) ∧
  ∀ (i : I) (c : List I) (o : I), (o::c).Nodup → (∀ j ∈ o::c, M i j = true) → (∀ j, M i j = true → j ∉ c → deg (tr M) j ≤ deg (tr M) o) →
    hole (deg M i) (c.length+1) (c.map (deg (tr M))).sum (deg (tr M) o) = false

theorem line_gtH {g mn cap : List (List Nat)} {hole : Nat → Nat → Nat → Nat → Bool} {off m W : Nat}
    (hmn : ∀ d ≤ 18, ∀ c ≤ 18, ∀ c' ≤ c, entry mn d c ≤ entry g d c')
    (run : ∀ d ≤ 18, scanH (g.getD d []) (mn.getD d []) (cap.getD d []) (hole d) ((off+18*m)*d) d 40 18 d 0 (m*W) = true)
    {M : Square} (h : CappedH cap hole M) (i : I) : (off+18*m) * deg M i < m*W + line g M i := by
  let le : I → I → Bool := fun a b => decide (deg (tr M) b ≤ deg (tr M) a)
  let cs := (ids.filter (M i)).mergeSort le
  have p : cs.Perm (ids.filter (M i)) := List.mergeSort_perm _ _
  have sorted : cs.Pairwise (fun a b => deg (tr M) b ≤ deg (tr M) a) := by
    have := List.pairwise_mergeSort (le := le) (by intro a b c; simp only [le, decide_eq_true_eq]; omega)
      (by intro a b; simp only [le, Bool.or_eq_true, decide_eq_true_eq]; omega) (ids.filter (M i))
    exact this.imp (by intro a b h; simpa [le] using h)
  have nd : cs.Nodup := p.symm.nodup (distinct.sublist List.filter_sublist)
  have hit : ∀ j ∈ cs, M i j = true := fun j hj => (List.mem_filter.mp (p.mem_iff.mp hj)).2
  have len : cs.length = deg M i := p.length_eq
  have := scanH_sound (hmn _ (deg_le M i)) 40 18 (deg M i) 0 (m*W) (by omega) (Nat.le_refl _) (run _ (deg_le M i))
    (cs.map (deg (tr M))) (by simp [len]) (List.pairwise_map.mpr sorted)
    (by intro y hy; obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy; exact deg_le _ _)
    (by
      intro k k1 k2
      have l : (cs.take k).length = k := by rw [List.length_take]; omega
      have := h.1 i (cs.take k) (nd.sublist (List.take_sublist _ _)) (fun j hj => hit j (List.mem_of_mem_take hj)) (by omega)
      rw [l] at this
      rw [← List.map_take, Nat.zero_add, Nat.sub_self, Nat.zero_add]; exact this)
    (by
      intro k k1
      have kl : k < cs.length := by omega
      have l : (cs.take k).length = k := by rw [List.length_take]; omega
      have sub : (cs.take k ++ [cs[k]]).Sublist cs := by
        rw [← List.take_succ_eq_append_getElem kl]; exact List.take_sublist _ _
      have pm : (cs[k] :: cs.take k).Perm (cs.take k ++ [cs[k]]) := (List.perm_append_singleton _ _).symm
      have := h.2 i (cs.take k) cs[k] (pm.symm.nodup (nd.sublist sub)) (fun j hj => hit j (sub.subset (pm.mem_iff.mp hj))) (by
        intro j hj no
        have mj : j ∈ cs := p.mem_iff.mpr (List.mem_filter.mpr ⟨allIds j, hj⟩)
        obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem mj
        have le : k ≤ t := by
          apply Nat.le_of_not_lt; intro lt
          exact no (by rw [List.mem_take_iff_getElem]; exact ⟨t, by omega, rfl⟩)
        rcases Nat.lt_or_ge k t with lt | ge
        · exact (List.pairwise_iff_getElem.mp sorted) k t kl ht lt
        · have : t = k := by omega
          subst this; exact Nat.le_refl _)
      rw [l] at this
      rw [Nat.sub_self, Nat.zero_add, Nat.zero_add, ← List.map_take]
      simpa [List.getD_eq_getElem?_getD, kl] using this)
  have e : line g M i = ((cs.map (deg (tr M))).map fun y => (g.getD (deg M i) []).getD y 0).sum := by
    rw [List.map_map]; exact (permSum (p.map _)).symm
  rw [e]; exact this

theorem reduceH {g mn cap : List (List Nat)} {hole : Nat → Nat → Nat → Nat → Bool} {off m W : Nat}
    (anti : ∀ d ≤ 18, ∀ c ≤ 18, entry g d c + entry g c d = 2*off)
    (hmn : ∀ d ≤ 18, ∀ c ≤ 18, ∀ c' ≤ c, entry mn d c ≤ entry g d c')
    (run : ∀ d ≤ 18, scanH (g.getD d []) (mn.getD d []) (cap.getD d []) (hole d) ((off+18*m)*d) d 40 18 d 0 (m*W) = true)
    (M : Square) (w : weight M = W) (h : CappedH cap hole M) (ht : CappedH cap hole (tr M)) : False := by
  have aux (N : Square) (hN : CappedH cap hole N) (l : List I) :
      (off+18*m) * (l.map (deg N)).sum + l.length ≤ l.length * (m*W) + (l.map (line g N)).sum := by
    induction l with
    | nil => simp
    | cons i l ih =>
      have := line_gtH hmn run hN i
      have e := Nat.succ_mul l.length (m*W)
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add]; simp only [Nat.succ_eq_add_one] at e; omega
  have a := aux M h ids
  have b := aux (tr M) ht ids
  have t := total g off anti M
  have wt := transposeWeight M
  change (ids.map (deg (tr M))).sum = weight M at wt
  change (off+18*m) * weight M + _ ≤ _ at a
  rw [wt] at b
  have n : ids.length = 18 := by simp [ids]
  rw [n] at a b
  rw [w] at a b t
  have e1 : (off + 18*m) * W = off*W + 18*(m*W) := by rw [Nat.add_mul, Nat.mul_assoc]
  have e2 : W * (2*off) = 2*(off*W) := by rw [Nat.mul_left_comm, Nat.mul_comm W]
  rw [e1] at a b; rw [e2] at t; omega

#print axioms reduceH
end Karp
