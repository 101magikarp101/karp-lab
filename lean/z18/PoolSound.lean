import Pool
import ExtendSound
namespace Z18Eq196.RectSearch
open Rect

private theorem tabBit (p : Nat → Bool) (m : Nat) (hm : m < 2048) (h : p m = true) :
    (tab p).testBit m = true := by
  have aux (l : List Nat) (hl : m ∈ l) :
      (l.foldr (fun t acc => if p t then acc ||| (1 <<< t) else acc) (0 : Nat)).testBit m = true := by
    induction l with
    | nil => simp at hl
    | cons t ts ih =>
      rw [List.foldr_cons]
      rcases List.mem_cons.mp hl with rfl|e
      · simp [h,Nat.testBit_or,Nat.testBit_shiftLeft]
      · split <;> simp [Nat.testBit_or,ih e]
  exact aux _ (List.mem_range.mpr hm)

private theorem tabGet (p : Nat → Nat → Bool) (n j m : Nat)
    (hj : j < n) (hm : m < 2048) (h : p j m = true) :
    (((List.range n).map fun t => tab (p t)).toArray.getD j 0).testBit m = true := by
  simpa [Array.getD,hj] using tabBit (p j) m hm h

private theorem visits (f : Nat → Bool) (fuel s m : Nat)
    (pass : foreachMask f fuel s = true) (bit : s.testBit m = true) : f m = true := by
  induction fuel generalizing s with
  | zero =>
    simp [foreachMask] at pass
    simp [pass] at bit
  | succ n ih =>
    have sn : s ≠ 0 := by intro e; simp [e] at bit
    simp only [foreachMask, beq_eq_false_iff_ne.mpr sn, Bool.false_eq_true,
      ↓reduceIte, Bool.and_eq_true] at pass
    have le := (Nat.le_log2 sn).mpr (Nat.ge_two_pow_of_testBit bit)
    by_cases eq : m = s.log2
    · exact eq.symm ▸ pass.1
    apply ih _ pass.2
    rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_mod_two_pow]
    simp [bit,show m < s.log2 by omega]

private theorem scheduled (n : Nat) (f : Nat → Bool) (s m : Nat)
    (pass : schedule n f s = true) (bit : s.testBit m = true) : f m = true := by
  have eq (fuel b : Nat) : parallelMasks f fuel b = foreachMask f fuel b := by
    induction fuel generalizing b with
    | zero => rfl
    | succ n ih =>
      rw [parallelMasks,foreachMask]
      split
      · rfl
      dsimp only
      rw [ih,Bool.and_comm]; rfl
  unfold schedule at pass
  simp only [eq,ite_self] at pass
  exact visits f _ _ _ pass bit

private theorem keep (m p y : Nat) (l : List Nat) (bit : p.testBit y = true)
    (dom : y < 2048) (dm : m < 2048)
    (ok : ∀ x ∈ l, bits 11 (y &&& (x &&& m)) ≤ 3) :
    (shrink m p l).testBit y = true := by
  induction l generalizing p with
  | nil => exact bit
  | cons x xs ih =>
    rw [shrink]
    apply ih _ _ (fun z hz => ok z (by simp [hz]))
    split
    · exact bit
    rw [Nat.testBit_and, bit, Bool.true_and]
    have lt : x &&& m < 2048 := Nat.lt_of_le_of_lt Nat.and_le_right dm
    exact tabGet (fun t y => thin32 ((y &&& t).toUInt32)) 2048 _ _ lt dom
      (thin32_bits (k:=11) (by decide) (Nat.lt_of_le_of_lt Nat.and_le_left dom) (ok x (by simp)))


private theorem visitSound (start s n : Nat) (ms pre : List Nat) (need hi lo : Nat)
    (ties : UInt32) (pool : Nat)
    (all : Form 11 (pre ++ ms))
    (order : ∀ x ∈ ms, bits 11 x ≤ hi ∧ (bits 11 x = hi → lo ≤ x))
    (limit : ties.toNat < 1024)
    (align : ∀ j, j+1 < 11 → ties.toNat.testBit j = true → cols j ms = true)
    (live : ∀ y ∈ ms, pool.testBit y = true)
    (u : Uncut (pruned start) (pre ++ ms))
    (hs : ∀ a b : List Nat, a ++ b = pre ++ ms → skip s n b.length a.reverse = false)
    (pass : tree start s n ms.length need hi lo ties pre.reverse pool = true) :
    (ms.map (bits 11)).sum < need := by
  induction ms generalizing pre need hi lo ties pool with
  | nil =>
    have nc := u pre [] rfl
    simp only [pruned, Bool.or_eq_false_iff, List.length_nil] at nc
    simp only [List.length_nil, tree,nc.1,Bool.or_false,decide_eq_true_eq] at pass
    exact pass
  | cons m rest ih =>
    have nc := u pre (m::rest) rfl
    have keepShard := hs pre (m::rest) rfl
    rw [List.length_cons] at keepShard
    rw [List.length_cons] at nc
    have dm : m < 2048 := all.domain m (by simp)
    have dom (y : Nat) (h : y ∈ rest) : y < 2^11 := all.domain y (by simp [h])
    let d := bits 11 m
    have ord := List.pairwise_cons.mp (List.pairwise_append.mp all.sorted).2.1
    have ord' (y : Nat) (h : y ∈ rest) := key_le_unpack (k:=11) dm (dom y h) (ord.1 y h)
    have ub := maxBitsSum 11 d rest (fun y h => (ord' y h).1)
    by_cases low : d * (rest.length + 1) < need
    · simp only [List.map_cons,List.sum_cons]; rw [Nat.mul_add,Nat.mul_one] at low; omega
    simp only [List.length_cons, tree,nc,keepShard, Bool.false_or,ite_self,Bool.false_eq_true,↓reduceIte] at pass
    have t := allDown_true pass d (order m (by simp)).1
    simp only [low,↓reduceIte] at t
    obtain ⟨ha,lt,al⟩ := aligned32_of_cols (k:=11) (by decide) (m:=m) dm limit align
    have w : (byWeight.getD d 0).testBit m = true :=
      tabGet (fun d m => (pop32 m.toUInt32).toNat == d) 12 d m
        (Nat.lt_succ_of_le (bits_le 11 m)) dm (beq_iff_eq.mpr (pop32_bits (by decide) dm))
    have a : (byTie.getD ties.toNat 0).testBit m = true :=
      tabGet (fun j m => aligned32 j.toUInt32 m.toUInt32) 1024 _ m limit dm (by simpa using ha)
    have step := scheduled _ _ _ m t (by
      have mb := live m (by simp)
      have lb (eq : d = hi) : (atLeast.getD lo 0).testBit m = true := by
        have le := (order m (by simp)).2 eq
        exact tabGet (fun j m => decide (j ≤ m)) 2048 lo m (by omega) dm (decide_eq_true le)
      split
      · rename_i h
        have e : d = hi := by simpa using (Bool.and_eq_true _ _ |>.mp h).1
        simp only [Nat.testBit_and,lb e,w,Bool.and_true]
        split <;> simp only [Nat.testBit_and,mb,a,Bool.and_true]
      · simp only [Nat.testBit_and,w,Bool.and_true]
        split <;> simp only [Nat.testBit_and,mb,a,Bool.and_true])
    have next : ∀ y ∈ rest, (shrink m pool pre.reverse).testBit y = true := by
      intro y hy
      apply keep m pool y _ (live y (by simp [hy])) (dom y hy) dm
      intro x hx
      obtain ⟨l,r,eq⟩ := List.mem_iff_append.mp (List.mem_reverse.mp hx)
      obtain ⟨s,v,eq2⟩ := List.mem_iff_append.mp hy
      rw [Nat.and_comm y]
      apply all.safe x m y
      rw [eq,eq2]
      have h1 : [x].Sublist (l ++ x :: r) :=
        (List.nil_sublist l).append (List.Sublist.cons₂ x (List.nil_sublist r))
      have h2 : [y].Sublist (s ++ y :: v) :=
        (List.nil_sublist s).append (List.Sublist.cons₂ y (List.nil_sublist v))
      exact h1.append (h2.cons₂ m)
    have recstep := ih (pre ++ [m]) (need-d) d m _ _ (by simpa using all)
      (fun y hy => ⟨(ord' y hy).1,(ord' y hy).2⟩) lt al next
      (by simpa using u) (by simpa using hs) (by simpa using step)
    rw [List.map_cons,List.sum_cons]
    omega


theorem pooled_sound {d : Nat} (pass : pooled d = true)
    {ms : List Nat} (form : Form 11 ms) (len : ms.length = 17)
    (u : Uncut (pruned d) ms) : (ms.map (bits 11)).sum < 110 := by
  apply visitSound d 0 1 ms [] 110 11 0 (initTies 11) ((1 <<< 2048)-1) form
    (fun m _ => ⟨bits_le _ _,fun _ => Nat.zero_le _⟩) (by decide)
    (fun j hj _ => form.aligned j hj) _ u (by simp [skip]) (by rw [len]; exact pass)
  intro m hm
  have lt : m < 2048 := form.domain m hm
  rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow_sub_one]
  exact decide_eq_true lt


theorem shards_sound {d n : Nat} (hn : 0 < n)
    (pass : ∀ s < n, shard d s n = true)
    {ms : List Nat} (form : Form 11 ms) (len : ms.length = 17)
    (u : Uncut (pruned d) ms) : (ms.map (bits 11)).sum < 110 := by
  let s := bucket n (ms.take 6).reverse
  have lt : s < n := Nat.mod_lt _ hn
  apply visitSound d s n ms [] 110 11 0 (initTies 11) ((1 <<< 2048)-1) form
    (fun m _ => ⟨bits_le _ _,fun _ => Nat.zero_le _⟩) (by decide)
    (fun j hj _ => form.aligned j hj) _ u _ (by rw [len]; exact pass s lt)
  · intro m hm
    have bound : m < 2048 := form.domain m hm
    rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow_sub_one]
    exact decide_eq_true bound
  · intro a b e
    simp only [List.nil_append] at e
    by_cases h : b.length = 11
    · have := congrArg List.length e
      rw [List.length_append,len] at this
      have t : ms.take 6 = a := by
        rw [← e,show 6 = a.length by omega,List.take_left]
      simp [skip,s,t]
    · simp [skip,h]
end Z18Eq196.RectSearch
