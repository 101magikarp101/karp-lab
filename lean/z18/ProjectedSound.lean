import Projected
import Fast10Sound

namespace Z18Eq196.Fast10Sound
open Fast10

private theorem projectColumn (ms : List Nat) (j : Nat) (hj : j < 10) :
    Pack.column ((project ms).toList.map UInt32.toNat) j = Pack.column ms j := by
  have bit (x : Nat) : ((x % 1024).toUInt32.toNat >>> j) &&& 1 = (x >>> j) &&& 1 := by
    have t : (x % 1024).toUInt32.toNat = x % 1024 := Nat.mod_eq_of_lt (by omega)
    rw [t, show 1024 = 2^10 by decide]
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero => simp; rw [show 1024 = 2^10 by decide,Nat.testBit_mod_two_pow]; simp [hj]
    | succ n => simp [Nat.testBit_and,Nat.testBit_succ]
  induction ms with
  | nil => rfl
  | cons x xs ih =>
    simp only [Pack.column,project,List.toList_toArray,List.map_cons,List.foldr_cons] at *
    rw [bit,ih]

private theorem tripleSub (ms : List Nat) :
    (Pack.rules ((project ms).toList.map UInt32.toNat) 10).three ⊆ (Pack.rules ms 11).three := by
  have e : (List.range 10).map (Pack.column ((project ms).toList.map UInt32.toNat)) =
      (List.range 10).map (Pack.column ms) :=
    List.map_congr_left (fun j hj => projectColumn ms j (List.mem_range.mp hj))
  have p (l : List Nat) (x : Nat) : Pack.pairs l ⊆ Pack.pairs (l ++ [x]) := by
    induction l with
    | nil => simp [Pack.pairs]
    | cons a l ih =>
      intro t ht
      simp only [List.cons_append,Pack.pairs,List.map_append,List.mem_append] at ht ⊢
      exact ht.elim (fun h => .inl (.inl h)) (fun h => .inr (ih h))
  have tr (l : List Nat) (x : Nat) : Pack.triples l ⊆ Pack.triples (l ++ [x]) := by
    induction l with
    | nil => simp [Pack.triples]
    | cons a l ih =>
      intro t ht
      simp only [List.cons_append,Pack.triples,List.mem_append,List.mem_map] at ht ⊢
      rcases ht with ⟨u,hu,rfl⟩|h
      · exact .inl ⟨u,p l x hu,rfl⟩
      · exact .inr (ih h)
  simp only [Pack.rules,e,show List.range 11 = List.range 10 ++ [10] from List.range_succ,
    List.map_append,List.map_cons,List.map_nil]
  exact tr _ _

private theorem complete (ms : List Nat) (len : ms.length = 17)
    (m : Nat) (hm : m < 262144)
    (v : ∀ t ∈ (Pack.rules ms 11).three, Pack.size (m &&& t) ≤ 3)
    (k : Nat) (hk : k ≤ Pack.size m) (lo : 1 ≤ k) (hi : k ≤ 18) :
    m.toUInt32 ∈ (screened ms k).toList := by
  rw [screened,Array.toList_filter,List.mem_filter]
  constructor
  · apply collectRows10_complete _ (by simp [project,len]) _ m hm _ k hk lo hi
    · intro i h
      have lt : i < (project ms).size := by simp [project,len,h]
      rw [show (project ms).getD i 0 = (project ms)[i] from by simp [Array.getD,lt]]
      simp [project,Nat.toUInt32]; omega
    · exact fun t ht => v t (tripleSub ms ht)
  · unfold Pack.valid32
    rw [← Array.all_toList,List.all_eq_true]
    intro t ht
    obtain ⟨x,hx,rfl⟩ := Pack.fastList_sub _ _ ht
    have e : m.toUInt32 &&& x.toUInt32 = (m &&& x).toUInt32 := by
      apply UInt32.eq_of_toBitVec_eq
      simp [Nat.toUInt32,UInt32.toBitVec_and]
    rw [e]
    exact Pack.thin32_correct _ (Nat.lt_of_le_of_lt Nat.and_le_left hm) (v x hx)

theorem leaf11_sound (ms : List Nat) (len : ms.length = 17) (outNeed : Nat)
    (pass : leaf11 ms outNeed = true) {outs : List Nat} (hol : outs.length = 7)
    (hadm : Pack.Admissible (Pack.rules ms 11) outs) :
    (outs.map Pack.size).sum < outNeed := by
  have hhighComp : ∀ m < 262144, (∀ t ∈ (Pack.rules ms 11).three, Pack.size (m &&& t) ≤ 3) →
      10 < Pack.size m → m.toUInt32 ∈ (screened ms 11).toList :=
    fun m hm v hk => complete ms len m hm v 11 hk (by decide) (by decide)
  unfold leaf11 at pass
  dsimp only at pass
  split at pass
  · rename_i hexc
    let r := Pack.rules ms 11
    let two := Pack.fastList r.two
    let high := screened ms 11
    have hexc' : noExcessHigh two 7 (outNeed - 70) high = true := hexc
    let hiOuts := outs.filter fun m => decide (10 < Pack.size m)
    let hiU := hiOuts.map Nat.toUInt32
    have hhiLen : hiU.length ≤ 7 := by
      simp only [hiU, List.length_map]
      exact Nat.le_trans (List.length_filter_le _ _) (by omega)
    have hhiMem : ∀ u ∈ hiU, u ∈ high.toList := by
      intro u hu
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hu
      have ⟨hmOuts, hmGt⟩ := List.mem_filter.mp hm
      obtain ⟨hlt, hval⟩ := hadm.1 m hmOuts
      exact hhighComp m hlt hval (of_decide_eq_true hmGt)
    have hhiPw : hiU.Pairwise (fun u v => two.all (fun t => Fast10.thin32 ((u &&& v) &&& t)) = true) := by
      have hsub : hiOuts.Sublist outs := List.filter_sublist
      have hpwNat : hiOuts.Pairwise (fun a b => ∀ t ∈ r.two, Pack.size (a &&& b &&& t) ≤ 3) :=
        hadm.2.sublist hsub
      refine List.pairwise_map.mpr (hpwNat.imp_of_mem ?_)
      intro a b ha hb hrel
      have haO := hsub.subset ha
      have hbO := hsub.subset hb
      have haLt := (hadm.1 a haO).1
      rw [Array.all_eq_true]
      intro idx hidx
      have hmemT : two[idx]'hidx ∈ two.toList := Array.getElem_mem_toList hidx
      obtain ⟨t0, ht0, heqT⟩ := Pack.fastList_sub r.two (two[idx]'hidx) hmemT
      rw [← heqT, thin32_eq_pack]
      have heq : (a.toUInt32 &&& b.toUInt32) &&& t0.toUInt32 = (a &&& b &&& t0).toUInt32 := by
        apply UInt32.toNat_inj.mp
        apply Nat.eq_of_testBit_eq
        intro k
        simp only [UInt32.toNat_and, Nat.toUInt32, UInt32.toNat_ofNat', Nat.testBit_and, Nat.testBit_mod_two_pow]
        by_cases hk : k < 32 <;> simp [hk]
      rw [heq]
      exact Pack.thin32_correct _ (Nat.lt_of_le_of_lt Nat.and_le_left (Nat.lt_of_le_of_lt Nat.and_le_left haLt)) (hrel t0 ht0)
    have hltExc := noExcessHigh_sound two 7 (outNeed - 70) high hexc' hiU hhiLen hhiMem hhiPw
    have hsumSplit : (outs.map Pack.size).sum ≤ 10 * outs.length + (hiU.map fun u => (Fast10.pop32 u).toNat - 10).sum := by
      have hEqSum : (hiU.map fun u => (Fast10.pop32 u).toNat - 10).sum =
          (hiOuts.map fun m => Pack.size m - 10).sum := by
        simp only [hiU, List.map_map]
        apply congrArg List.sum
        apply List.map_congr_left
        intro m hm
        have hmO := (List.mem_filter.mp hm).1
        have hlt := (hadm.1 m hmO).1
        simp only [Function.comp_def, pop32_eq_pack, Pack.pop32_eq m hlt]
      rw [hEqSum]
      have haux : ∀ l : List Nat, (l.map Pack.size).sum ≤
          10 * l.length + ((l.filter fun m => decide (10 < Pack.size m)).map fun m => Pack.size m - 10).sum := by
        intro l
        induction l with
        | nil => simp
        | cons x xs ih =>
          by_cases hgt : 10 < Pack.size x
          · simp [hgt]; omega
          · simp [hgt]; omega
      exact haux outs
    omega
  · exact Pack.unorderedWithPools (fun m hm v hk =>
      complete ms len m hm v 10 hk (by decide) (by decide)) hhighComp pass hol hadm

end Z18Eq196.Fast10Sound
