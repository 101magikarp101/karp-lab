import Search

/-!
# Completeness of the finite search

The only implication used for a negative result is that every admissible
target can be found. The target is a witness in the proof, never an
input to the program. Its order need not agree with the search order.
-/

namespace Cyclic.Search

/-- Conditions sufficient to keep all the marks of an intended solution. -/
structure Safe (n : Nat) (ban : Bans) (s : List Nat) : Prop where
  separate : ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, ∀ d ∈ s, a ≠ b →
    hits (edge n a b) (edge n c d) = true →
    (a = c ∧ b = d) ∨ (a = d ∧ b = c)
  allowed : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, forbidden ban [z] x y = false

theorem hits_comm (a b : Mask) : hits a b = hits b a := by
  simp only [hits, UInt64.and_comm]

theorem hits_join (a b c : Mask) :
    hits (join a b) c = (hits a c || hits b c) := by
  cases a; cases b; cases c
  apply Bool.eq_iff_iff.mpr
  simp only [hits, join, Bool.or_eq_true, bne_iff_ne, ne_eq, ← UInt64.toBitVec_inj,
    UInt64.toBitVec_and, UInt64.toBitVec_or, UInt64.toBitVec_zero]
  bv_decide

theorem hits_empty (a : Mask) : hits empty a = false := by
  cases a
  simp [hits, empty]

theorem seen_hit {n x : Nat} {prev : List Nat} {m : Mask}
    (h : hits (seen n x prev) m = true) :
    ∃ y ∈ prev, hits (edge n x y) m = true := by
  induction prev with
  | nil => simp [seen, hits_empty] at h
  | cons a as ih =>
    rw [seen, hits_join, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨a, by simp, h⟩
    · obtain ⟨y, hy, hit⟩ := ih h
      exact ⟨y, by simp [hy], hit⟩

theorem taken_hit {n : Nat} {prev : List Nat} {m : Mask}
    (h : hits (taken n prev) m = true) :
    ∃ x ∈ prev, ∃ y ∈ prev, hits (edge n x y) m = true := by
  induction prev with
  | nil => simp [taken, hits_empty] at h
  | cons a as ih =>
    rw [taken, hits_join, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨y, hy, hit⟩ := seen_hit h
      exact ⟨a, by simp, y, by simp [hy], hit⟩
    · obtain ⟨x, hx, y, hy, hit⟩ := ih h
      exact ⟨x, by simp [hx], y, by simp [hy], hit⟩

variable {n : Nat} {ban : Bans} {s prev target : List Nat}

theorem Safe.legal_pair (ok : Safe n ban s) (sub : prev ⊆ s)
    {x y : Nat} (hx : x ∈ s) (hy : y ∈ s)
    (nx : x ∉ prev) (ny : y ∉ prev) (xy : x ≠ y) :
    legal n ban prev (taken n (x :: prev)) (encode n prev x) (encode n prev y) = true := by
  have disjoint : hits (seen n x prev) (seen n y prev) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨a, ha, h⟩ := seen_hit h
    rw [hits_comm] at h
    obtain ⟨b, hb, h⟩ := seen_hit h
    have ne : x ≠ a := fun e => nx (e.symm ▸ ha)
    rw [hits_comm] at h
    rcases ok.separate x hx a (sub ha) y hy b (sub hb) ne h with h | h
    · exact xy h.1
    · exact nx (h.1.symm ▸ hb)
  have fresh : hits (edge n x y) (join (taken n (x :: prev)) (seen n y prev)) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    rw [hits_comm, hits_join, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨a, ha, b, hb, h⟩ := taken_hit h
      have inS : x :: prev ⊆ s := List.cons_subset.mpr ⟨hx, sub⟩
      have absent : y ∉ x :: prev := by simp [Ne.symm xy, ny]
      rw [hits_comm] at h
      rcases ok.separate x hx y hy a (inS ha) b (inS hb) xy h with h | h
      · exact absent (h.2.symm ▸ hb)
      · exact absent (h.2.symm ▸ ha)
    · obtain ⟨a, ha, h⟩ := seen_hit h
      rw [hits_comm] at h
      rcases ok.separate x hx y hy y hy a (sub ha) xy h with h | h
      · exact xy h.1
      · exact nx (h.1.symm ▸ ha)
  have permit : forbidden ban prev x y = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    unfold forbidden at h
    obtain ⟨nonempty, hit⟩ := Bool.and_eq_true _ _ |>.mp h
    obtain ⟨z, hz, bad⟩ := List.any_eq_true.mp hit
    have h := ok.allowed x hx y hy z (sub hz)
    simp [forbidden, nonempty, bad] at h
  simp [legal, encode, disjoint, fresh, permit]

end Cyclic.Search
