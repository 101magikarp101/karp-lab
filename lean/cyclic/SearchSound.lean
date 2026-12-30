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
  have distrib (x y z : BitVec 64) :
      (x ||| y) &&& z = (x &&& z) ||| (y &&& z) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, Bool.and_or_distrib_right]
  simp only [distrib, BitVec.or_eq_zero_iff]
  grind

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

variable {pool : List Item} {x y k : Nat}

/-- All unused target marks have entries with the current distance masks. -/
def Available (n : Nat) (prev target : List Nat) (pool : List Item) : Prop :=
  ∀ y ∈ target, encode n prev y ∈ pool

theorem encode_ne (ne : y ≠ x) : encode n prev y ≠ encode n prev x :=
  fun eq => ne (congrArg Item.mark eq)

theorem Available.length_le (haveMarks : Available n prev target pool)
    (nd : target.Nodup) : target.length ≤ pool.length := by
  induction target generalizing pool with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh, nd⟩ := List.nodup_cons.mp nd
    have hx := haveMarks x (by simp)
    have tail : Available n prev xs (pool.erase (encode n prev x)) := by
      intro y hy
      have ne : y ≠ x := fun eq => fresh (eq ▸ hy)
      exact (List.mem_erase_of_ne (encode_ne ne)).mpr (haveMarks y (by simp [hy]))
    have le := ih tail nd
    rw [List.length_erase_of_mem hx] at le
    have pos : 0 < pool.length := List.length_pos_of_mem hx
    rw [List.length_cons]
    omega

theorem mem_trim (hy : encode n prev y ∈ pool)
    (valid : legal n ban prev (taken n (x :: prev)) (encode n prev x) (encode n prev y) = true) :
    encode n (x :: prev) y ∈ trim n ban prev (taken n (x :: prev)) (encode n prev x) pool := by
  induction pool with
  | nil => simp at hy
  | cons a as ih =>
    rcases List.mem_cons.mp hy with eq | h
    · subst a
      rw [trim, if_pos valid]
      exact List.mem_cons.mpr (Or.inl rfl)
    · rw [trim]
      split
      · exact List.mem_cons.mpr (Or.inr (ih h))
      · exact ih h

/-- The prefix and residual target are disjoint parts of the original set.
No ordering assumptions are imposed on either part. -/
structure Parts (s prev target : List Nat) : Prop where
  chosen : prev ⊆ s
  todo : target ⊆ s
  unique : target.Nodup
  fresh : ∀ x ∈ target, x ∉ prev

theorem Parts.take (parts : Parts s prev target) (hx : x ∈ target) :
    Parts s (x :: prev) (target.erase x) := by
  refine ⟨List.cons_subset.mpr ⟨parts.todo hx, parts.chosen⟩,
    fun _ h => parts.todo (List.mem_of_mem_erase h), parts.unique.erase x, ?_⟩
  intro y hy
  have ne : y ≠ x := fun eq => parts.unique.not_mem_erase (eq ▸ hy)
  simp [ne, parts.fresh y (List.mem_of_mem_erase hy)]

theorem Safe.trim_ok (ok : Safe n ban s) (parts : Parts s prev target)
    (hx : x ∈ target) (avail : Available n prev (target.erase x) pool) :
    Available n (x :: prev) (target.erase x)
      (trim n ban prev (taken n (x :: prev)) (encode n prev x) pool) := by
  intro y hy
  have mem := List.mem_of_mem_erase hy
  have ne : x ≠ y := fun eq => parts.unique.not_mem_erase (eq.symm ▸ hy)
  exact mem_trim (avail y hy) (ok.legal_pair parts.chosen (parts.todo hx)
    (parts.todo mem) (parts.fresh x hx) (parts.fresh y mem) ne)

/-- Scan to the first entry that belongs to the target. The suffix after
that entry still contains every other target mark. -/
theorem Available.choose_ok (avail : Available n prev target pool)
    (nd : target.Nodup) (size : k + 1 ≤ target.length)
    (f : Item → List Item → Bool)
    (step : ∀ x ∈ target, ∀ rest, Available n prev (target.erase x) rest →
      f (encode n prev x) rest = true) :
    choose k f pool.length pool = true := by
  induction pool with
  | nil =>
    have h := avail.length_le nd
    simp only [List.length_nil] at h
    omega
  | cons a as ih =>
    have left := Nat.lt_of_lt_of_le size (avail.length_le nd)
    rw [choose, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true]
    refine ⟨left, ?_⟩
    by_cases hit : ∃ x ∈ target, encode n prev x = a
    · obtain ⟨x, hx, rfl⟩ := hit
      left
      apply step x hx as
      intro y hy
      have ne : y ≠ x := fun eq => nd.not_mem_erase (eq ▸ hy)
      exact (List.mem_cons.mp (avail y (List.mem_of_mem_erase hy))).resolve_left (encode_ne ne)
    · right
      rw [List.length_cons, Nat.add_sub_cancel]
      apply ih
      intro y hy
      exact (List.mem_cons.mp (avail y hy)).resolve_left fun eq => hit ⟨y, hy, eq⟩

theorem Safe.search_ok (ok : Safe n ban s) (parts : Parts s prev target)
    (avail : Available n prev target pool) (size : k ≤ target.length) :
    search n ban k prev (taken n prev) pool = true := by
  induction k generalizing prev target pool with
  | zero => rfl
  | succ k ih =>
    rw [search]
    apply avail.choose_ok parts.unique size
    intro x hx rest remaining
    rw [Bool.or_eq_true]
    right
    apply ih (parts.take hx) (ok.trim_ok parts hx remaining)
    rw [List.length_erase_of_mem hx]
    omega

theorem Safe.force_ok (ok : Safe n ban s) (parts : Parts s prev target)
    (avail : Available n prev target pool) {req : List Nat}
    (unique : req.Nodup) (inside : req ⊆ target) (size : k + req.length ≤ target.length) :
    force n ban k req prev pool = true := by
  induction req generalizing prev target pool with
  | nil => exact ok.search_ok parts avail size
  | cons x xs ih =>
    obtain ⟨hx, sub⟩ := List.cons_subset.mp inside
    obtain ⟨fresh, nd⟩ := List.nodup_cons.mp unique
    have remaining : Available n prev (target.erase x) (pool.erase (encode n prev x)) := by
      intro y hy
      have ne : y ≠ x := fun eq => parts.unique.not_mem_erase (eq ▸ hy)
      exact (List.mem_erase_of_ne (encode_ne ne)).mpr (avail y (List.mem_of_mem_erase hy))
    rw [force, Bool.and_eq_true]
    refine ⟨decide_eq_true (avail x hx), ?_⟩
    apply ih (parts.take hx) (ok.trim_ok parts hx remaining) nd
    · intro y hy
      have ne : y ≠ x := fun eq => fresh (eq ▸ hy)
      exact (List.mem_erase_of_ne ne).mpr (sub hy)
    · rw [List.length_erase_of_mem hx]
      rw [List.length_cons] at size
      omega

/-- A negative answer rules out every safe target of at least k marks
in the domain that contains the required marks. -/
theorem Safe.run_ok (ok : Safe n ban s) {req domain : List Nat}
    (nd : s.Nodup) (allowed : s ⊆ domain) (size : k ≤ s.length)
    (unique : req.Nodup) (inside : req ⊆ s) (short : req.length ≤ k) :
    run n k ban req domain = true := by
  have parts : Parts s [] s := ⟨by simp, by simp, nd, by simp⟩
  apply ok.force_ok parts _ unique inside (by omega)
  intro y hy
  exact List.mem_map.mpr ⟨y, allowed hy, rfl⟩

end Cyclic.Search
