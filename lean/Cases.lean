import Affine

/-!
# Splitting the ruler search into smaller cases

Search for a normalized triple of type 3, then for a triple of type
4 in its absence. If both fail, any pair with an invertible difference
can be normalized to 0 and 1. The last case translates one mark to
zero and checks the domain left when no such pair exists.
-/

namespace Cyclic.Search

theorem lookup_table {α : Type} [Inhabited α] {n i : Nat} (h : i < n) (f : Nat → α) :
    (table n f)[i]! = f i := by
  unfold table
  rw [getElem!_pos _ _ (by simpa using h), Array.getElem_ofFn]

def NoType (n k t : Nat) : Prop :=
  ∀ s, Ruler n k s → ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s,
    usable n (scales n) (shift n x y) = true →
    affine n x (scales n)[shift n x y]! z ≠ t

variable {n k t x y z : Nat} {s : List Nat} {four : Bool}

theorem banned_lookup (hx : x < n) (hy : y < n) (hz : z < n) :
    (((bans n four)[x]!)[y]!)[z]! = anyOrder (ordered n (scales n) four) x y z := by
  unfold bans
  simp only [lookup_table hx, lookup_table hy, lookup_table hz]

theorem Ruler.allowed (r : Ruler n k s) (small : n < 256)
    (no3 : NoType n k 3) (no4 : four = true → NoType n k 4) :
    Safe n (bans n four) s := by
  apply safe_of_sidon small r.small r.sidon
  have good : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, ordered n (scales n) four x y z = false := by
    intro x hx y hy z hz
    apply Bool.eq_false_iff.mpr
    simp only [ne_eq, ordered, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
    rintro ⟨unit, eq | ⟨on, eq⟩⟩
    · exact no3 s r x hx y hy z hz unit eq
    · exact no4 on s r x hx y hy z hz unit eq
  intro x hx y hy z hz
  simp only [forbidden, List.any_cons, List.any_nil, Bool.or_false,
    banned_lookup (r.small x hx) (r.small y hy) (r.small z hz), anyOrder,
    good x hx y hy z hz, good x hx z hz y hy, good y hy x hx z hz,
    good y hy z hz x hx, good z hz x hx y hy, good z hz y hy x hx, Bool.and_false]

theorem noType_of_run {ban : Bans} (ht : 1 < t) (hk : 3 ≤ k)
    (allow : ∀ s, Ruler n k s → Safe n ban s)
    (excluded : run n k ban [0, 1, t] (List.range n) = false) : NoType n k t := by
  intro s r x hx y hy z hz unit eq
  let u := (scales n)[shift n x y]!
  have hu : shift n x y * u % n = 1 := beq_iff_eq.mp unit
  have norm := r.map (r.small x hx) hu
  have inside : [0, 1, t] ⊆ s.map (affine n x u) := by
    have zero := List.mem_map_of_mem (f := affine n x u) hx
    have one := List.mem_map_of_mem (f := affine n x u) hy
    have third := List.mem_map_of_mem (f := affine n x u) hz
    rw [affine_zero (r.small x hx)] at zero
    rw [affine_one hu] at one
    change affine n x u z = t at eq
    rw [eq] at third
    simp [List.cons_subset, zero, one, third]
  have yes := (allow _ norm).run_ok norm.unique norm.domain norm.large
    (by simp; omega) inside hk
  rw [excluded] at yes
  contradiction

/-- A pair with a usable difference gives the ordinary normalized search.
If no pair qualifies, translate the first mark to zero. All shifts then
lie in the small residual domain. -/
theorem Ruler.excluded (r : Ruler n k s) (hn : 1 < n) (small : n < 256) (hk : 3 ≤ k)
    (no3 : NoType n k 3) (no4 : NoType n k 4)
    (pair : run n k (bans n true) [0, 1] (List.range n) = false)
    (other : run n k #[] [0] (residual n) = false) : False := by
  by_cases h : ∃ x ∈ s, ∃ y ∈ s, usable n (scales n) (shift n x y) = true
  · obtain ⟨x, hx, y, hy, unit⟩ := h
    let u := (scales n)[shift n x y]!
    have hu : shift n x y * u % n = 1 := beq_iff_eq.mp unit
    have norm := r.map (r.small x hx) hu
    have zero := List.mem_map_of_mem (f := affine n x u) hx
    have one := List.mem_map_of_mem (f := affine n x u) hy
    rw [affine_zero (r.small x hx)] at zero
    rw [affine_one hu] at one
    have inside : [0, 1] ⊆ s.map (affine n x u) := by simp [List.cons_subset, zero, one]
    have yes := (norm.allowed (four := true) small no3 (fun _ => no4)).run_ok
      norm.unique norm.domain norm.large (by decide) inside (by simp; omega)
    rw [pair] at yes
    contradiction
  · have someMark : ∃ x, x ∈ s := by
      have size := r.large
      cases s with
      | nil => simp at size; omega
      | cons x xs => exact ⟨x, by simp⟩
    obtain ⟨x, hx⟩ := someMark
    have hu : 1 * 1 % n = 1 := by rw [Nat.one_mul, Nat.mod_eq_of_lt hn]
    have norm := r.map (r.small x hx) hu
    have zero := List.mem_map_of_mem (f := affine n x 1) hx
    rw [affine_zero (r.small x hx)] at zero
    have inside : [0] ⊆ s.map (affine n x 1) := by simp [List.cons_subset, zero]
    have domain : s.map (affine n x 1) ⊆ residual n := by
      intro d hd
      refine List.mem_filter.mpr ⟨norm.domain hd, ?_⟩
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hd
      have eq : affine n x 1 y = shift n x y := by simp [affine, shift]
      rw [eq, Bool.not_eq_true']
      apply Bool.eq_false_iff.mpr
      exact fun bad => h ⟨x, hx, y, hy, bad⟩
    have yes := (norm.safe small).run_ok norm.unique domain norm.large
      (by decide) inside (by simp; omega)
    rw [other] at yes
    contradiction

/-- Four computed negative results suffice to certify the upper bound.
The argument checks each proposed inverse, so even an incomplete inverse
table can only enlarge the residual search. -/
theorem bound_of_runs (hn : 1 < n) (small : n < 256) (hk : 3 ≤ k)
    (three : run n k #[] [0, 1, 3] (List.range n) = false)
    (fourth : run n k (bans n false) [0, 1, 4] (List.range n) = false)
    (pair : run n k (bans n true) [0, 1] (List.range n) = false)
    (other : run n k #[] [0] (residual n) = false) :
    SizeBound n (k - 1) := by
  have no3 := noType_of_run (by decide) hk (fun _ r => r.safe small) three
  have no4 := noType_of_run (by decide) hk
    (fun _ r => r.allowed small no3 (by simp)) fourth
  intro s nd valid sid
  by_cases h : k ≤ s.length
  · exact False.elim ((Ruler.mk nd valid sid h).excluded hn small hk no3 no4 pair other)
  · omega

end Cyclic.Search
