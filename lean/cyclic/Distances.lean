import Cyclic
import SearchSound

/-!
# From equal sums to disjoint distance masks

A collision between circular distances gives equal directed differences
after possibly reversing one pair. Rearranging gives a sum equality,
so the unordered pairs must agree in a Sidon set.
-/

namespace Cyclic.Search

variable {n a b c d i j : Nat} {s : List Nat}

private theorem separate_bits (hi : i < 64) (hj : j < 64) (ne : i ≠ j) :
    (((1 : UInt64) <<< i.toUInt64) &&& ((1 : UInt64) <<< j.toUInt64)) = 0 := by
  apply UInt64.eq_iff_toBitVec_eq.mpr
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp [Nat.toUInt64, UInt64.toBitVec_ofNat']
  omega

theorem same_flag (hi : i < 128) (hj : j < 128)
    (hit : hits (flag i) (flag j) = true) : i = j := by
  by_cases eq : i = j
  · exact eq
  by_cases il : i < 64
  · by_cases jl : j < 64
    · simp [flag, hits, il, jl, separate_bits il jl eq] at hit
    · simp [flag, hits, il, jl] at hit
  · by_cases jl : j < 64
    · simp [flag, hits, il, jl] at hit
    · have diff := separate_bits (i := i - 64) (j := j - 64)
        (by omega) (by omega) (by omega)
      simp [flag, hits, il, jl, diff] at hit

theorem distance_small (hn : n < 256) : distance n a b < 128 := by
  simp only [distance]
  omega

private theorem mod_eq (h : a = b ∨ a = b + n ∨ b = a + n) : a % n = b % n := by
  rcases h with eq | eq | eq
  · rw [eq]
  · rw [eq, Nat.add_mod_right]
  · rw [eq, Nat.add_mod_right]

theorem sum_collision (ha : a < n) (hb : b < n) (hc : c < n) (hd : d < n)
    (same : distance n a b = distance n c d) :
    (a + d) % n = (b + c) % n ∨ (a + c) % n = (b + d) % n := by
  simp only [distance] at same
  by_cases h : a + d = b + c ∨ a + d = b + c + n ∨ b + c = a + d + n
  · exact Or.inl (mod_eq h)
  · right
    apply mod_eq
    split at same <;> split at same <;> omega

/-- The statement of `Sidon` requests sorted summands. Here they may
appear in either order. -/
theorem unordered (sid : Sidon n s) (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (hd : d ∈ s)
    (eq : (a + b) % n = (c + d) % n) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  rcases Nat.le_total a b with ab | ba <;> rcases Nat.le_total c d with cd | dc
  · exact Or.inl (sid a ha b hb ab c hc d hd cd eq)
  · rw [Nat.add_comm c d] at eq
    exact Or.inr (sid a ha b hb ab d hd c hc dc eq)
  · rw [Nat.add_comm a b] at eq
    exact Or.inr (And.symm (sid b hb a ha ba c hc d hd cd eq))
  · rw [Nat.add_comm a b, Nat.add_comm c d] at eq
    exact Or.inl (And.symm (sid b hb a ha ba d hd c hc dc eq))

theorem safe_of_sidon {ban : Bans} (hn : n < 256) (small : ∀ x ∈ s, x < n)
    (sid : Sidon n s)
    (permit : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, forbidden ban [z] x y = false) :
    Safe n ban s := by
  refine ⟨?_, permit⟩
  intro a ha b hb c hc d hd ne hit
  have same := same_flag (distance_small hn) (distance_small hn) hit
  rcases sum_collision (small a ha) (small b hb) (small c hc) (small d hd) same with eq | eq
  · obtain ⟨ac, db⟩ := (unordered sid ha hd hb hc eq).resolve_left (fun p => ne p.1)
    exact Or.inl ⟨ac, db.symm⟩
  · obtain ⟨ad, cb⟩ := (unordered sid ha hc hb hd eq).resolve_left (fun p => ne p.1)
    exact Or.inr ⟨ad, cb.symm⟩

end Cyclic.Search
