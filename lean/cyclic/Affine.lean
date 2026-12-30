import Distances
import Normalize

/-!
# Affine changes of coordinates

An explicit inverse of the scale is enough for normalization. No
primality assumption on the order is needed.
-/

namespace Cyclic.Search

variable {n k a b d u x y : Nat} {s : List Nat}

theorem affine_zero (ha : a < n) (u : Nat) : affine n a u a = 0 := by
  simp [affine, shift, Nat.add_sub_of_le (Nat.le_of_lt ha)]

theorem affine_one (hu : shift n a b * u % n = 1) : affine n a u b = 1 := by
  rw [affine, Nat.mul_comm]
  exact hu

theorem recover (ha : a < n) (unit : d * u % n = 1) (hx : x < n) :
    (d * affine n a u x + a) % n = x := by
  unfold affine
  rw [← Nat.mod_add_mod, Nat.mul_mod_mod, ← Nat.mul_assoc, ← Nat.mod_mul_mod, unit,
    Nat.one_mul, Nat.mod_add_mod, shift, Nat.mod_add_mod, Nat.add_assoc,
    Nat.sub_add_cancel (Nat.le_of_lt ha), Nat.add_mod_right, Nat.mod_eq_of_lt hx]

theorem affine_inj (ha : a < n) (unit : d * u % n = 1) (hx : x < n) (hy : y < n)
    (eq : affine n a u x = affine n a u y) : x = y := by
  calc
    x = (d * affine n a u x + a) % n := (recover ha unit hx).symm
    _ = (d * affine n a u y + a) % n := by rw [eq]
    _ = y := recover ha unit hy

theorem recover_sum (ha : a < n) (unit : d * u % n = 1) (hx : x < n) (hy : y < n) :
    (d * ((affine n a u x + affine n a u y) % n) + (a + a)) % n = (x + y) % n := by
  rw [← Nat.mod_add_mod, Nat.mul_mod_mod, Nat.mod_add_mod, Nat.mul_add,
    Nat.add_add_add_comm, ← Nat.mod_add_mod, ← Nat.add_mod_mod, recover ha unit hx,
    recover ha unit hy]

/-- A proposed counterexample to the size bound. -/
structure Ruler (n k : Nat) (s : List Nat) : Prop where
  unique : s.Nodup
  small : ∀ x ∈ s, x < n
  sidon : Sidon n s
  large : k ≤ s.length

theorem Ruler.map (r : Ruler n k s) (ha : a < n) (unit : d * u % n = 1) :
    Ruler n k (s.map (affine n a u)) := by
  refine ⟨?_, ?_, ?_, by simpa using r.large⟩
  · apply List.pairwise_map.mpr
    exact List.Pairwise.imp_of_mem
      (fun hx hy ne eq => ne (affine_inj ha unit (r.small _ hx) (r.small _ hy) eq)) r.unique
  · intro z hz
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hz
    exact Nat.mod_lt _ (by omega)
  · intro x mx y my xy z mz w mw zw eq
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp mx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp my
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp mz
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp mw
    have back : (x + y) % n = (z + w) % n := by
      rw [← recover_sum ha unit (r.small x hx) (r.small y hy), eq,
        recover_sum ha unit (r.small z hz) (r.small w hw)]
    rcases unordered r.sidon hx hy hz hw back with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact ⟨Nat.le_antisymm xy zw, Nat.le_antisymm zw xy⟩

theorem Ruler.domain (r : Ruler n k s) : s ⊆ List.range n :=
  fun _ hx => List.mem_range.mpr (r.small _ hx)

theorem Ruler.safe (r : Ruler n k s) (hn : n < 256) : Safe n #[] s :=
  safe_of_sidon hn r.small r.sidon (by simp [forbidden])

end Cyclic.Search
