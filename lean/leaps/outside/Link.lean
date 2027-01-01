import Hit
/-! Exclude a core from the 4 by 4 condition. `R r` is the set of core columns
of row `r`, and `ys` are the outside columns as row sets. -/
namespace Karp196.Cover

def distinct (q : Four) : Bool :=
  Nat.blt q.a q.b && Nat.blt q.b q.c && Nat.blt q.c q.d

def common (R : Nat → Nat) : Four → Nat
  | ⟨a, b, c, d⟩ => Nat.land (Nat.land (R a) (R b)) (Nat.land (R c) (R d))

/-- `size` by halving, which the kernel evaluates with built-in arithmetic. -/
def pop : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, x => Nat.add (Nat.mod x 2) (pop k (Nat.div x 2))

theorem size_half (k x : Nat) : size (k+1) x = x % 2 + size k (x / 2) := by
  induction k with
  | zero => simp only [size, Nat.testBit_zero]; rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]
  | succ k ih => rw [size, ih, size, Nat.testBit_succ]; omega

theorem pop_eq (k x : Nat) : pop k x = size k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [size_half, ← ih]; rfl

/-- Remove the lowest set bit. -/
def drop1 (x : Nat) : Nat := Nat.land x (Nat.sub x 1)

theorem size_drop1 (k x : Nat) (h : x ≠ 0) (hx : x < 2^k) : size k (drop1 x) + 1 = size k x := by
  induction k generalizing x with
  | zero => simp at hx; exact absurd hx h
  | succ k ih =>
    rw [size_half, size_half]
    have d : drop1 x / 2 = x / 2 &&& (x - 1) / 2 := Nat.and_div_two
    have m : drop1 x % 2 = (x % 2) &&& ((x - 1) % 2) := by
      have := @Nat.and_mod_two_pow x (x-1) 1; simpa [drop1] using this
    rcases Nat.mod_two_eq_zero_or_one x with e | e
    · have a : (x-1)/2 = x/2 - 1 := by omega
      have b := ih (x/2) (by omega) (by rw [Nat.pow_succ] at hx; omega)
      rw [d, m, a, e, Nat.zero_and]
      have c : drop1 (x/2) = x/2 &&& (x/2 - 1) := rfl
      rw [← c]; omega
    · have a : (x-1)/2 = x/2 := by omega
      have g : (x-1)%2 = 0 := by omega
      rw [d, m, a, g, Nat.and_self, Nat.and_zero, e]; omega

def nz (x : Nat) : Bool := Nat.blt 0 x
def two (x : Nat) : Bool := nz (drop1 x)
def three (x : Nat) : Bool := nz (drop1 (drop1 x))

theorem drop1_lt {k x : Nat} (h : x < 2^k) : drop1 x < 2^k := Nat.lt_of_le_of_lt Nat.and_le_left h
theorem ne_of_nz {x : Nat} (h : nz x = true) : x ≠ 0 := by have := Nat.le_of_ble_eq_true h; omega
theorem ne_of_drop1 {x : Nat} (h : drop1 x ≠ 0) : x ≠ 0 := by
  intro e; subst e; exact h (Nat.zero_and _)

theorem two_le {k x : Nat} (hx : x < 2^k) (h : two x = true) : 2 ≤ size k x := by
  have a := ne_of_nz h; have b := ne_of_drop1 a
  have c := size_drop1 k x b hx; have d := size_drop1 k _ a (drop1_lt hx); omega

theorem three_le {k x : Nat} (hx : x < 2^k) (h : three x = true) : 3 ≤ size k x := by
  have a := ne_of_nz h; have b := ne_of_drop1 a; have c := ne_of_drop1 b
  have d := size_drop1 k x c hx; have e := size_drop1 k _ b (drop1_lt hx)
  have f := size_drop1 k _ a (drop1_lt (drop1_lt hx)); omega

theorem common_lt {k : Nat} {R : Nat → Nat} (hR : ∀ r, R r < 2^k) (q : Four) : common R q < 2^k := by
  obtain ⟨a, b, c, d⟩ := q
  exact Nat.lt_of_le_of_lt (Nat.le_trans Nat.and_le_left Nat.and_le_left) (hR a)

/-- No four rows share four columns, counting core and outside columns. -/
def FreeWith (n k : Nat) (R : Nat → Nat) (ys : List Nat) : Prop :=
  ∀ q : Four, distinct q = true → q.d < n → size k (common R q) + count ys (holds q) ≤ 3

def certify (n s : Nat) (R : Nat → Nat) (Z F : List Four) : Bool :=
  Z.all (fun q => distinct q && three (common R q)) &&
  F.all (fun q => distinct q && two (common R q)) && unhit n s (Z ++ F)

/-- A certified core bounds the weight of every compatible outside. -/
theorem exclude {n k s : Nat} {R : Nat → Nat} {Z F : List Four} (hR : ∀ r, R r < 2^k) (h : certify n s R Z F = true)
    (ys : List Nat) (hy : ∀ y ∈ ys, y < 2^n) (free : FreeWith n k R ys) :
    (ys.map (size n)).sum ≤ ys.length * (n - s - 1) + F.length := by
  simp only [certify, Bool.and_eq_true] at h
  obtain ⟨⟨hZ, hF⟩, hu⟩ := h
  have hb : bounded n (Z ++ F) = true := by simp only [unhit, Bool.and_eq_true] at hu; exact hu.1
  have dlt : ∀ q ∈ Z ++ F, q.d < n := by
    intro q hq
    have := List.all_eq_true.mp hb q hq
    simp only [Bool.and_eq_true] at this
    exact Nat.le_of_ble_eq_true this.2
  apply outside_le ys hy ?_ ?_ hu
  · intro y my q hq
    have c := List.all_eq_true.mp hZ q hq
    simp only [Bool.and_eq_true] at c
    have f := free q c.1 (dlt q (by simp [hq]))
    have g := three_le (common_lt hR q) c.2
    have z : count ys (holds q) = 0 := by omega
    unfold count at z
    have e := List.eq_nil_of_length_eq_zero z
    cases hh : holds q y with
    | false => rfl
    | true =>
      have : y ∈ ys.filter (holds q) := List.mem_filter.mpr ⟨my, hh⟩
      rw [e] at this; simp at this
  · intro q hq
    have c := List.all_eq_true.mp hF q hq
    simp only [Bool.and_eq_true] at c
    have f := free q c.1 (dlt q (by simp [hq]))
    have g := two_le (common_lt hR q) c.2
    omega

/-- Row lookup by position. -/
def rows : List Nat → Nat → Nat
  | [], _ => 0
  | r :: _, 0 => r
  | _ :: rs, i+1 => rows rs i

theorem rows_lt {k : Nat} {l : List Nat} (h : l.all (fun r => Nat.blt r (2^k)) = true) (i : Nat) : rows l i < 2^k := by
  induction l generalizing i with
  | nil => exact Nat.pow_pos (by omega)
  | cons r l ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    cases i with
    | zero => exact Nat.le_of_ble_eq_true h.1
    | succ i => exact ih h.2 i

#print axioms exclude
end Karp196.Cover
