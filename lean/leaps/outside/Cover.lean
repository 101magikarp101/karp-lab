/-! Weighted four-row certificates bounding the columns outside a core.
Columns and row sets are bit masks. Uses core Lean only. -/
namespace Karp196.Cover

def size : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, y => (y.testBit n).toNat + size n y

/-- Row set `q`, its weight, and how many outside columns may contain it. -/
structure Term where
  q : Nat
  w : Nat
  cap : Nat

def has (y q : Nat) : Bool := Nat.beq (Nat.land y q) q
def inside (ts : List Term) (y : Nat) : Nat := (ts.map fun t => if has y t.q then t.w else 0).sum
def count (ys : List Nat) (q : Nat) : Nat := (ys.filter (has · q)).length
def budget (ts : List Term) : Nat := (ts.map fun t => t.w * t.cap).sum

theorem swap_one (ys : List Nat) (t : Term) (ts : List Term) :
    (ys.map (inside (t :: ts))).sum = t.w * count ys t.q + (ys.map (inside ts)).sum := by
  induction ys with
  | nil => simp [count]
  | cons y ys ih =>
    have e : inside (t :: ts) y = (if has y t.q then t.w else 0) + inside ts y := by simp [inside]
    have c : count (y :: ys) t.q = (if has y t.q then 1 else 0) + count ys t.q := by
      unfold count; by_cases h : has y t.q = true <;> simp [h] <;> omega
    simp only [List.map_cons, List.sum_cons, ih, e, c, Nat.mul_add]
    split <;> simp <;> omega

theorem total_inside (ys : List Nat) (ts : List Term)
    (h : ∀ t ∈ ts, count ys t.q ≤ t.cap) : (ys.map (inside ts)).sum ≤ budget ts := by
  induction ts with
  | nil =>
    have z : (ys.map (inside [])).sum = 0 := by
      clear h; induction ys with
      | nil => rfl
      | cons y ys ih => simp only [List.map_cons, List.sum_cons, ih]; rfl
    omega
  | cons t ts ih =>
    rw [swap_one]
    have a := Nat.mul_le_mul_left t.w (h t (by simp))
    have b := ih fun u hu => h u (by simp [hu])
    simp only [budget, List.map_cons, List.sum_cons] at b ⊢
    omega

theorem total_size (n d mu : Nat) (ys : List Nat) (ts : List Term)
    (h : ∀ y ∈ ys, d * size n y ≤ mu + inside ts y) :
    d * (ys.map (size n)).sum ≤ ys.length * mu + (ys.map (inside ts)).sum := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    have a := h y (by simp)
    have b := ih fun z hz => h z (by simp [hz])
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add, Nat.add_mul, Nat.one_mul]
    omega

/-- The exclusion rule: a valid certificate bounds the total outside weight. -/
theorem outside_lt (n d mu need : Nat) (ys : List Nat) (ts : List Term)
    (hcap : ∀ t ∈ ts, count ys t.q ≤ t.cap)
    (hcol : ∀ y ∈ ys, d * size n y ≤ mu + inside ts y)
    (hsmall : ys.length * mu + budget ts < d * need) :
    (ys.map (size n)).sum < need := by
  have a := total_size n d mu ys ts hcol
  have b := total_inside ys ts hcap
  exact Nat.lt_of_mul_lt_mul_left (a := d) (by omega)

#print axioms outside_lt
end Karp196.Cover
