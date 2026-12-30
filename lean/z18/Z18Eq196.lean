import Z18

/-!
The remaining computational obligation is SelectedCaps, on both sides.
Loads below INCLUDE the anchor (sum of full neighbouring degrees).
No enumeration of degree profiles or assumption of the final bound.
-/
namespace Z18Eq196
open Z18

def cap (k : Nat) : Nat :=
  [0,17,34,51,53,61,71,81,90,96,102,109].getD k 0

/-- Select a prefix after any reordering, retaining all other edges. -/
def Bounded (xs : List Nat) : Prop :=
  ∀ a b : List Nat, (a ++ b).Perm xs → a.length ≤ 11 →
    a.sum ≤ cap a.length + a.length

theorem min_column_eight {a : List Nat} {c : Nat}
    (h : Bounded (a ++ [c+1])) (len : a.length = 10)
    (tot : a.sum + (c+1) = 121) : 8 ≤ c := by
  have t := h a [c+1] (.refl _) (by omega)
  rw [len] at t
  change a.sum ≤ 102 + 10 at t
  omega

private theorem permSum {a b : List Nat} (h : a.Perm b) : a.sum = b.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ h1 h2 => exact h1.trans h2

private theorem appendSum (a b : List Nat) : (a ++ b).sum = a.sum + b.sum := by
  induction a with
  | nil => simp
  | cons _ _ ih => simp [ih, Nat.add_assoc]

private theorem smallTail (a b : List Nat) (n : a.length = 11)
    (ha : a.sum ≤ 120) (ord : ∀ x ∈ a, ∀ y ∈ b, y ≤ x) :
    b.sum ≤ 10 * b.length := by
  have small : ∀ y ∈ b, y ≤ 10 := by
    intro y hy
    apply Classical.byContradiction
    intro h
    have low : ∀ l : List Nat, (∀ x ∈ l, 11 ≤ x) → 11 * l.length ≤ l.sum := by
      intro l
      induction l with
      | nil => simp
      | cons x xs ih =>
        intro hx
        simp only [List.forall_mem_cons] at hx
        have := ih hx.2
        simp only [List.sum_cons, List.length_cons]
        omega
    have := low a (fun x hx => by have := ord x hx y hy; omega)
    omega
  clear ord
  induction b with
  | nil => simp
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at small
    have := ih small.2
    simp only [List.sum_cons, List.length_cons]
    omega

theorem vertex (xs : List Nat) (h : Bounded xs) :
    xs.sum + 13 * xs.length ≤ xs.length * xs.length + 142 := by
  by_cases n : xs.length ≤ 11
  · have t := h xs [] (by simp) n
    have tab : ∀ i : Fin 12, cap i.val + i.val + 13*i.val ≤ i.val*i.val + 142 := by decide
    exact Nat.le_trans (Nat.add_le_add_right t _) (tab ⟨xs.length, by omega⟩)
  let ge := fun x y : Nat => decide (y ≤ x)
  let ys := xs.mergeSort ge
  have perm : ys.Perm xs := List.mergeSort_perm xs ge
  have ord : List.Pairwise (fun x y => ge x y = true) ys :=
    List.sorted_mergeSort (by simp [ge]; omega) (by simp [ge]; omega) xs
  let a := ys.take 11
  let b := ys.drop 11
  have split : a ++ b = ys := List.take_append_drop 11 ys
  have la : a.length = 11 := by simp [a, perm.length_eq]; omega
  have lb : b.length = xs.length - 11 := by simp [b, perm.length_eq]
  have ha := h a b (by rw [split]; exact perm) (by omega)
  rw [la] at ha
  change a.sum ≤ 120 at ha
  rw [← split] at ord
  have tail := smallTail a b la ha (fun x hx y hy =>
    of_decide_eq_true ((List.pairwise_append.mp ord).2.2 x hx y hy))
  have sum := permSum perm
  rw [← split, appendSum] at sum
  have sq : 23 * xs.length ≤ xs.length * xs.length + 132 := by
    generalize xs.length = d at *
    obtain ⟨m, e⟩ := Nat.exists_eq_add_of_le (show 12 ≤ d by omega)
    rw [e, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_comm m 12]
    omega
  omega

abbrev I := Fin 18
abbrev ids := List.finRange 18
def tr (M : Square) : Square := fun i j => M j i
def deg (M : Square) (i : I) := (ids.filter (M i)).length
def neigh (M : Square) (i : I) := (ids.filter (M i)).map (deg (tr M))
def SelectedCaps (M : Square) := ∀ i, Bounded (neigh M i)
def squares (M : Square) := (ids.map fun i => deg M i * deg M i).sum

private theorem addSum (l : List I) (f g : I → Nat) :
    (l.map fun i => f i + g i).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem swapSum (l r : List I) (f : I → I → Nat) :
    (l.map fun i => (r.map (f i)).sum).sum =
    (r.map fun j => (l.map fun i => f i j).sum).sum := by
  induction l with
  | nil => induction r with
    | nil => rfl
    | cons i is ih => simp only [List.map_nil, List.sum_nil, List.map_cons, List.sum_cons, Nat.zero_add] at *; exact ih
  | cons i is ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    exact (addSum r (f i) (fun j => (is.map fun k => f k j).sum)).symm

private theorem filterSum (l : List I) (p : I → Bool) (f : I → Nat) :
    ((l.filter p).map f).sum = (l.map fun i => if p i then f i else 0).sum := by
  induction l with
  | nil => simp
  | cons i _ ih => cases e : p i <;> simp [e, ih]

private theorem countSum (l : List I) (p : I → Bool) (n : Nat) :
    (l.map fun i => if p i then n else 0).sum = (l.filter p).length * n := by
  induction l with
  | nil => simp
  | cons i _ ih => cases e : p i <;> simp [e, ih, Nat.add_mul, Nat.add_comm]

theorem transposeWeight (M : Square) : weight (tr M) = weight M := by
  have t := swapSum ids ids (fun i j => if M i j then 1 else 0)
  simp only [countSum, Nat.mul_one] at t
  exact t.symm

theorem paths (M : Square) : (ids.map fun i => (neigh M i).sum).sum = squares (tr M) := by
  simp only [neigh, filterSum]
  rw [swapSum ids ids (fun i j => if M i j then deg (tr M) j else 0)]
  simp only [countSum]
  rfl

theorem side (M : Square) (h : SelectedCaps M) :
    squares (tr M) + 13 * weight M ≤ squares M + 18 * 142 := by
  have aux (l : List I) :
      (l.map fun i => (neigh M i).sum).sum + 13 * (l.map (deg M)).sum ≤
      (l.map fun i => deg M i * deg M i).sum + l.length * 142 := by
    induction l with
    | nil => simp
    | cons i _ ih =>
      have v := vertex _ (h i)
      have e : (neigh M i).length = deg M i := List.length_map _
      rw [e] at v
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega
  have t := aux ids
  rw [paths, List.length_finRange] at t
  exact t

theorem upper (M : Square) (h : SelectedCaps M) (ht : SelectedCaps (tr M)) :
    weight M ≤ 196 := by
  have a := side M h
  have b := side (tr M) ht
  rw [transposeWeight] at b
  change squares M + 13 * weight M ≤ _ at b
  omega

def FiniteChecks := ∀ M : Square, RectangleFree M → weight M = 197 →
  SelectedCaps M ∧ SelectedCaps (tr M)

theorem exclude197 (checks : FiniteChecks) (M : Square) (free : RectangleFree M)
    (w : weight M = 197) : False := by
  obtain ⟨h, ht⟩ := checks M free w
  have := upper M h ht
  omega

private theorem filterMono {p q : I → Bool} (h : ∀ i, p i = true → q i = true) :
    (ids.filter p).length ≤ (ids.filter q).length := by
  have e : ids.filter p = (ids.filter q).filter p := by
    rw [List.filter_filter]
    have : (fun a => p a && q a) = p := by
      funext a
      cases hp : p a with
      | false => simp
      | true => simp [h a hp]
    rw [this]
  rw [e]
  exact List.length_filter_le _ _

private theorem down {M N : Square} (h : RectangleFree M)
    (sub : ∀ i j, N i j = true → M i j = true) : RectangleFree N := by
  intro a b c d ab bc cd
  apply Nat.le_trans _ (h a b c d ab bc cd)
  apply filterMono
  intro j hj
  simp only [Bool.and_eq_true] at *
  exact ⟨⟨⟨sub a j hj.1.1.1, sub b j hj.1.1.2⟩, sub c j hj.1.2⟩, sub d j hj.2⟩

def erase (M : Square) (a b : I) : Square :=
  fun i j => M i j && !(i == a && j == b)

private theorem eraseWeight (M : Square) (a b : I) (hit : M a b = true) :
    weight (erase M a b) + 1 = weight M := by
  have one : ∀ k : I, (ids.filter (fun i => i == k)).length = 1 := by decide
  have row (i : I) : deg (erase M a b) i + (if i == a then 1 else 0) = deg M i := by
    by_cases e : i = a
    · subst i
      have aux (l : List I) :
          (l.filter (erase M a b a)).length + (l.filter (fun j => j == b)).length =
          (l.filter (M a)).length := by
        induction l with
        | nil => rfl
        | cons j js ih =>
          by_cases eq : j = b
          · subst j; simp [erase, hit] at *; omega
          · cases v : M a j <;> simp [erase, eq, v] at * <;> omega
      simpa [deg, one] using aux ids
    · have same : erase M a b i = M i := by funext j; simp [erase, e]
      simp [deg, same, e]
  have eq : (fun i => deg (erase M a b) i + (if i == a then 1 else 0)) = deg M :=
    funext row
  have t := addSum ids (deg (erase M a b)) (fun i => if i == a then 1 else 0)
  rw [eq, countSum, one] at t
  exact t.symm

theorem bound (checks : FiniteChecks) (M : Square) (h : RectangleFree M) :
    weight M ≤ 196 := by
  by_cases low : weight M ≤ 196
  · exact low
  by_cases eq : weight M = 197
  · exact False.elim (exclude197 checks M h eq)
  have hit : ∃ i j, M i j = true := by
    apply Classical.byContradiction
    intro hn
    have empty : M = fun _ _ => false := by
      funext i j
      cases v : M i j with
      | false => rfl
      | true => exact False.elim (hn ⟨i,j,v⟩)
    have : weight M = 0 := by rw [empty]; decide
    omega
  obtain ⟨a,b,v⟩ := hit
  have w := eraseWeight M a b v
  have smaller := bound checks (erase M a b) (down h (by
    intro i j hij
    exact (Bool.and_eq_true _ _ |>.mp hij).1))
  omega
termination_by weight M
decreasing_by omega

theorem exact_value_196 (checks : FiniteChecks) :
    (∃ M : Square, RectangleFree M ∧ weight M = 196) ∧
    (∀ M : Square, RectangleFree M → weight M ≤ 196) :=
  ⟨⟨benchmark, benchmark196.2, benchmark196.1⟩, bound checks⟩
end Z18Eq196
