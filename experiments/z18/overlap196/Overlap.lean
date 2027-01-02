/- Numerical part of the forced-pair rule. rowCounts lists, for each of the
   17 rows, how many heavy outside columns contain it. The caller must supply
   the double-count identity for pairOverlaps and the excess inequality. -/
namespace KarpOverlap


private theorem lower (q : Nat) (hq : q ≤ 8) (xs : List Nat)
    (hx : ∀ x ∈ xs, x ≤ 8) :
    2*q*xs.sum ≤ (xs.map (fun x => x*(x-1))).sum + xs.length*(q*(q+1)) := by
  have small : ∀ q ≤ 8, ∀ x ≤ 8, 2*q*x ≤ x*(x-1) + q*(q+1) := by decide +kernel
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have a := small q hq x (hx x (by simp))
    have b := ih (fun v h => hx v (List.mem_cons_of_mem _ h))
    simp only [List.sum_cons, List.map_cons, List.length_cons]
    rw [Nat.mul_add (2*q) x xs.sum, Nat.succ_mul xs.length]
    omega

private theorem upper (xs : List Nat) (h : ∀ x ∈ xs, x < 7) :
    xs.sum ≤ xs.length*6 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have a := h x (by simp)
    have b := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
    simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

theorem forced (n : Nat) (hn : 2 ≤ n) (hn' : n ≤ 8)
    (rowCounts pairOverlaps : List Nat)
    (nr : rowCounts.length = 17)
    (br : ∀ x ∈ rowCounts, x ≤ 8)
    (marks : 10*n + max n 5 ≤ rowCounts.sum)
    (np : 2*pairOverlaps.length = n*(n-1))
    (doubleCount : (rowCounts.map (fun x => x*(x-1))).sum = 2*pairOverlaps.sum) :
    ∃ p ∈ pairOverlaps, 7 ≤ p := by
  let q := (10*n + max n 5)/17
  have table : ∀ n ≤ 8, 2 ≤ n →
      let s := 10*n + max n 5
      let q := s/17
      q ≤ 8 ∧ 6*(n*(n-1)) + 17*(q*(q+1)) < 2*q*s := by decide +kernel
  have h := table n hn' hn
  have lo := lower q h.1 rowCounts br
  rw [nr, doubleCount] at lo
  have bad := Nat.lt_of_lt_of_le h.2 (Nat.mul_le_mul_left (2*q) marks)
  apply Classical.byContradiction
  intro none
  have hi := upper pairOverlaps fun x hx => Nat.lt_of_not_ge fun hx' => none ⟨x,hx,hx'⟩
  change 6*(n*(n-1)) + 17*(q*(q+1)) < 2*q*rowCounts.sum at bad
  rw [← np] at bad
  omega
end KarpOverlap
