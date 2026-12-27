import Std

/-!
# Cyclic Sidon partitions

Rows list residues in the standard interval from 0 to n − 1. Requiring
their concatenation to permute that interval enforces both coverage and
disjointness. Sorting the summands in each pair still includes doubles.
-/

namespace Cyclic

abbrev Sidon (n : Nat) (row : List Nat) : Prop :=
  ∀ a ∈ row, ∀ b ∈ row, a ≤ b →
    ∀ c ∈ row, ∀ d ∈ row, c ≤ d →
      (a + b) % n = (c + d) % n → a = c ∧ b = d

abbrev Valid (n k : Nat) (rows : List (List Nat)) : Prop :=
  rows.length ≤ k ∧ rows.flatten.Perm (List.range n) ∧
    ∀ row ∈ rows, Sidon n row

def Colourable (n k : Nat) : Prop := ∃ rows, Valid n k rows

def FirstFailure (k n : Nat) : Prop :=
  (∀ m, 0 < m → m < n → Colourable m k) ∧ ¬ Colourable n k

/-- A size bound for a single Sidon subset, independent of any colouring. -/
def SizeBound (n b : Nat) : Prop :=
  ∀ row : List Nat, row.Nodup → (∀ x ∈ row, x < n) → Sidon n row → row.length ≤ b

private theorem total_le {n b : Nat} (bound : SizeBound n b) (rows : List (List Nat))
    (unique : rows.flatten.Nodup) (small : ∀ x ∈ rows.flatten, x < n)
    (good : ∀ row ∈ rows, Sidon n row) :
    rows.flatten.length ≤ rows.length * b := by
  induction rows with
  | nil => simp
  | cons row rest ih =>
    rw [List.flatten_cons, List.nodup_append] at unique
    have head := bound row unique.1
      (fun x hx => small x (List.mem_flatten.mpr ⟨row, by simp, hx⟩))
      (good row (by simp))
    have tail := ih unique.2.1
      (fun x hx => small x (by simp [hx]))
      (fun r hr => good r (by simp [hr]))
    rw [List.flatten_cons, List.length_append, List.length_cons, Nat.succ_mul]
    omega

theorem impossible {n k b : Nat} (bound : SizeBound n b) (h : k * b < n) :
    ¬ Colourable n k := by
  rintro ⟨rows, count, perm, good⟩
  have total := total_le bound rows (perm.nodup_iff.mpr List.nodup_range)
    (fun _ hx => List.mem_range.mp (perm.mem_iff.mp hx)) good
  rw [perm.length_eq, List.length_range] at total
  exact Nat.not_le_of_gt h (Nat.le_trans total (Nat.mul_le_mul_right b count))

/- The TSV files supply witnesses only. No header or result from a search
   is trusted. The propositions below specify every order and colour limit. -/
private def words : List (Nat × String) :=
  let input := (include_str "../problems/benchmarks/yang.tsv") ++
               (include_str "../records/cyclic15.tsv") ++
               (include_str "../records/cyclic16.tsv")
  (input.splitOn "\n").map fun line =>
    let fields := line.splitOn "\t"
    (((fields.getD 1 "").toNat?).getD 0, fields.getD 4 "")

private def rowsFor (n k : Nat) : List (List Nat) :=
  let sites := ((words.lookup n).getD "").toList.zipIdx
  ("0123456789ABCDEF".toList.take k).map fun label =>
    (sites.filter fun site => site.1 == label).map Prod.snd

private theorem checked15 :
    ∀ n ∈ List.range 181, 0 < n → Valid n 15 (rowsFor n 15) := by
  native_decide

theorem through180 (n : Nat) (pos : 0 < n) (lt : n < 181) : Colourable n 15 :=
  ⟨_, checked15 n (List.mem_range.mpr lt) pos⟩

theorem fifteen (upper : SizeBound 181 12) : FirstFailure 15 181 :=
  ⟨through180, impossible upper (by decide)⟩

private theorem checked16 :
    ∀ n ∈ List.range 207, 181 ≤ n → Valid n 16 (rowsFor n 16) := by
  native_decide

theorem through206 (n : Nat) (pos : 0 < n) (lt : n < 207) : Colourable n 16 := by
  by_cases h : n < 181
  · obtain ⟨rows, count, rest⟩ := through180 n pos h
    exact ⟨rows, Nat.le_trans count (by decide), rest⟩
  · exact ⟨_, checked16 n (List.mem_range.mpr lt) (by omega)⟩

theorem at208 : Colourable 208 16 := by
  exact ⟨rowsFor 208 16, by native_decide⟩

/-- The known size bound at 209 reduces the threshold to one open instance. -/
theorem sixteen (upper : SizeBound 209 13) :
    FirstFailure 16 207 ∨ FirstFailure 16 209 := by
  by_cases h : Colourable 207 16
  · right
    refine ⟨?_, impossible upper (by decide)⟩
    intro n pos lt
    by_cases small : n < 207
    · exact through206 n pos small
    · have cases : n = 207 ∨ n = 208 := by omega
      rcases cases with rfl | rfl
      · exact h
      · exact at208
  · exact Or.inl ⟨through206, h⟩

end Cyclic
