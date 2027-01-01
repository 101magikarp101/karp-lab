set_option maxRecDepth 1000000
set_option maxHeartbeats 0
/-- n search nodes; each ANDs 5 masks of W bits held in the path, tests the result, and walks on. -/
def force (y : Nat) (k : Nat → Nat) : Nat := Nat.rec (motive := fun _ => Nat) (k y) (fun _ _ => k y) y
def go (a b c d : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n+1, acc =>
    force (Nat.land (Nat.land (Nat.land (Nat.land (Nat.xor a n) b) c) d) (Nat.xor b n)) fun v =>
    go a b c d n (Nat.add acc (Nat.land v 1))
theorem t : Nat.ble (go ((2^50000-1)/3) ((2^50000-1)/5) ((2^50000-1)/7) ((2^50000-1)/9) 26700 0) (2^64) = true := by decide +kernel
