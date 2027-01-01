set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def go (m : Nat) : Nat → Nat → Nat
  | 0, x => x
  | n+1, x => (fun y => Nat.rec (motive := fun _ => Nat) (go m n y) (fun _ _ => go m n y) y) (Nat.xor (Nat.land x m) (Nat.shiftRight x 7))
theorem t : Nat.ble (go ((2^1048576-1)/3) 2000 ((2^1048576-1)/7)) (2^1048576) = true := by decide +kernel
