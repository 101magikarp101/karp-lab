import RectSearch
import Pack

namespace Z18Eq196.RectSearch

/-- A prefix test uses the already chosen row masks in reverse order.
A true result certifies that this branch can be discarded. -/
abbrev Cut := List UInt32 → Nat → Bool

def extend (cut : Cut) (bks : Array (Array UInt32)) (maxPop : Nat) :
    Nat → Nat → Nat → UInt32 → UInt32 → List UInt32 → Array UInt32 → Bool
  | 0, need, _, _, _, prev, _ => decide (0 < need) || cut prev 0
  | rem + 1, need, hiPop, loMask, ties, prev, pairs =>
    cut prev (rem+1) ||
    allDown (min hiPop maxPop) fun d =>
      if d * (rem + 1) < need then true
      else
        (bks.getD d #[]).all fun m =>
          if d == hiPop && m < loMask then true
          else if !aligned32 ties m then true
          else if !safeStep pairs m then true
          else
            let nt := nextTies ties m
            let np := addPairs prev m pairs
            extend cut bks maxPop rem (need - d) d m nt (m :: prev) np

def checkExtension (cut : Cut) (k rows target : Nat) :=
  extend cut (buckets k) k rows target k 0 (initTies k) [] #[]

end Z18Eq196.RectSearch
