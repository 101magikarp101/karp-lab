import Certified10
namespace Z18Eq196.Fast10

/-- A necessary screen for an eleven-column core. Drop just the last
column for generating masks. Test survivors against the whole core. -/
def project (ms : List Nat) := (ms.map fun x => (x % 1024).toUInt32).toArray

def supports (rows : Array UInt32) (k : Nat) :=
  let all56 : UInt64 := ((1 : UInt64) <<< 56) - 1
  let anchored := collectRows10 rows (k-1).toUInt32 ((1 : UInt32) <<< 17)
    17 0 0 (~~~(0 : UInt64)) 0 0 all56 0 0 #[]
  collectRows10 rows k.toUInt32 0 17 0 0 0 0 0 0 0 0 anchored

def screened (ms : List Nat) (k : Nat) :=
  let three := Pack.fastList (Pack.rules ms 11).three
  (supports (project ms) k).filter (Pack.valid32 three)

def leaf11 (ms : List Nat) (need : Nat) :=
  let r := Pack.rules ms 11
  let high := screened ms 11
  let two := Pack.fastList r.two
  if noExcessHigh two 7 (need - 70) high then true
  else Pack.reject32 (Pack.fastList r.three) two (screened ms 10) 7 need high []

end Z18Eq196.Fast10
