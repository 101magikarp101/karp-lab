import Fast10Sound
import shards10.W10_105_0
import shards10.W10_105_1
import shards10.W10_105_2
import shards10.W10_105_3
import shards10.W10_105_4
import shards10.W10_105_5
import shards10.W10_105_6
import shards10.W10_105_7
import shards10.W10_105_8
import shards10.W10_105_9
import shards10.W10_104_0
import shards10.W10_104_1
import shards10.W10_104_2
import shards10.W10_104_3
import shards10.W10_104_4
import shards10.W10_104_5
import shards10.W10_104_6
import shards10.W10_104_7
import shards10.W10_104_8
import shards10.W10_104_9
import shards10.W10_103_0
import shards10.W10_103_1
import shards10.W10_103_2
import shards10.W10_103_3
import shards10.W10_103_4
import shards10.W10_103_5
import shards10.W10_103_6
import shards10.W10_103_7
import shards10.W10_103_8
import shards10.W10_103_9
import shards10.W10_103_10
import shards10.W10_103_11
import shards10.W10_103_12
import shards10.W10_103_13
import shards10.W10_103_14
import shards10.W10_103_15
import shards10.W10_103_16
import shards10.W10_103_17
import shards10.W10_103_18
import shards10.W10_103_19

namespace Z18Eq196
open Z18 Z18Eq196.Fast10 Z18Eq196.Fast10Sound

private theorem all_105 (s : Nat) (hs : s < 10) : check10Shard 105 10 9 5 197 s 10 = true := by
  match s with
  | 0 => exact w10_105_0
  | 1 => exact w10_105_1
  | 2 => exact w10_105_2
  | 3 => exact w10_105_3
  | 4 => exact w10_105_4
  | 5 => exact w10_105_5
  | 6 => exact w10_105_6
  | 7 => exact w10_105_7
  | 8 => exact w10_105_8
  | 9 => exact w10_105_9
  | _ + 10 => omega

private theorem all_104 (s : Nat) (hs : s < 10) : check10Shard 104 10 8 4 197 s 10 = true := by
  match s with
  | 0 => exact w10_104_0
  | 1 => exact w10_104_1
  | 2 => exact w10_104_2
  | 3 => exact w10_104_3
  | 4 => exact w10_104_4
  | 5 => exact w10_104_5
  | 6 => exact w10_104_6
  | 7 => exact w10_104_7
  | 8 => exact w10_104_8
  | 9 => exact w10_104_9
  | _ + 10 => omega

private theorem all_103 (s : Nat) (hs : s < 20) : check10Shard 103 10 7 3 197 s 20 = true := by
  match s with
  | 0 => exact w10_103_0
  | 1 => exact w10_103_1
  | 2 => exact w10_103_2
  | 3 => exact w10_103_3
  | 4 => exact w10_103_4
  | 5 => exact w10_103_5
  | 6 => exact w10_103_6
  | 7 => exact w10_103_7
  | 8 => exact w10_103_8
  | 9 => exact w10_103_9
  | 10 => exact w10_103_10
  | 11 => exact w10_103_11
  | 12 => exact w10_103_12
  | 13 => exact w10_103_13
  | 14 => exact w10_103_14
  | 15 => exact w10_103_15
  | 16 => exact w10_103_16
  | 17 => exact w10_103_17
  | 18 => exact w10_103_18
  | 19 => exact w10_103_19
  | _ + 20 => omega

/-- Discharges width 10 (`cap 10 = 102`) in 100% pure Lean 4 via parallel sharded native verification. -/
theorem width10Bound (M : Square) (free : Free M) (hw : weight M = 197)
    (i : I) (c : List I) (nd : c.Nodup) (hit : ∀ j ∈ c, M i j = true) (len : c.length = 10) :
    (c.map (deg (tr M))).sum ≤ cap 10 + 10 :=
  width10BoundFromShards (n105 := 10) (n104 := 10) (n103 := 20)
    (by omega) (by omega) (by omega) all_105 all_104 all_103 M free hw i c nd hit len

end Z18Eq196
