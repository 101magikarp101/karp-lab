import Search6
import Gen2
/-! Short commands for the many theorems of the split searches, to keep the files small. They only
write out the statement and `by decide +kernel`. `go` and `six` are those of the current namespace. -/
namespace Karp.Gen
open Lean
private def nm (s : String) : Ident := mkIdent (.mkSimple s)
/-- `piece A t j n b`: the completions `b, …, b+n-1` in the list `A.L<t>` have no bad core. -/
macro "piece " A:ident t:num j:num n:num b:num : command => do
  let L := mkIdent (A.getId ++ .mkSimple s!"L{t.getNat}")
  `(theorem $(nm s!"s{t.getNat}_{j.getNat}") : upto (fun i => $(nm "go") (fld 160 $L i)) $n $b = true := by decide +kernel)
/-- `whole A t a`: tree `A.t<t>` settles the prefixes from `a` on. -/
macro "whole " A:ident t:num a:num : command => do
  let F := mkIdent (A.getId ++ `front); let T := mkIdent (A.getId ++ .mkSimple s!"t{t.getNat}")
  `(theorem $(nm s!"r{t.getNat}") : runT 160 $F ($(nm "six") $(nm "go")) $T $a = true := by decide +kernel)
/-- `rest A t a n`: the same, apart from the `n` completions in `A.L<t>`. -/
macro "rest " A:ident t:num a:num n:num : command => do
  let g := fun s => mkIdent (A.getId ++ .mkSimple s!"{s}{t.getNat}"); let F := mkIdent (A.getId ++ `front)
  `(theorem $(nm s!"r{t.getNat}") : runT 160 $F ($(nm "six") (skipG $(nm "go") $(g "L") $n $(g "T") $(g "P"))) $(g "t") $a = true := by decide +kernel)
/-- `join A t e m`: the prefixes below `e` are settled, from `up<t-1>`, `r<t>` and the pieces `1, …, m`. -/
macro "join " A:ident t:num e:num m:num : command => do
  let F := mkIdent (A.getId ++ `front); let t := t.getNat
  let prev ← if t == 0 then `(Part.nil) else `($(nm s!"up{t-1}"))
  let body ← if m.getNat == 0 then `(Part.step $prev $(nm s!"r{t}") (by decide +kernel)) else do
    let mut go ← `(Goes.nil)
    for j in [1:m.getNat+1] do go ← `(($go).step $(nm s!"s{t}_{j}"))
    `(Part.split $prev $go $(nm s!"r{t}") (by decide +kernel))
  `(theorem $(nm s!"up{t}") : Part 160 $F (Fine $(nm "six") $(nm "go")) 0 $e := $body)
end Karp.Gen
