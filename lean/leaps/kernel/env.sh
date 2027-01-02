# usage: source env.sh; comp Name ... compiles modules of this folder and the ones they need
root=$(cd "$(dirname "${BASH_SOURCE[0]:-$0}")/../../.." && pwd)
out="${OUT:-$root/build/kernel437}"; mkdir -p "$out"
formal="${FORMAL:-$root/.cache/leaps-pr/formal}"  # Lean 4.37.1
export LEAN_PATH="$out:$formal/.lake/build/lib/lean"
for dep in "$formal"/.lake/packages/*/.lake/build/lib/lean; do LEAN_PATH="$LEAN_PATH:$dep"; done
comp(){ local m d; for m in "$@"; do for d in kernel exact outside full; do
  [ -f "$root/lean/leaps/$d/$m.lean" ] && { ( cd "$formal" && lean --root="$root/lean/leaps/$d" -o "$out/$m.olean" "$root/lean/leaps/$d/$m.lean" ) || return 1; break; }; done; done; }
