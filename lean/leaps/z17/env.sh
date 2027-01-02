root=$(cd "$(dirname "${BASH_SOURCE[0]:-$0}")/../../.." && pwd)
out="$root/build/z17"; mkdir -p "$out"
formal="$root/.cache/leaps-in-bounds-repo/formal"
export LEAN_PATH="$out:$formal/.lake/build/lib/lean"
for dep in "$formal"/.lake/packages/*/.lake/build/lib/lean; do LEAN_PATH="$LEAN_PATH:$dep"; done
comp(){ local m; for m in "$@"; do
  echo ">>> $m"
  ( cd "$formal" && lean --root="$root/lean/leaps/z17" -o "$out/$m.olean" "$root/lean/leaps/z17/$m.lean" ) || return 1
done; }
