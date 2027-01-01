# usage: source env.sh; sets LEAN_PATH for the z200 modules
root=$(cd "$(dirname "${BASH_SOURCE[0]:-$0}")/../../.." && pwd)
out="$root/build/kernel200"; mkdir -p "$out"
formal="$root/.cache/leaps-in-bounds-repo/formal"
export LEAN_PATH="$out:$root/build/kernel196:$formal/.lake/build/lib/lean"
for dep in "$formal"/.lake/packages/*/.lake/build/lib/lean; do LEAN_PATH="$LEAN_PATH:$dep"; done
comp(){ ( cd "$formal" && lean --root="$root/lean/leaps/z200" -o "$out/$1.olean" "$root/lean/leaps/z200/$1.lean" ); }
