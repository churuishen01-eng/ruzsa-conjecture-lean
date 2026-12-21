#!/usr/bin/env bash
set -euo pipefail
root="$(pwd)"
out="$(mktemp -d)"
trap 'rm -rf -- "$out"' EXIT
cp "$root/comparison/Challenge.lean" "$root/RuzsaStandalone.lean" "$out/"
cd "$out"
export LEAN_PATH="$out:$LEAN_PATH"
targets=(Ruzsa.primary_pseudo_polynomial Ruzsa.ruzsa_conjecture Ruzsa.ruzsa_sharpness)
lean --version
for mod in Challenge RuzsaStandalone; do
  echo "Compiling $mod"
  lean -j4 -DwarningAsError=true -o "$mod.olean" "$mod.lean"
  echo "Exporting $mod"
  leanexport "$mod" -- "${targets[@]}" > "$mod.ndjson"
  test -s "$mod.ndjson"
done
con-leche --verified --jobs=4 --compare Challenge.ndjson RuzsaStandalone.ndjson
echo 'Comparison completed with exit status 0.'
