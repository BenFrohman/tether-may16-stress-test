#!/usr/bin/env bash
# Kernel replay of every module built by this repository, using lean4checker at the
# pinned Lean toolchain version. Writes cert-out/leanchecker.txt and fails on any failure.
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p cert-out
VER="$(sed 's/.*://' lean-toolchain | tr -d '[:space:]')"
CHECKER_DIR="${LEAN4CHECKER_DIR:-/tmp/lean4checker}"
if [ ! -x "$CHECKER_DIR/.lake/build/bin/lean4checker" ]; then
  rm -rf "$CHECKER_DIR"
  git clone -q --depth 1 --branch "$VER" https://github.com/leanprover/lean4checker "$CHECKER_DIR"
  (cd "$CHECKER_DIR" && lake build lean4checker >/dev/null)
fi
{
  echo "checker: lean4checker tag $VER ($(git -C "$CHECKER_DIR" rev-parse HEAD))"
  echo "toolchain: $(cat lean-toolchain)"
  echo "lean --version: $(lean --version)"
  echo "commit: $(git rev-parse HEAD 2>/dev/null || echo unknown)"
} > cert-out/leanchecker.txt
mapfile -t mods < <(cd .lake/build/lib/lean && find . -name '*.olean' | sed 's|^\./||; s|\.olean$||; s|/|.|g' | sort)
fail=0
ok=0
for m in "${mods[@]}"; do
  if out=$(lake env "$CHECKER_DIR/.lake/build/bin/lean4checker" "$m" 2>&1); then
    echo "$m: OK" | tee -a cert-out/leanchecker.txt
    ok=$((ok+1))
  else
    echo "$m: FAILED" | tee -a cert-out/leanchecker.txt
    echo "$out" | tail -20 | tee -a cert-out/leanchecker.txt
    fail=1
  fi
done
echo "RESULT: $ok of ${#mods[@]} modules replayed through the kernel, $(( ${#mods[@]} - ok )) failures" | tee -a cert-out/leanchecker.txt
exit $fail
