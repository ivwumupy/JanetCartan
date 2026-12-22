#!/usr/bin/env bash
# Run from a trusted checkout with the pinned Lean toolchain.
set -euo pipefail
cd -- "$(dirname -- "$0")"
usage() {
  echo 'Usage: ./verify.sh [--low-maps]'
  echo 'See VERIFICATION.md for prerequisites, resources and trust assumptions.'
}
if (( $# > 1 )); then usage >&2; exit 2; fi
case ${1-} in
  -h|--help) usage; exit 0 ;;
  ''|--low-maps) ;;
  *) usage >&2; exit 2 ;;
esac
for cmd in lean lake bwrap; do
  command -v "$cmd" >/dev/null || { echo "Missing $cmd" >&2; exit 1; }
done
lean --version
lake --version
if [[ ${1-} != --low-maps ]]; then
  exec lake comparator
fi

[[ $(cat lean-toolchain) == leanprover/lean4:v4.35.0 ]] || {
  echo 'Review the export targets and sandbox for the new Lean version first.' >&2
  exit 1
}

lake build Solution
lib="$PWD/.lake/build/lib/lean"
work=$(mktemp -d "$PWD/.lake/compare.XXXXXXXX")
trap 'rm -rf -- "$work"' EXIT

# Reuse the original inodes. Only compiled IR is unnecessary for proof export.
mkdir "$work/view"
(
  cd "$lib"
  find JanetCartan -type f \( -name '*.olean' -o -name '*.olean.server' -o -name '*.olean.private' \) \
    -exec cp -l --parents -t "$work/view" {} +
)

# Match compareIt and primitiveTargets in Lean 4.35.0's Lake/CLI/Check.lean.
python3 - <<'PY' > "$work/targets"
import json
from pathlib import Path

config = json.loads(Path("comparator.json").read_text())
if config["solution_module"] != "Solution": raise SystemExit("Unexpected solution module")
if "Quot.sound" not in config["permitted_axioms"]: raise SystemExit("Review quotient targets")
print("Quot", "Quot.mk", "Quot.lift", "Quot.ind", sep="\n")
print(*config["theorem_names"], *config["permitted_axioms"], sep="\n")
print(*"""Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble
Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat
List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam""".split(), sep="\n")
for name in config.get("definition_names", []):
    print(name)
PY
mapfile -t targets < "$work/targets"
prefix=$(lean --print-prefix)
lean_path=$(lake env printenv LEAN_PATH)
bwrap --ro-bind / / --tmpfs /home --tmpfs /root --tmpfs /run/user --tmpfs /tmp \
  --dir /tmp/home --dev /dev --proc /proc --clearenv --tmpfs /run --tmpfs /var \
  --ro-bind "$PWD" "$PWD" --ro-bind "$prefix" "$prefix" \
  --ro-bind "$work/view/JanetCartan" "$lib/JanetCartan" \
  --setenv LEAN_PATH "$lean_path" --setenv PATH "$PATH" --setenv HOME /tmp/home \
  --setenv LEAN_ABORT_ON_PANIC 1 --unshare-all --die-with-parent --new-session \
  --chdir "$PWD" "$prefix/bin/leanexport" Solution -- "${targets[@]}" > "$work/solution.ndjson"

sha256sum "$work/solution.ndjson"
lake comparator --solution-from-export "$work/solution.ndjson"
