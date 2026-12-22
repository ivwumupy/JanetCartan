# Verifying local isometric embeddings

[Challenge.lean](Challenge.lean) states the existence part of
[Theorem 1.1](https://hexagonmath.org/pdf/2610.00378v4#page=2) using Mathlib alone.
It covers metrics on the manifold or on an open neighborhood. It leaves
optimality and conformal embeddings outside the check. The two intentional
`sorry` placeholders mark the goals. [Solution.lean](Solution.lean) proves
them using the existing theorems.

## Run

From a trusted Linux checkout with Elan, Bash, Bubblewrap and unprivileged
user namespaces, run `./verify.sh`. Optionally run `lake exe cache get` first.
The default build stays unchanged. Allow days for a full replay.

If `leanexport` hits the host's memory mapping limit, use
`./verify.sh --low-maps` (Lean 4.35.0, Python 3, GNU coreutils and findutils).
This builds Solution outside the sandbox and hard-links compiled modules
without optional IR into a read-only export view. Review the checkout and
export step since Comparator cannot authenticate a supplied export.

Comparator compares statements, permits only `propext`, `Classical.choice`
and `Quot.sound`, and replays dependencies in Lean's default kernel.
The specification is independent. Review its mathematical meaning separately.

## Recorded result

At `bfbed1e1b5b191c0932f05b597406dc6e9374db1` we stopped replay manually
at about 148 GiB RSS during `imageChannel_eq_of_measurement_support`.
**Only the run with the separate pointwise proof fix passed.**
That run used the low-mapping export and a checker with timing logs added
to Lean 4.35.0. This script uses the installed checker.

| Logged run | Result |
| --- | --- |
| Environment | Ubuntu 22.04 x86-64, Mathlib v4.35.0, Bubblewrap 0.6.1 |
| Comparator time excluding solution build and export | 123 h 20 min 43 s |
| Largest sampled checker RSS | 82.4 GiB |
| Project build / export | ~30 GiB / 3.8 GiB |
| Kernel calls | 115,167 plus post-checks, exit 0 |
| Export SHA-256 | `11c6ac701b91683fc9c3e03775bc796973bb4c09ac2ea188e118c053a83c2d52` |
