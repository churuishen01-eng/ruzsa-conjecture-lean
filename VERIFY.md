# Checking the statements and proof

## Inspect the specification first

[Challenge.lean](comparison/Challenge.lean) imports only Mathlib. Its three axiom declarations specify the propositions that the checker must find proved. No proof module imports the challenge. The declarations in the proof use divisibility of differences. For the congruence notation and positive steps see [Audit.lean](Audit.lean). The growth conditions use the extended nonnegative real limsup, so an unbounded sequence of roots cannot satisfy the strict inequality. The value at index zero does not affect the limsup.

## Reproduce the comparison

On Linux, use the pinned Lean 4.37.1 distribution with `leanexport`, `con-leche`, Git, Bash and the Mathlib revision in [lakefile.toml](lakefile.toml). From the project root, run

```sh
lake exe cache get
lake env bash comparison/compare.sh
```

The [script](comparison/compare.sh) builds the challenge and the standalone proof separately in a temporary directory. It exports each set of three declarations with dependencies, then runs `con-leche --verified --jobs=4 --compare Challenge.ndjson RuzsaStandalone.ndjson`. Allow at least 1 GiB of temporary disk space beyond the Lean and Mathlib installation. Generated exports are removed when the script exits.

The [local comparison log](comparison/compare.log) records a run with Lean 4.37.1 on Linux, using the existing Mathlib build at Git revision `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. The script was invoked directly with the toolchain on PATH and the cached dependency paths on LEAN_PATH. It freshly compiled both inputs. The checker accepted 74,200 declarations on the solution side and justified each of the three named targets. The proof reports only `propext`, `Classical.choice` and `Quot.sound`.

## Other records

The [modular build](verification/buildC.log), [axiom report](verification/auditC.log), [statement checks](verification/statement.log), [Nanoda](verification/nanodaC.log), [con-ron](verification/con-ron.log) and [con-leche](verification/con-leche.log) logs are from the earlier project verification. The external checkers in that run used one common export. [Tool versions](verification/versions.txt) and [commands](verification/README.md) are provided. A separate lean4lean attempt ran into a format incompatibility and is excluded from successful checks.

For file integrity run `sha256sum -c SHA256SUMS` on the unmodified archive contents. Checksums detect file changes. Independent reviewers should verify the interpretation of the mathematical statement, the build and the proof separately.


## Recheck of the modular proof

The [rebuild log](verification/recheck/fromzip.log) covers the proof modules from a fresh extraction of the original source package. The modular export was compared with [a second specification](verification/recheck/CheckerInput.txt) by [con-ron](verification/recheck/con-ron-compare.log) and [con-leche](verification/recheck/con-leche-compare.log). Both logs report all three targets justified. These are local runs. The proof modules and pinned dependency files are unchanged from that package.

To reproduce after building the project on Linux, use a fresh checkout and run the following from its root. Keep the specification separate from the solution.

~~~bash
set -eu
tmpdir=$(mktemp -d)
cp verification/recheck/CheckerInput.txt "$tmpdir/TargetSpecification.lean"
lake env bash -c '
set -eu
out="$1"
targets=(Ruzsa.primary_pseudo_polynomial Ruzsa.ruzsa_conjecture Ruzsa.ruzsa_sharpness)
leanexport Ruzsa -- "${targets[@]}" > "$out/targets.ndjson"
cd "$out"
lean -o TargetSpecification.olean TargetSpecification.lean
LEAN_PATH="$PWD:$LEAN_PATH" leanexport TargetSpecification -- "${targets[@]}" > specification.ndjson
con-ron --verified --jobs=3 --compare specification.ndjson targets.ndjson
con-leche --verified --jobs=3 --compare specification.ndjson targets.ndjson
' bash "$tmpdir"
~~~
