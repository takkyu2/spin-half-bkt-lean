# Verification and Reproduction

[Overview](../README.md) · [Independent specification](../Challenge.lean) ·
[Proofs](../Solution.lean) · [Proof guide](Proof.md) ·
[Module guide](Modules.md) · [Verify log](verification/verify.log) ·
[Compare log](verification/compare.log) ·
[Palomar static log](verification/registry.log) ·
[Input manifest](verification/sources.sha256)

This document records the complete Linux x86-64 verification executed on
2026-12-26 UTC (`14:29:20` to `14:39:35` UTC) together with the post-packaging
integrity checks and `PalomarSubmission` static validation on this standalone
repository.

## Observed timings and resource usage

A single clean build and full declaration audit
([`scripts/verify.sh`](../scripts/verify.sh), `VERIFY_JOBS=4`, one thread per
Lean worker, building all 572 buildable modules into an empty output directory
excluding any development `.lake/build/lib/lean` artifacts) was followed
immediately by dual-kernel export verification inside `bubblewrap`
([`scripts/compare.sh`](../scripts/compare.sh)).

| Run | Exit code | Wall time | Peak process-tree RSS | Peak process-tree PSS |
| --- | ---: | ---: | ---: | ---: |
| [`verify.sh`](verification/verify.log) | 0 | 437.359 s | 7.532 GiB (`7,898,276` KiB) | 6.990 GiB (`7,329,653` KiB) |
| [`compare.sh`](verification/compare.log) | 0 | 163.956 s | 4.066 GiB (`4,263,328` KiB) | 3.977 GiB (`4,170,419` KiB) |

In the `compare.sh` run, `con-ron --jobs=2 --verified` accepted all **60,116**
exported declarations (including reachable Mathlib and Lean core declarations)
within a `16.552 s` sampling window (peak RSS `476,548` KiB), followed by
Lean's default kernel (`leanchecker`) accepting the solution within a
`106.053 s` sampling window (peak RSS `842,076` KiB), ending with
`Your solution is okay!`.

[`scripts/record.py`](../scripts/record.py) sampled only the launched process
and its descendants at approximately `1.5 s` intervals, recording RSS, PSS, and
CPU time per process in
[verify.json](verification/verify.json) / [verify.jsonl](verification/verify.jsonl)
and
[compare.json](verification/compare.json) / [compare.jsonl](verification/compare.jsonl).
Aggregate RSS counts shared pages once per process; aggregate PSS is reported
over samples where every process exposed `smaps_rollup`. Short sub-interval
peaks can lie between samples, and per-kernel windows bracket appearance and
disappearance samples. Absolute host paths were replaced by `$PROJECT` and
`$HOME` in the saved logs.

## Standalone packaging updates after the timed run

The timed logs above were recorded on the pre-packaging source snapshot
(`lean-sha256`: `74508ae17355b803bb4bfbb1ce49660515fda03e1d9be5b4fc11448c33f62283`,
`inputs-sha256`: `a3479c8d4361c23bae105c5514bc0d8aebbc7987cc1ea088a1e4fdcbe5b57208`,
`585` verification inputs and `1,966,876` bytes before final documentation and
release metadata). Standalone packaging for public release and Palomar
submission made only strictly non-mathematical updates:

1. **Four one-line Lean module-header comments only:** cleaned single-line
   `/-! ... -/` comments in `QXY/ProductLimit.lean`, `QXY/Far.lean`,
   `QXY/FourPoint.lean`, and `Half/Tangent.lean` so no comment references
   external note numbers or files outside this repository. Comment-stripped
   comparison confirmed that 100% of executable Lean code, definitions,
   theorem statements, and proof terms across all 574 `.lean` files remain
   byte-for-byte identical to the VM-verified build.
2. **Release metadata and English documentation:** updated
   [`formalization.yaml`](../formalization.yaml) to v0.4 provenance referencing
   the companion public repository `quantum-bkt-lean` (`relationship: "adapts"`),
   added [`CITATION.cff`](../CITATION.cff) and
   [`.github/workflows/palomar-preflight.yml`](../.github/workflows/palomar-preflight.yml),
   extended `SUPPORT` and metadata checks in [`scripts/check.py`](../scripts/check.py),
   and replaced the Japanese documentation with the English suite
   (`README.md`, `docs/Proof.md`, `docs/Modules.md`, `docs/Verification.md`).
3. **Post-packaging offline verification:** on the final standalone tree,
   `python3 -B scripts/check.py --manifest`, `sha256sum -c` on
   [docs/verification/sources.sha256](verification/sources.sha256),
   `python3 -B scripts/series.py`, and the `PalomarSubmission` static validator
   ([docs/verification/registry.log](verification/registry.log)) all passed.

## Scope of verification checks

1. **Static source and metadata audit.**
   All 574 `.lean` files (`52,813` physical lines) begin with `module`, contain
   zero `sorry` or `native_decide` tokens, and stay well below Palomar's
   `10,000`-line per-file cap. The longest file is
   [`Challenge.lean`](../Challenge.lean) at **282 physical lines** and
   **14,212 bytes** (within Palomar's preferred `300`-line / `32` KiB review
   surface), importing only 7 pinned `Mathlib.*` submodules.
2. **Isolation of the independent specification.**
   [`Challenge.lean`](../Challenge.lean) and
   [`Half/Definitions.lean`](../Half/Definitions.lean) independently construct
   the model definitions in identical order from the same `Mathlib.*` imports.
   [`Challenge.lean`](../Challenge.lean) introduces twelve `private axiom Goal.*`
   declarations passed directly to twelve public theorems of identical types;
   [`Solution.lean`](../Solution.lean) never imports `Challenge.lean` and none
   of the twelve `Goal.*` declarations exists in `Solution`'s environment.
3. **Full local declaration and axiom audit.**
   [`Axioms.lean`](../Axioms.lean) confirmed that all twelve public targets
   depend solely on `[propext, Classical.choice, Quot.sound]`.
   [`scripts/Interface.lean`](../scripts/Interface.lean) loaded `Challenge` and
   `Solution` into separate environments forked from the same pinned Mathlib
   input, audited all **571** solution modules and all **8,747** local kernel
   declarations in `Solution` (including **6,804** theorems and **1,745**
   definitions, plus 10 recursive implementation helpers and 1 constructor-index
   helper verified disjoint from the logical dependency closure), audited all
   **89** model declarations in `Challenge` (20 theorems and 69 definitions),
   verified isolation of all 12 `Goal.*` declarations, and checked exact type
   and dependency agreement via `Lake.Check.compareAt` and
   `Lake.Check.checkAxioms`.
4. **Dual-kernel Lake Comparator replay.**
   [`scripts/compare.sh`](../scripts/compare.sh) verifies that
   [`comparator.json`](../comparator.json) omits `external_kernels`, validates
   the `con-ron` binary SHA-256 against `PalomarSubmission`'s
   `checker-revisions.json`, writes a temporary config enabling
   `con-ron --jobs=2 --verified`, and runs `lake comparator` inside
   `bubblewrap` so both `con-ron` and Lean's default kernel independently accept
   all twelve targets.

## Independent exact rational series check

[`scripts/series.py`](../scripts/series.py) performs an independent,
deterministic exact rational enumeration of all closed directed hop words on
the $4 \times 4$ and $5 \times 5$ tori through degree $5$ in $b = \beta J$,
with no randomization or imaginary-time discretization. No Lean module reads
this script. Because $Z_N(0) / 2^{N^2} = 1 + N^2 b^2 / 8 + O(b^4)$ while all
response numerators begin at degree $\ge 4$, dividing by $Z_N(0)$ introduces no
denominator correction through degree $5$:

| Period and degree | Contributing closed words | $[b^k] Z_N(0) / 2^{N^2}$ | $[b^k] U_N = [b^k] d_N$ | $[b^k] F_N(q)$ (allowed $N q \in 2\pi\mathbb{Z}$) |
| --- | ---: | ---: | ---: | ---: |
| $N = 4,\thinspace k = 4$ | 11,584 | $49/24$ | $1/32$ | $(3 - \cos q) / 64$ |
| $N = 5,\thinspace k = 4$ | 28,300 | $3725/768$ | $0$ | $(1 - \cos q) / 64$ |
| $N = 5,\thinspace k = 5$ | 2,400 | $5/256$ | $5/512$ | $5/512$ |

Thus $[b^4]\thinspace (F_N(q) - U_N) = (1 - \cos q) / 64 > 0$ for both $N = 4$
and $N = 5$ at every allowed lattice momentum $N q \in 2\pi\mathbb{Z}$ with
$q \not\equiv 0 \pmod{2\pi}$, verifying the signs, total-angle $1/N$
normalization, and $J/2$ directed-hop prefactor.

## Pinned environment and input fingerprints

| Item | Checked value |
| --- | --- |
| Linux verification host | x86-64 Linux, Python `3.12.3`, `bubblewrap` `0.12.0` |
| Lean | `leanprover/lean4:v4.36.0`, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` |
| Mathlib | `v4.36.0`, commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| Palomar `con-ron` (`v4.37.0-rc2`) SHA-256 | `ef7244959fe53aa85dfab5ce08ae0d53c3830f24258871620c8c10957287d5de` |
| Apache-2.0 [`LICENSE`](../LICENSE) SHA-256 | `cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30` |
| `lean-sha256` (574 Lean files, final standalone tree) | `44e23e4aa0b63e5d913720576339db5eecb91aabf034be26a7034771949f56dd` |
| `inputs-sha256` (587 verification inputs, final tree) | `79053a8ba00aaf28945bf7d8ab9c10bb350dcfdd81b5c88d18dffe3560c436aa` |
| `lean-sha256` (pre-packaging Linux VM timed run) | `74508ae17355b803bb4bfbb1ce49660515fda03e1d9be5b4fc11448c33f62283` |
| `inputs-sha256` (pre-packaging Linux VM timed run) | `a3479c8d4361c23bae105c5514bc0d8aebbc7987cc1ea088a1e4fdcbe5b57208` |
| Lean source inventory | 574 files (`52,813` lines), all starting with `module`, longest `Challenge.lean` (`282` lines, `14,212` bytes) |

## PalomarSubmission static checks

Against [`PalomarRegistry/PalomarSubmission`](https://github.com/PalomarRegistry/PalomarSubmission/tree/e6254aed82dfc3bace3b4a7109c2c29a1cca56e8)
at commit `e6254aed82dfc3bace3b4a7109c2c29a1cca56e8`, we ran
`load_formalization_metadata`, `normalized_provenance`, live ORCID record
validation (`2026-12-26T17:35:04Z`), `load_comparator_config`,
`repository_license_file`, `supported_toolchain`, `manifest_packages`, and
`inspect_lean_sources`. As recorded in
[docs/verification/registry.log](verification/registry.log), all static checks
passed (`v0.4`, `source-based`, `substantive-development`, 12 targets, 3
standard axioms, no `external_kernels`, verbatim Apache-2.0 `LICENSE`, 9 pinned
packages, 574 `module` Lean files, `Challenge.lean` at 282 lines / 14,212 bytes
with 7 `Mathlib.*` imports).

## Reproducing the verification

To check all 587 recorded input digests offline without invoking Lean:

```bash
python3 -B scripts/check.py --manifest
sha256sum -c --quiet docs/verification/sources.sha256
```

To reproduce the full clean verification and dual-kernel comparison on a Linux
x86-64 host with `elan`, `bubblewrap`, and Palomar's `con-ron` installed
(`/opt/palomar/bin/con-ron` and `/opt/palomar/PalomarSubmission/checker-revisions.json`):

```bash
set -euo pipefail
export PATH="$HOME/.elan/bin:/opt/palomar/bin:/usr/local/bin:$PATH"
export LEAN_NUM_THREADS=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
export MKL_NUM_THREADS=1 PYTHONHASHSEED=0 GIT_OPTIONAL_LOCKS=0
lake exe cache get
out=.lake/audit/reproduction
VERIFY_JOBS=4 python3 -B scripts/record.py verify "$out"
python3 -B scripts/record.py compare "$out"
```

Note that `scripts/record.py` launches `scripts/verify.sh` directly, so no
second manual run is needed. Hosted Palomar runner timings, cold dependency
downloads, and registry acceptance decisions are outside the scope of this
local self-assessment.
