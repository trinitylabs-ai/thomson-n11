# Pair cap for eleven points

This directory supplies a standalone Lean proof of the pair-cap price table and its geometric consequence for the Thomson problem. It is an additive package for [the base revision](https://github.com/trinitylabs-ai/thomson-n11/tree/8e793e7d6a3475b97df80b35b3e365277f9e4783). It leaves the existing global assembly and its build targets unchanged.

## Exact scope

[PairOnly.lean](core/PairOnly.lean) proves two declarations in `Thomson.Radix.PairPaid`.

* `prices` supplies `Thomson.CapChain.PhysicalPrices Thomson.DelaunayHandoff.comparisonU`. This is the type of the `caps` field of `Assembly.ExteriorReceipts`.
* `pair_cap` applies the base theorem `CapChain.pair_cap_of_stationary`. For eleven distinct points on the unit sphere, assuming stationarity and energy at most `40596450508190617 / 10^15`, every pair with indices `i < j` has dot product strictly below `5667263 / 10000000`.

There is no conclusion here about arbitrary nonstationary inputs. This release does not finish the covering-radius conversion, root bands, exterior graph proofs or an unconditional global theorem. Some shared source modules import earlier project-wide definitions and the existing global assembly. Check the axiom reports for the two specific declarations above. The base project has other declarations using native checks.

## Check the package

From the repository root with Python 3.9 or later and standard-library XZ support, run

```sh
python3 -B pair-cap/replay.py check --repo .
python3 -B pair-cap/replay.py check --repo . --sample
```

The first command checks the pinned project, the full local import closure, all source and literal member hashes, and the references to the regenerated data. The second also regenerates three sums for one four-column input and checks their hashes. These checks inspect files and prior evidence. Only a Lean rebuild checks the proof again.

To inspect the complete extracted source and input tree, choose a new directory on a volume with sufficient space.

```sh
python3 -B pair-cap/replay.py unpack --work ../pair-cap-inspect
```

## Rebuild from source

Use a clean checkout with the pinned Lean project and its Lean 4.29.1 toolchain. Set up Mathlib as described in the base project. Allow at least 8 GiB of additional disk space for the pair-cap build, on top of the base project and its dependencies. This estimate includes the extracted inputs and newly compiled modules. The program uses Python integers by default. For a full run, installing `gmpy2` in the active Python environment is strongly recommended for the 10.8-million-bit squares. The kernel still checks the resulting identities.

```sh
(cd lean && lake build ThomsonN11)
python3 -B pair-cap/replay.py build --repo . --work ../pair-cap-clean-build
```

The build creates a new directory and refuses to reuse a previous one. It orders modules by imports, regenerates each batch of temporary literals, compares every sum to its pinned hash, invokes Lean serially and checks the two axiom lists. Full output goes to `build.log` in the chosen directory. A failed command or a hash mismatch must be resolved before claiming a successful rebuild. No SDP solver, original floating-point arrays, research database or precompiled pair-cap objects are required.

## What to review

1. Check the theorem statement against the base [CapChain.lean](../lean/src/CapChain.lean). Follow `allRows` through [CapWaveDone.lean](core/CapWaveDone.lean) to the price table. The strict inequality uses the exact rational threshold.
2. Inspect how [PairModelRouteFast.lean](core/PairModelRouteFast.lean) connects the same input columns to three projections. The routing tables and numeral readers supply data. The coefficient identities are proof obligations. For U6, the A arm uses its earlier scale and two joins multiply the sum of squares by four. The E and G arms use the larger scale directly. See `PairModelRouteUnion6A.lean` in the extracted sources.
3. Check [the original Lean output](evidence/kernel.txt). For both declarations, the reported axioms are `propext`, `Classical.choice`, and `Quot.sound`. The earlier independent review checked records and dependencies. It did not rebuild the full package.

## Contents and provenance

* [manifest.json](manifest.json) records the exact project inputs, module imports, source hashes, archive members and regeneration parameters.
* `core/` exposes 227 source modules. The remaining 4,691 modules are stored losslessly in `packs/source-*.tar.xz`. Extraction restores one flat module directory.
* `packs/fixed-*.tar.xz` contains 1,000 referenced binary literals, including the first 77 four-site columns. `packs/invoice-*.tar.xz` holds the other 14,175 columns across 344 temporary batches.
* The input pins cover all 14,252 four-site columns across 348 batches. The temporary values were recovered from compiled numeral literals only when they matched the original, pre-existing SHA-256 digests. The regenerated 1,032 sums are also pinned. No compiled object is shipped.
* [build.json](evidence/build.json) identifies the earlier successful kernel check and independent review. Its original source, object and log hashes are provenance data. The digest of the excerpt in this package is recorded separately in `SHA256SUMS`.
* SHA-256 detects changes relative to the selected snapshot. It does not establish the mathematics or authenticate an untrusted publisher.

This package uses the [repository license](../LICENSE).
