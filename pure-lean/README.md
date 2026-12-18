# Lean certificates for N = 11

This branch collects the completed pair cap, covering radius and Delaunay
graph work on top of revision `8e793e7d6a3475b97df80b35b3e365277f9e4783`.
The supplemental build includes Root shell through 0.731624375 and the
second moment and 40 registered graphs. The base project and its release
build targets are unchanged.

## Conditional optimality and uniqueness

[N11Challenge](graphs40/N11Challenge.lean) defines `CompleteTarget` for every
collision-free tuple of eleven points on the unit sphere. Equality of
Coulomb energies with the candidate is equivalent to a single orthogonal
map and a permutation. Reflections are included.

[Complete731Pack40](graphs40/Complete731Pack40.lean) proves existence and
uniqueness of the chart parameter and admissibility without graph assumptions.
The final theorem `Thomson.N11Challenge.thomson_eleven_complete40` still
requires the exclusions for G725 and G1155 (`Plain`) and G724 and G726
(`RowsFor` with `SiteCuts`). Together they place every competitive tuple
within the closed radius 1170599/1600000. Only this endpoint can enter the
last band of the earlier uniqueness theorem, and the checked shell covers it.

## Graph pack 40

[Global731Pack40](graphs40/Global731Pack40.lean) adds G426.
[Pack40](graphs40/Pack40.lean) checks the partition into 40 certified
and 4 remaining graphs. The conditional theorem uses the same S₂,
pure covering rows and closed root band through 1170599/1600000.
Every new graph module is saved separately.

## Graph pack 39

[Global731Pack39](graphs39/Global731Pack39.lean) adds G682.
[Pack39](graphs39/Pack39.lean) checks the partition into 39 certified
and 5 remaining graphs. The conditional theorem uses the same S₂,
pure covering rows and closed root band through 1170599/1600000.
Every new graph module is saved separately.

## Graph pack 38

[Global731Pack38](graphs38/Global731Pack38.lean) adds G727.
[Pack38](graphs38/Pack38.lean) checks the partition into 38 certified
and 6 remaining graphs. The conditional theorem uses the same S₂,
pure covering rows and closed root band through 1170599/1600000.
Every new graph module is saved separately.

## Graph pack 37

[Global731Pack37](graphs37/Global731Pack37.lean) adds G1169.
[Pack37](graphs37/Pack37.lean) checks the partition into 37 certified
and 7 remaining graphs. The conditional theorem uses the same S₂,
pure covering rows and closed root band through 1170599/1600000.
Every new graph module is saved separately.

## Graph pack 36

[Global731Pack36](graphs36/Global731Pack36.lean) adds G853.
[Pack36](graphs36/Pack36.lean) checks the partition into 36 certified
and 8 remaining graphs. The conditional theorem uses the same S₂,
pure covering rows and closed root band through 1170599/1600000.
Every new graph module is saved separately.

## Graph pack 35

[Global731Pack35](graphs35/Global731Pack35.lean) adds G854.
[Pack35](graphs35/Pack35.lean) checks the partition into 35 certified
and 9 remaining graphs. The conditional theorem uses the same S₂,
pure covering rows and closed root band through 1170599/1600000.
Every new graph module is saved separately.

## Graph pack 34

[Global731Pack34](graphs34/Global731Pack34.lean) adds G963.
[Pack34](graphs34/Pack34.lean) checks the partition into 34 certified
and 10 remaining graphs. The conditional theorem uses the same S₂,
pure covering rows and closed root band through 1170599/1600000.
Every new graph module is saved separately.

## Graph pack 33

[Global731Pack33](graphs33/Global731Pack33.lean) adds G257.
[Pack33](graphs33/Pack33.lean) checks the partition into 33 certified
and 11 remaining graphs. The conditional theorem uses the same S₂,
pure covering rows and closed root band through 1170599/1600000.
Every new graph module is saved separately.

## Graph pack 32

[Global731Pack32](graphs32/Global731Pack32.lean) adds G486.
[Pack32](graphs32/Pack32.lean) checks the partition into 32 certified
and 12 remaining graphs. The conditional theorem uses the same S₂,
pure covering rows and closed root band through 1170599/1600000.
Every new graph module is saved separately.

For G486, the shared price banks precede the independent face proofs.
The 37 `Fine.replay` checks run separately. The other 17 faces reuse
the polar proofs in five groups. Only the import boundaries have changed.
[AfterVerifiedGraphs](graphs32/AfterVerifiedGraphs.lean) subtracts a
verified set of registered cells from the three earlier graph hypotheses.

## Initial S₂ theorem at radius 1170599/1600000

[Global731Pure](s2/Global731Pure.lean) supplies the previously conditional
covering rows using [Ceilings](src/CapCeil/Ceilings.lean). It imports the
[S₂ bound](s2/Global731S2.lean), which proves `harmonic2 p ≤ 0.1199` for
collision-free unit configurations below the energy and pair ceilings.
[G172](s2/Join172.lean) brings the graph count to 31. The new theorem
`Thomson.R731.global731Pure` needs no root band above 0.731624375.

The following [graph assumptions](s2/Global731.lean) remain.

* `Plain nine` covers 257, 426, 486, 682, 727, 853, 854, 963 and 1169.
* `Plain plainLarge` covers 725 and 1155.
* `RowGraphs` covers 724 and 726 with the derived site cuts.

The [prior run](https://github.com/trinitylabs-ai/thomson-n11/actions/runs/50212485181)
supplies 7,398 reusable shell and graph modules. The plan adds 893 sources
under `s2/` and preserves all 16 earlier axiom checks within the 24 final
checks. The new stage checkpoints at eight modules or after 60 seconds,
whichever comes first at a module boundary. Heavy proofs and the final
assembly have individual checkpoints. A single proof can take longer.

Four-site proofs use 3,631 columns and 235 fixed literals stored in
`shell/hints-0044.xz` through `shell/hints-0047.xz`. The existing
[Pair cap code](../pair-cap/replay.py) reconstructs 261 sums for 87 invoices.
Every literal, including each reconstructed sum, has its own SHA-256 in
the plan. The Lean elaborators read natural numbers. The kernel checks
the identities that use them.

## Earlier 30-graph interface

[Graph30Joint](graphs30/Graph30Joint.lean) imports the shell and [Pack30](graphs30/Pack30.lean).
`Thomson.Graph18.Joined.global_after30` requires the closed
root band [1170599/1600000, 37/50] and `GraphObligations remaining14`.
It uses the pair and covering bounds and does not invoke the 46 conditional
face inequalities in the older interface.

* Fourteen graphs are impossible under registration (the original twelve plus G126 and G530).
* Sixteen graphs have strict energy bounds (G99, G100, G127, G171, G191, G265, G266,
  G269, G272, G438, G460, G610, G631, G634, G702 and G964).
* The remaining graph IDs are 172, 257, 426, 486, 682, 724, 725, 726, 727, 853,
  854, 963, 1155 and 1169. The partition and reduction are checked in Lean.

The CI plan adds 36 graph sources and one joint module. Their shared
dependencies are checked in the base job. Twelve parallel jobs check the
independent imports, and the last job checks Pack25, Pack29, Pack30 and
Graph30Joint. Each new graph module has an individual checkpoint. The
final import checks 16 declarations including the nine prior targets.

## Earlier interfaces

| Entry point | Result and assumptions |
| --- | --- |
| [PairOnly](../pair-cap/core/PairOnly.lean) | `Thomson.Radix.PairPaid.prices` supplies the physical prices. For collision-free, stationary unit configurations with energy at most `comparisonU`, every distinct pair has dot product strictly below 5667263/10000000. |
| [Ceilings](src/CapCeil/Ceilings.lean) and [RadiusFinal](src/RadiusFinal.lean) | The nine covering windows certify `physical_rows`. For the same competitors the covering radius exists and is strictly below 103/2 degrees. Window 8 reuses the base proof. |
| [Next](src/Next.lean) | `Thomson.Graph18.twelve_closed` excludes the registered cells for IDs 0, 18, 20, 45, 78, 79, 101, 259, 260, 271, 962 and 966, subject to the physical registration assumptions. |
| [Link18](src/Link18.lean) | The older shared dual for 13 graphs requires 46 face support inequalities. Pack30 supersedes this route. |
| [Joint](Joint.lean) | `Thomson.Price13.global_after_caps` supplies both cap inputs to the graph assembly. Its hypotheses still include the root bands, 46 face inequalities and the other 19 graphs. |

These results do not constitute an unconditional pure Lean proof of the global theorem. The axiom checks apply to the displayed declarations. Some unrelated declarations in the original base project use native computation. The nine early graph helper modules are also checked individually. Their declarations occur in consolidated form in GraphSeven and should not be imported alongside it.

## Replay

The [pair package](../pair-cap/README.md) contains 4,918 Lean modules, a literal decoder and the packed inputs for the 344 groups of regenerated sums. The [inventory](inventory.json) covers 61 graph modules and 819 covering and integration modules. [Window data](windows.json) records the source sets, assumptions and reported margins. The six unmodified base modules downstream of the new Cap3Geom are rebuilt with it. Files under `src/CapCeil` replace selected modules only in the isolated output directory.

Use Python 3.10 or newer with XZ support. Install gmpy2 for faster generation of integer inputs. The integrity check validates the pinned base sources, imports, literal hashes and one sample of generated sums. It does not run Lean.

```sh
(cd pair-cap && sha256sum --check --quiet SHA256SUMS)
python3 -B pure-lean/rebuild.py check
```

Install Lean 4.29.1 and prepare the base as described in the [project instructions](../docs/REPRODUCING.md). In a clean checkout, the following builds the supplements in an empty directory outside the checkout. No local research database or mathematical solver is used.

```sh
(cd lean && lake exe cache get && lake build ThomsonN11)
python3 -Bu pure-lean/rebuild.py all --work ../proof-output --jobs 1
```

To use independent jobs, run the stages `graphs`, `radius` and `pair`, each with the same work root, followed by `join`. Each stage creates its own output folder and refuses to overwrite an earlier run. The last stage consumes only the three output trees and the pinned base dependencies. It checks the printed axiom sets for the joint theorem, graph exclusions, pair cap and covering radius against propext, Classical.choice and Quot.sound. Inspect the per-module logs under the work root. The [branch workflow](../.github/workflows/pure-lean.yml) rebuilds the supplemental sources on clean runners, reusing only the pinned base build and Mathlib.

The [local axiom report](Joint.axioms.txt) was produced on 2026-12-16 using Lean 4.29.1 with the previously checked local imports. That run checked the new Joint file. Only a successful build from the branch establishes that the package can be rebuilt independently.

## Incremental runs on the proof branch

The branch workflow caches the Linux Lean objects in four separate groups.
The initial graph and pair objects come from the successful jobs of
[the original clean run](https://github.com/trinitylabs-ai/thomson-n11/actions/runs/49851286073).
A still-running job is allowed to finish. Import requires its pinned input
fingerprint, commit, job ID, successful conclusion, artifact SHA-256 and an
exact list of regular object files. The joint job checks all three artifact
indexes and re-reads the public axiom reports even on a full cache hit.

The radius job publishes a separate checkpoint for each 50 modules in
a deterministic topological order. The 16 disjoint groups cover modules
1 through 800. The last 24 complete the ordinary 824-module radius cache.
A rerun restores available groups using the same full input fingerprint,
checks the per-module hashes and imports, and recompiles missing objects.
A group is uploaded only after the Lean checks for its entire prefix pass.
The workflow checks remote availability before starting the next group.
These temporary keys start with `n11-radius-part-v1-`. Only the complete
`n11-olean-v1-` groups can be used as inputs to the joint job.
Use **Re-run failed jobs** on this workflow to recover after a runner loss.
An eviction may require rebuilding more than one group.

Every entry records a module's input fingerprint and object SHA-256. Inputs
include the pinned base and toolchain, source and transitive imports. A missing
or damaged object invalidates its dependents within the group. Source changes
also propagate through the join. Changes to the literal packs or generator
conservatively invalidate the pair group. If the compilation flags or trust
policy change, bump the cache format and retire the original seed keys.

To add downstream self-contained root shell proofs, use new, uniquely named
flat modules under `pure-lean/root/` with one ordinary import per line. They
are checked in the join job. Import their entry point in `Joint.lean` to
actually use them. Adding files does not discharge any hypothesis by itself.
External input files and custom elaborators require explicit build rules and
input hashes before use. The existing three groups have independent keys.
Job summaries report reused and rebuilt module counts.

Only trusted branch jobs should populate caches. Caches may expire or be
evicted. For an independent uncached check use the `rebuild.py all` command
above. Run `python3 -B pure-lean/test_ci_cache.py` to check invalidation.

## Earlier Root shell and current checkpoint policy

The original shell build checked 7,360 modules and the `ShellJoint` adapter. The Lean
theorem `Thomson.Price13.checked_prefix731624375` covers the closed band
[1/10000, 1170599/1600000] under the competition hypotheses. The upper
endpoint is exactly 0.731624375. The proof shares the physical price
bounds across bands and retains the previous 0.69 theorem interface.

`Thomson.DelaunayHandoff.RootCover.inner731624375` joins the band to the
physical core interface. It bounds the energy of competitive configurations
outside the core and within this radius. The conditional global implication
`Thomson.Price13.global_after_prefix731624375` still requires the closed
band [1170599/1600000, 37/50], the 46 face support inequalities and the
remaining graph groups of 4, 11 and 4.

The [successful 0.731624375 run](https://github.com/trinitylabs-ai/thomson-n11/actions/runs/50192352151)
supplied the predecessor for the 30-graph build. Its keys match all 7,361 Root
modules including ShellJoint. The CI logs
report actual reuse and repeat the axiom checks after the final import.

The supplemental workflow first verifies the unchanged upstream groups.
It then checks a common foundation, 12 disjoint groups and a final join.
`shell/plan.json` identifies exact module sources, imports, lane assignments
and integer inputs. The hint packs concatenate the binary literals listed
in each pack's `ids` in that order. SHA-256 checks bind both the individual
literals and the compressed streams. Only the inputs required by a job
are unpacked. Lean 4.29.1 checks the proof terms. The last job imports the
checked join and repeats the exported axiom checks even on a full hit.

* On a runner timeout, use **Re-run failed jobs**. For the earlier shell modules the end job checkpoints
  after 5 modules or 60 seconds. The other jobs checkpoint after 25 modules
  or 240 seconds. Both stop at the first module boundary reaching either
  limit. S₂ uses the shorter limits described at the top of this file.
  A failed or incomplete invocation never
  enters a checkpoint. Same-run deltas are retained for 7 days.
* A completed lane also publishes an indexed export for 30 days. On the
  successful predecessor checkout run
  `python3 -B pure-lean/root_seed.py RUN_ID FULL_COMMIT_SHA` to pin its
  exports before adding the next band. Commit `pure-lean/root_seed.json`
  with the extension. Reuse is restricted to a successful push workflow
  in this repository on the supplemental branch. The pin binds the exact
  run, commit, plan and artifact digests. Module keys cover the Lean
  base, build policy version, source, direct integer inputs and transitive
  imports. Shard assignment and commit ID do not enter those keys.
  An expired or invalid pin fails closed. For a cold root run omit the pin.
  Bump the root format version on incompatible build or trust changes.

The Root jobs page through the complete run artifact list. A large run
can have more than 400 artifacts. Each download has to match the run,
commit, expected filename and SHA-256 before the normal module checks.

The original `rebuild.py all` command checks only upstream groups. The
additional root jobs use `root_check.py` and the same upstream manifests.
Run `python3 -B pure-lean/test_root_check.py` to exercise checkpoint
invalidation, origin checks and batch limits without a large build.
