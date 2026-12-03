# Lean replay

The library contains 2,303 original modules, including generated Lean certificate tables. It formalizes reductions, obstructions, bounded exclusions and checks of partial examples for the 3-by-3 semi-magic square of positive cubes. The existence of a square with nine distinct entries remains open. [Lean sources](lean/)

## Setup

Install Elan and make sure `lake`, Git and `curl` are on your path. [Elan installation](https://github.com/leanprover/elan)

Run these commands from the repository root.

```sh
lake exe cache get
env LEAN_NUM_THREADS=2 lake build
```

Elan selects Lean `v4.33.1` (commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`). The manifest pins Formal Conjectures at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and the remaining transitive dependencies. [Toolchain](lean-toolchain) · [Manifest](lake-manifest.json)

`lake exe cache get` downloads public Mathlib build artifacts. Lake can also build the pinned dependency sources, which takes substantially longer. The build rechecks the project sources and evaluates the shipped Lean certificates directly.

## What the default build checks

The default target builds 54 library modules, including imports, then checks the transitive axiom dependencies of 11 selected results. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. [Replay target](replay/Replay.lean)

- The equivalence of the upstream statement with an additive grid and with translated triples, and the known eight-cube partial square with its failed entry. [Additive grid](lean/AdditiveGrid.lean) · [Partial example](lean/ResearchClaims.lean)
- The first axial-gap obstruction through 3367, including the finite certificate, and the restriction on the number of distinct entries in any nonzero rational square. [Gap obstruction](lean/FirstAxialGap.lean) · [Distinct entries](lean/WholeSquareDistinctValueCounts.lean)
- The relative height bounds on primitive full grids from the outer slope denominators and from two projective Fermat-line coefficient triples. [Slope bounds](lean/WholeSquareOuterSlopeSharpGrid.lean) · [Two-line height](lean/WholeSquareHeronTwoLineHeight.lean)
- The degree-four rank-35 certificate and the jet identities at the finite off-J audit. [Rank](lean/WholeSquareOffJRank.lean) · [Jets](lean/WholeSquareOffJJets.lean)

Formal Conjectures provides the open theorem declaration. The reductions use its proposition through `type_of%`. Several other files formalize implications from named arithmetic or geometric hypotheses. The declarations state these hypotheses and the scope of each finite certificate.

For this release, the default target passed on x86-64 Linux. The direct `+WholeSquareHeronTwoLineHeight` build took 5 min 20 s with prebuilt dependencies and some local imports already compiled. The final default build took 32 s after the earlier stages had populated the local build outputs. Initial builds take longer.

To build a particular module and its imports, pass the basename with a `+` prefix. To request all modules in the library, use its Lake target.

```sh
env LEAN_NUM_THREADS=2 lake build +SparseGapCompletion
env LEAN_NUM_THREADS=2 lake build +WholeSquareRarityCalibration
env LEAN_NUM_THREADS=1 lake build SemiMagicCubes
```

`SparseGapCompletion` checks the larger axial-gap bound. `WholeSquareRarityCalibration` checks the paired closure counts with the shipped sparse difference certificates. The census target includes a long kernel calculation. This packaging replay sampled the default target, and the original audit records the paired closure checks. [Paired closure certificate](lean/WholeSquareRarityCalibration.lean) · [Original census audit](evidence/WholeSquareRarityCalibration.kernel.log)

The full target includes expensive finite computations. Reduce `LEAN_NUM_THREADS` to `1` when memory limits are tight. A single Lean process importing all of Mathlib can use several GiB of RAM.

## Historical checks and archived material

The original research has 916 `*.kernel.log` records. Source hashes in records without reported errors or `sorryAx` match 1,639 of the library files before packaging. For 1,380 of those files, a matching record also explicitly marks the module as being checked. The hash lists include dependency files, and axiom reports describe the named declarations they print. Older terminal transcripts and source comments describe some early checks. The original module names and proof bodies were preserved. Build comments in 20 modules now refer to this package, so those files have different source hashes.

The checked Conics revision appears in the later certificate audit. An earlier failed `WholeSquareArrangementConics` run used a different source hash. [Certificate audit](evidence/WholeSquareArrangementConicsCertificate.kernel.log)

The full-cap masked census uses `native_decide` for three arithmetic totals and relies on compiled evaluation. Its small-cap companion uses kernel reduction. [Full-cap census](lean/WholeSquareRarityMaskedCensusData.lean) · [Small-cap companion](lean/WholeSquareRarityMaskedCensusSmall.lean)

The archive holds the interrupted 42,000,000 tie-index extension and a generated round-13 input fragment. The library contains the checked smaller tie-index certificate and the round-13 module with the embedded inputs. [Archived Lean files](archive/lean/) · [Tie-index certificate](lean/WholeSquareTieIndexCertificate.lean) · [Round-13 certificates](lean/WitnessFixedSumFactor.lean)
