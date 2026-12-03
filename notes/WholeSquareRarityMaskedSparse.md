# Ordinary-kernel denominators for the two masked faces

The original caps are \(K=180\) and \(h_8\le700\), with the same primitive, positive eight-position selection and unit root spacing as in the masked census. The two seven-union denominators are \(803\) on the row face and \(2024\) on the column face. Here a seven union counts each eligible scaffold with at least one successful observed arm once. [Fixed-cap population and selection](WholeSquareRarityMaskedCensus.md) · [Lean totals](../lean/WholeSquareRarityMaskedSparseTotals.lean)

## Sparse certificate

Each of the 118 cores carries the two already archived visible-arm difference certificates. For a positive integral gap \(D\), write a possible pair as \((x+u,x)\) with \(u>0\). Then \(u\mid D\), \(u^3<D\), and \(D/u=3x^2+3ux+u^2\). This polynomial is strictly increasing on nonnegative integral \(x\). The archived brackets check its unique relevant cutoff for every admissible step \(u\), including the exact hit list. An independent module rechecks the brackets and labels for precisely the two displayed gaps. It imports the masked census and its interval theorem. The original seed modules are outside the import graph. [Difference and sparse transfer proofs](../lean/WholeSquareRarityMaskedSparse.lean) · [Archived literal data](../lean/WholeSquareRarityCalibrationCertificates.lean)

For a fixed core, test whether either archived hit can meet the single-arm order, unit spacing and observed height conditions. If neither can do so, the seven union contributes zero. Otherwise retain the original grouping by the common gcd of core and left root. When the left arm hits, use the proved interval count on the full eligible right list. When it fails, count directly on the short right-hit list. The disjoint cases implement the Boolean union. Completeness of the hit schedules and the existing interval equivalence identify this count with the \(\mathtt{anyHit}\) component of the original reference scan. The Python check uses the two disjoint hit-side schedules directly, so it only visits pairs having a marked hit. [Sparse transfer and replay](../lean/WholeSquareRarityMaskedSparse.lean) · [Generator](../evidence/WholeSquareRarityMaskedSparse.generate.py)

The complete core roster is checked separately. The checkpoint lists cover its 118 cores by a permutation.

| Checkpoint | Row face | Column face |
| --- | ---: | ---: |
| A | 0 | 631 |
| B1 | 425 | 46 |
| B2 | 0 | 5 |
| B3 | 261 | 666 |
| C1 | 116 | 46 |
| C2 | 0 | 111 |
| C3 | 1 | 519 |
| Total | 803 | 2,024 |

Each checkpoint was submitted separately through the shared slot in the original environment with a 45-second per-module execution limit. The initial B and C blocks hit that limit, so each was split into three modules. The final module reuses the already checked object files and was last checked under a 25-second limit. The declarations `row_union_803` and `column_union_2024` use only `propext`, `Classical.choice` and `Quot.sound`. [Roster](../lean/WholeSquareRarityMaskedSparseRoster.lean) · [Checkpoint imports and totals](../lean/WholeSquareRarityMaskedSparseTotals.lean) · [Pinned hashes and axiom audit](../evidence/WholeSquareRarityMaskedSparse.kernel.log)

The full pre-test exposure columns, interior seven union and double-hit columns of the original \(180,700\) table retain the compiled-evaluation audit. The original direct full-cap kernel reduction had run for approximately 4.5 minutes without finishing when stopped to release the slot. The sparse certificate upgrades the two sectoral union denominators on the full fixed cap. The smaller-cap ordinary-kernel table and the limits on extrapolating across shells are recorded with the original census. [Full table and scope](WholeSquareRarityMaskedCensus.md)
