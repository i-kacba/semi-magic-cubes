# Semi-magic squares of nine distinct positive cubes

Can nine distinct positive integer cubes be arranged in a 3 × 3 square so that its three rows and three columns all have the same sum? The two diagonals are unrestricted. **The existence question remains open.** This repository publishes partial results, their Lean 4 formalizations, and the evidence behind the finite computations. [Original problem](https://unsolvedproblems.org/index_files/SquareofCubes.htm) · [Lean problem statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Wikipedia/MagicSquares.lean#L65)

Read the [working paper (PDF)](manuscript/SemiMagicCubes.pdf) for the mathematical argument. The [December 3 results](notes/TwoLineSexticClassReduction.md) and the [reviewed results and corrections](reviewed/README.md) extend the December 2 manuscript. The [LaTeX source](manuscript/SemiMagicCubes.tex) and [Lean build instructions](LEAN.md) accompany the paper.

## Selected results

Write each entry as $g_{ij}^3$. Divide the nine roots by their common gcd and let $Z$ be the largest resulting root. This normalization removes the infinitely many integer rescalings of any one square.

| Result | Scope and evidence |
| --- | --- |
| The square is equivalent to an additive grid of cubes. Every axial cube gap of a full positive grid is at least $10^7$. | Lean reduction and finite certificate. [Reindexing](lean/AdditiveGrid.lean) · [Gap theorem](lean/SparseGapCompletion.lean) |
| For two row pairs sharing a row, normalize each triple of columnwise root products by its gcd. If the two resulting maxima are $H_1,H_2$, then $Z^3<12(H_1H_2)^6$. The same holds for columns. | Lean theorem. A uniform upper bound for even one choice of $H_1H_2$ per grid would give an explicit search limit. [Proof and definitions](notes/WholeSquareHeronTwoLineHeight.md) |
| Writing the common nonzero discriminant as $D=d u^6$ with $d$ signed and sixth-power-free strengthens this to $\lvert d\rvert Z^3<12(H_1H_2)^6$. For each fixed $\kappa$, only finitely many primitive grids have reconstruction multipliers at most $\kappa$ at two different rows or at two different columns. | Hand proofs. The finiteness argument uses Faltings and supplies no numerical bound for $Z$. The corresponding one-multiplier case is open. [Two-line arguments](notes/TwoLineSexticClassReduction.md) · [Genus-82 fibres](notes/WholeSquareCanonicalPrimitive.md#the-complete-transversal-fibre) |
| Of the 394 signed sixth-power-free classes with $0<\lvert d\rvert\le 200$, the arithmetic arguments exclude 391. In classes $68,181,199$, any solution would have $Z>10^{413},10^{2453},10^{4850}$ respectively. | Written proofs with computational certificates and independent project reviews. These are **lower** bounds on possible solutions in the three remaining classes. [Census, conditions and certificates](reviewed/SMALL-CLASSES.md) |
| The heights and pairings of the three elliptic-curve points associated to a line admit formulas with absolute error bounds. In a positive full square, each packet with three distinct coefficients spans rank at least two. | Written and computational results. The reviews give corrected real-place bounds and the exact modular sieve for the rank-one classification. [Height formulas](reviewed/vectors/gramproof-review/REVIEW.md#safe-inequalities) · [Rank theorem and scope](reviewed/vectors/rankone-review/REVIEW.md) |

## Reproduce the Lean checks

Install [Elan](https://github.com/leanprover/elan), then run these commands from a clone of the repository.

```sh
lake exe cache get
env LEAN_NUM_THREADS=2 lake build
```

The default build checks selected theorems, their imports and their axiom dependencies. The release includes the full research library as a separate Lake target. The build guide gives the exact pins, target names and formalization boundaries. [Lean replay](LEAN.md)

## Reading the archive

- The [research notes](notes/README.md) document reductions, proofs, prior work, examples and unsuccessful approaches. Statements labeled as conditional retain their hypotheses.
- The [review archive](reviewed/README.md) pairs the original reports with their corrections. An independent project review here means a separate agent checked the argument or replayed its certificates. The manuscript is a working paper.
- The [computational evidence](evidence/README.md) includes finite tables, source programs and historical verification records. The eight-cube examples are incomplete squares.
- The question, Boyer's eight-cube construction and the earlier searches by Morgenstern predate this AI-assisted investigation. The manuscript and the [literature notes](notes/WholeSquareLiterature.md) identify these and other sources. [Boyer](http://www.multimagie.com/English/SquaresOfCubes.htm#3x3) · [Morgenstern](http://www.multimagie.com/English/Morgenstern21.htm)
