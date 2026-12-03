# Finite certificate for the off-J quadratic-class theorem

This note concerns only [`MagicSquares.exists_semi_magic_square_cubes`](https://lefttosolve.com/p/MagicSquares.exists_semi_magic_square_cubes).
The referee's theorem fixes a rational square class and a finite set of primes
containing the support of all six line defects. It gives finiteness of projective rational cube grids
satisfying those conditions outside the proper closed exceptional set $J$,
which includes the chart boundary in the reviewed statement.
The finite calculation used for properness is §4 at $S=1$ and
$x=(72,73,82,30)$ over $\mathbb F_{101}$.

## What Lean proves

- The nine specified constants cube to the cells of the normalized grid. The six
  pair-product lines each have three distinct affine intersections with the Fermat
  cubic. The chosen order is increasing $t$ residue, with the first two points
  contributing consecutive logarithm rows. All the indicated root and
  intersection derivatives are nonzero and logarithm rows 0–3 have an invertible
  tangent block. [Chart](../lean/WholeSquareOffJChart.lean)
- The degree-four matrix has 112 rows, indexed as eight quadrics times ten
  degree-two monomials and eight cubics times four degree-one monomials. The
  monomial lists in degrees one through four are complete and duplicate-free.
  The selected 35 rows are distinct, their entries agree with the Macaulay
  coefficient rule, and the displayed inverse times the minor is the identity.
  The selected rows therefore span the full 35-dimensional coefficient space.
  [Rank](../lean/WholeSquareOffJRank.lean) · [Indexing](../lean/WholeSquareOffJRankSetup.lean) · [Data](../lean/WholeSquareOffJRankData.lean)
- The corrected series satisfy the nine cubing equations, the twelve
  pair-product line and Fermat equations modulo $h^4$, and the twelve
  logarithm equations $z^2 I'=t'$ modulo $h^3$. These are polynomial
  identities in the four direction variables over any characteristic-101
  commutative ring. The first four logarithms have zero quadratic and cubic
  terms. The remaining terms are the coefficient tables used by the
  matrix. [Jet equations and residuals](../lean/WholeSquareOffJJets.lean)

## Spreading out to characteristic zero

The base is $A=\mathbb Z[x_1,x_2,x_3,x_4]$. The nine cubing equations
are monic. For line coefficients $(a,b,c)$, put $L=c^3-a^3$ and
$P(t)=c^3(t^3+1)-(at+b)^3$. Each of the eighteen ordered intersections
uses the monic equation
$H(T)=T^3-3a^2bT^2-3Lab^2T+L^2(c^3-b^3)$, with
$H(Lt)=L^2P(t)$. Invert $L,c$ to recover $t=T/L$ and $z=-(at+b)/c$.
At each adjunction, the certified residue provides the extension of the
reduction map to $\mathbb F_{101}$. The mathlib lemmas
`Polynomial.Monic.free_adjoinRoot` and `IsLocalization.flat` give a flat finitely presented chart over
$A$ with these exact residues. [Ordered chart over the parameter ring](../lean/WholeSquareOffJChartLift.lean)

The chart localizes at the product of the root derivatives $3r^2$, the
coefficients $c,L$, the six line discriminants, the differences of the
three ordered $t$ coordinates per line, $t$ at every retained chart point,
the normalized line Jacobians $\delta=az^2-ct^2$, and the integration
factors $kz^2$ for $k=1,2,3$, together with $2,3$. Every factor is nonzero
at the certified residue. The full two-equation Jacobian is $3\delta$.
These are also the hypotheses for the alternative smooth lift over
$\mathbb Z_{101}$, with the value coordinates lifted first and the chosen
roots and affine intersections lifted with these residues. The algebraic
construction here uses monic adjunctions and going down, so it requires
no $101$-adic lift. [Chart denominators](../lean/WholeSquareOffJTransfer.lean) · [Jet linearization](../lean/WholeSquareOffJJetLinearization.lean)

The first-order logarithm formula gives the same tangent pivot after
reduction. Its determinant is nonzero by the existing invertibility proof.
For the Macaulay determinant, Lean takes coefficients of the actual
monomial multiples of the residual polynomials, proves compatibility with
reduction, and uses the existing rank theorem on the resulting matrix.
The lemma `RingHom.Flat.generalizingMap_comap` lifts nonvanishing to a
prime over $(0)\subset A$. The lemma
`PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation`
makes the image of the nonvanishing locus open,
so it contains a principal open $D(d)$ for some $d\in A$ with $d\ne0$.
The image of $d$ in $\mathbb Q[x_1,x_2,x_3,x_4]$ is nonzero. This is
an existence proof for a base polynomial, with a good ordered point over
each prime in that open. [Tangent and transfer interface](../lean/WholeSquareOffJTangentTransfer.lean) · [Coefficient minor](../lean/WholeSquareOffJMinorForms.lean) · [Going down and the principal open](../lean/WholeSquareOffJGeneric.lean)

**Remaining jet input in Lean.** The two hypotheses `hq` and `hg` of
`certified_chart_open` identify the reductions of the corrected quadratic
and cubic forms with the certified polynomials in the four direction
variables. The mathematical construction is over the flat chart localized
also at the tangent pivot determinant. At order $k$, solve for the new
root coefficients using $3r^2$, the intersection coefficients using the Jacobian
$3\delta$, and the logarithm coefficient using $kz^2$. The dependence
on the new value-arc coefficient is the same linear map as at order one.
At orders two and three solve the four pivot equations with the same
inverse tangent block. All steps commute with reduction because each
denominator is a unit. Uniqueness of this triangular recursion identifies
the reductions with the already checked jet equations and pivot zeros.
The kernel checks the individual linearizations. Construction and
comparison of the full corrected higher-order solver over the common
coefficient ring remain in this derivation. The passage from a good
ordered chart to the reviewed off-$J$ arithmetic theorem uses the
geometric and arithmetic arguments of the referee report.
[Transfer audit](../evidence/WholeSquareOffJTransfer.kernel.log)

## Sources and replay

| Source | SHA-256 |
| --- | --- |
| [`etale/REPORT.md` §§1–5](../reviewed/vectors/etale/REPORT.md), from the §1 heading through the line before §6 | `65e6be84f48bcc8ed7b38147e5520b2c2aeaf5c2aae8f10ee0c349cf35fa8410` |
| [`etale-review/REVIEW.md`](../reviewed/vectors/etale-review/REVIEW.md) | `1ffebd330874b80cc566ea0610f68baba70de323dd24adb2e2d91554fc42225c` |
| [`etale-review/indep_jets.py`](../reviewed/vectors/etale-review/indep_jets.py) | `3a081b0f63c7f770e12eab3bec45bedbf4cf0c700c48641db5cbb521c6e80a84` |

Use the certificate paragraph of §4 and the referee's description of $J$.
The author file now has cross-references to §8. The replay uses the reviewed
chart and finiteness statement from the referee report. PARI factored the six
fixed intersection cubics directly at the stated point, and the independent
symbolic jet routine supplied the residual arrays. The Lean checks run on
verification machine with Lean `v4.33.1`, Formal Conjectures at
`9097e2f90e66d2f6244209cb1c07f7120d17ec53` and mathlib at
`0df444a360eaa60ab8c11dca51a86af692955474`. The rank and jet checks split
into independent parts so each can yield the shared slot.
[Kernel audit](../evidence/WholeSquareOffJ.kernel.log)
