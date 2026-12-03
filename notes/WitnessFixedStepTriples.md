# Three representations with fixed ordinary steps

Start from the three displayed catalogue strips with gaps between three
and three and a half million, keeping only source strips of root content
one. The other displayed strip in that interval, at $3\,367\,000$, is a
rescaling of the $3367$ strip. The integer search already excluded a
third integral column for each of these small gaps. The fixed-step
construction was previously exercised on the source example with steps
$1,13,43$. This experiment starts from the three different sets below
and allows the cube gap to change.
[Catalogue](../lean/SparseGapCompletion.lean) · [Earlier fixed-step example](../evidence/elliptic.py)

| Source difference | Root pairs | Fixed ordinary steps |
| --- | --- | --- |
| 3056473 | (119,168), (222,241), (378,385) | 49, 19, 7 |
| 3442887 | (4,151), (41,152), (617,620) | 147, 111, 3 |
| 3492125 | (27,152), (100,165), (480,485) | 125, 65, 5 |

For the $i$th pair write $h_i=y_i-x_i$ and $t_i=x_i+y_i$. Equal
cube differences mean that the three quantities
$h_i(3t_i^2+h_i^2)$ are equal. Put $k=h_0h_1h_2$,
$a=k(h_1^3-h_0^3)/3$ and $b=k(h_2^3-h_0^3)/3$. This gives the point
\[
 (X,Y)=(k h_0 t_0^2,k^2t_0t_1t_2)
 \quad\text{on}\quad Y^2=X(X-a)(X-b).
\]
Test exactly $3P=2P+P$ and $5P=2P+3P$. The odd multiples motivate the
choice of moves because the square classes of $X,X-a,X-b$ are the
usual descending characters for rational two-torsion. The exact test
extracts the positive square roots of $X/(kh_0),(X-a)/(kh_1)$
and $(X-b)/(kh_2)$ and keeps a strip if each $t_i>h_i$.
The kernel checks the roots directly in this finite scope.
[Fixed-step enumeration](../lean/WitnessFixedStepTriples.lean)

## Independent shift and ninth value

For each retained strip and each $i<j$, the two complete columns mark
$(x_j,x_i)$ and $(y_j,y_i)$ on $V^3-U^3=x_j^3-x_i^3$. Take the
secant through the first mark and each of the two signs of the second.
The sign in this model maps $(V,U)$ to $(-U,-V)$. Check both signs of
each affine residual point. This gives all six specified chords for
each retained strip. The third column already agrees at rows $i,j$.
The remaining row $k$ forces $x_k^3+U^3-x_i^3$. Reject the two existing
translations, nonpositive entries, and repetitions. Test the rational
cube condition exactly at every surviving forced value. The
permutation uses each row start and each column offset once in every
line, with the six sums checked explicitly in the scan.
[Scope, duplicate filter and exact exclusion](../lean/WitnessFixedStepTriples.lean)

## Result

Only the first set of ordinary steps gives positive strips in the
six-move scope. Both $3P$ and $5P$ give six distinct positive roots
and a common gap outside the original cube class. There are twelve
chords on these two strips and six positive eight-cell trials, three
per strip. Their primitive root multisets are distinct. All six forced
ninth values are noncubes.

The retained $5P$ example uses rows 0 and 1 for the second
translation. It maximizes the least cleared primitive root among the
six trials. That root has 197 digits, so every crossing lies beyond
the earlier integer census with crossing roots at most $10^6$.
This example tests whether fixing the ordinary steps fixes the
original cube-gap class, and whether the changed class can support
an independent translation at two rows. All eight roots, all six
sums and the forced ninth noncube are checked in Lean.
[Exact roots and ninth value](../evidence/WitnessFixedStepTriples.scan.jsonl)
· [Control](../lean/WitnessFixedStepTriplesControl.lean) · [Crossing census, §19](witness_search.md)

## Reproduction

Run in the existing verification machine compute directory at Formal Conjectures pin
`9097e2f90e66d2f6244209cb1c07f7120d17ec53` under the parent lease.

See the [Lean replay instructions](../LEAN.md).

[Lean version, SHA-256 and `#print axioms`](../evidence/WitnessFixedStepTriples.kernel.log)
