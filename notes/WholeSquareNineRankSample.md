# Two rectangle obstructions on the locally soluble marked sample

Take the ordered shape
\[
k=1-(1/9)^3,\qquad v=1-(1/10)^3,\qquad
w=1-(14329251/384234031)^3.
\]
Two of its nine rectangles rule out a rational lift using unconditional PARI rank bounds. The kernel-checked implication accepts either affine-point classification as a hypothesis. For each finite set of primes, the same shape has one rational scale giving nine positive, distinct rational values that are all cubes at every selected prime. [Sample and finite local theorem](../lean/WholeSquareProductShapeLocalGrid.lean) · [Lean implication and point identities](../lean/WholeSquareNineRankSample.lean)

## Exact quotient roots

Both axes use the pair order 01, 02, 12. For row pair \(i<j\) and column pair \(s<l\), the entry is the positive rational \(q\) with \(q^3=B_{il}B_{js}/(B_{is}B_{jl})\), where \(B_{ij}=1-U_iV_j\), \(U=(0,k,1)\) and \(V=(0,v,w)\).

| Row pair / column pair | 01 | 02 | 12 |
| --- | ---: | ---: | ---: |
| 01 | 15/2 | 3458106279/389010439 | 2305404186/1945052195 |
| 02 | **10** | 384234031/14329251 | 384234031/143292510 |
| 12 | **4/3** | 389010439/128963259 | 389010439/171951012 |

Lean checks all nine equalities and \(q>1\). For any admissible rational lift, each entry requires rational points with negative abscissas on both models \(E_-:Y^2=X^3+(3X-4d)^2\) and \(E_+:Y^2=X^3+(3X+4(d+1))^2\), where \(d=q^3-1\). [Exact table and specialization](../lean/WholeSquareNineRankSample.lean) · [Rectangle theorem](../lean/WholeSquareRectangleQuotients.lean)

## Decisive rank computations

| Rectangle | Model | Original coefficient \(c\) in \((3X+c)^2\) | Minimal model \([a_1,a_2,a_3,a_4,a_6]\) | Rational affine points |
| --- | --- | ---: | --- | --- |
| 02 × 01, \(q=10\) | minus | −3996 | [1, 0, 1, −19, 342] | \((0,\pm3996)\) |
| 12 × 01, \(q=4/3\) | plus | 256/27 | [1, −1, 1, 151, −343] | \((0,\pm256/27)\) |

On each minimal model `ellrank` returns `[0,0,0,[]]`. On the corresponding original model `elltors` returns a cyclic group of order three with generator at \(X=0\). Its inverse is \((0,-Y)\) and the remaining point is at infinity. Either calculation therefore excludes this single shape. The rank upper bounds use PARI's algebraic descent. The Lean proof imports neither a rank oracle nor a torsion oracle. [PARI transcript](../evidence/WholeSquareNineRankSample_pari.log) · [PARI manual](https://pari.math.u-bordeaux.fr/dochtml/html-stable/Elliptic_curves.html#ellrank)

## Exact positive-rank points

The opposite model at \(q=10\) has the point \((-160,2880)\) on \(E_+\). At \(q=4/3\) the point \((-740/81,13024/729)\) lies on \(E_-\). At \(q=15/2\) the points are \((-20202/121,912457/2662)\) on \(E_-\) and \((-20250/169,-914625/4394)\) on \(E_+\). PARI gives rank one on each of these four curves. Lean checks the point equations and the signs. [Point identities](../lean/WholeSquareNineRankSample.lean) · [Descent and points](../evidence/WholeSquareNineRankSample_pari.log)

All three entries in row 01 admit exact points with the same parameter on both curves, including the two large quotients. At the marked boundary \(h=1\), the first two rows retain the cube roots
\[
T=(1,10,384234031/14329251),\qquad D=(9,12,389010439/14329251).
\]
For each column pair \(s<l\), set \(z=D_l/T_s\), \(y=(T_l^3-D_s^3)/T_s^3\), \(u=z+1/z\). The rational points are
\[
 P_- = \left(\frac{-4d}{u-2},\frac{-4d\,y}{(z-1)^3}\right),\qquad
 P_+ = \left(\frac{-4(d+1)}{u+2},\frac{-4(d+1)y}{(z+1)^3}\right).
\]
The theorem `marked_face_points` checks both coordinates and the strict inequalities for the three column pairs. The full admissible scale must satisfy \(h>1\). [Explicit certificates](../lean/WholeSquareNineRankSample.lean)

## Scope

Six of the sixteen new descents completed. Both models of the five other quotients exhausted the 128 MB stack. All sixteen torsion computations returned order three with generator at abscissa zero. Consequently the four large curves covered by the marked-face points have positive rank, with exact ranks still open here. The other six large curves have undetermined ranks in this calculation. The eight runs in the original environment used a 12-second limit per model. The bottom-right descent belongs to earlier work. [Reproduction script](../evidence/WholeSquareNineRankSample_pari.py) · [Transcript and explicit coordinates](../evidence/WholeSquareNineRankSample_pari.log) · [Earlier bottom-right transcript](../evidence/WholeSquareShapeQuotientTest_pari.log)

This computation excludes one fixed shape. A global disproof by rectangle quotients still requires excluding every admissible ordered interior shape, potentially using compatibility between points on different curves. [Lean verification](../evidence/WholeSquareNineRankSample_kernel.log)
