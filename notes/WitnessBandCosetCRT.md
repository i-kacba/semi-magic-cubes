# R83 exclusion of the entire R82 coset

The eight good primes below exclude a third rational cube for every
affine point of $R+\langle P,Q\rangle$ on the left gap of R76-1.
The signed coefficients and rational denominators are unrestricted.
[R82 band and marks](WitnessBandCosetJoin.md) · [Lean exclusion](../lean/WitnessBandCosetCRTBridge.lean)

## Necessary condition

Let $D$ be the left gap and $H$ the outer gap, using the R82 scale.
For $W=R+nP+jQ=(X,Y)$ on $Y^2=X^3-432D^2$, its left root is
$a=(-Y-36D)/(6X)$. A third root $z$ with $z^3=a^3+H$ would give

$$
(6Xz)^3=(-Y-36D)^3+216H X^3.
$$

At each selected prime $p$, the curve has good reduction and $H$ is
$p$-integral. If $X$ is integral, so is $Y$, and the displayed
right-hand side must be a cube modulo $p$. At a pole the test accepts
the residue without imposing a condition. Good reduction commutes
with the signed group operations for all integers $n,j$. The test
therefore depends only on the two full reduction orders of $P,Q$.

## Full periods and intersection

The local support counts label pairs in each complete period rectangle.
The remaining counts come from lifting the previous classes to the new
least common periods and applying the next local test.

| Prime | Orders of $P,Q$ | Local support | Combined periods | Remaining |
|---:|:---|---:|:---|---:|
| 73  | 9, 9 | 21 | 9, 9 | 21 |
| 19  | 9, 9 | 54 | 9, 9 | 12 |
| 271 | 27, 9 | 117 | 27, 9 | 15 |
| 739 | 3, 63 | 45 | 27, 63 | 15 |
| 811 | 21, 21 | 126 | 189, 63 | 15 |
| 67  | 7, 21 | 42 | 189, 63 | 9 |
| 79  | 42, 6 | 90 | 378, 126 | 24 |
| 277 | 42, 14 | 168 | 378, 126 | 0 |

The discovery scan picks the places from 169 eligible primes below
2500 using complete lifts and projections. A projection keeps a class
if some lift passes the new prime. The exact replay then intersects
the eight full periodic supports directly. Its empty intersection
already gives the obstruction, so no prime-square condition enters
the certificate.

The kernel checks the local orders and supports, the exact CRT
enumeration and its signed interpretation, and the implication from
a rational third root to every local test. The scope is the single
R82 coset on the fixed R76-1 band.
[Scan and exact replay](../evidence/WitnessBandCosetCRT.scan.jsonl) · [Finite certificate](../lean/WitnessBandCosetCRT.lean) · [Pins, SHA-256 and axioms](../evidence/WitnessBandCosetCRT.kernel.log)

## Reproduce

in the original environment, run from the shared compute directory with `r82` set
to the absolute path of the R82 join checkpoint.

~~~sh
bin/slot /usr/bin/timeout -k 5s 110s sh -c 'cd src && python3 -B WitnessBandCosetCRT.py "$1"' sh "$r82"
bin/slot /usr/bin/timeout -k 5s 170s bin/build-module WitnessBandCosetCRT WitnessBandCosetCRTBridge
~~~
