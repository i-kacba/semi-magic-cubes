# An eight-cube grid passing the pairwise rank filter

All 36 pairs of cell values in the following additive grid have positive rank
on \(E_D\colon Y^2=X^3-432D^2\), where \(D\) is the absolute difference. The
grid has nine distinct positive entries, and its ninth entry is a noncube.

| | | |
|---:|---:|---:|
| \(72^3\) | \(115^3\) | \(675^3\) |
| \(165^3\) | \(178^3\) | \(678^3\) |
| \(618^3\) | \(619^3\) | \(543202659\) |

This is the integral secant variant generated from the original three pairs
on \(y^3-x^3=1147627\). Its row offsets are \(0,4118877,235655784\)
and its column offsets are \(0,1147627,307173627\). The last entry lies
strictly between \(815^3\) and \(816^3\). [Secant construction](../evidence/elliptic.py)
· [Exclusion for the original shape](eight_cube_gap_exclusion.md)

## Rank certificates

The 28 pairs between known cubes supply their own points. Four of the
eight differences incident to the missing cell duplicate differences of
known cubes. This leaves the following four values. In each row the checker
stores integers \(a,b,w\) with \(w>0\), \(ab(a+b)\ne0\), and
\(a^3-b^3=(D/s^3)w^3\).

| Other cell | \(D\) | \(s\) | \(D/s^3\) |
|---|---:|---:|---:|
| \(72^3\) | 542829411 | 3 | 20104793 |
| \(115^3\) | 541681784 | 2 | 67710223 |
| \(165^3\) | 538710534 | 3 | 19952242 |
| \(178^3\) | 537562907 | 1 | 537562907 |

For each certificate set \(u=sa/w,\ v=sb/w\), so \(u^3-v^3=D\).
The map
\[
X=\frac{12D}{u-v},\qquad Y=\frac{36D(u+v)}{u-v}
\]
gives a rational point on \(E_D\). The torsion argument applies also to
signed cube pairs. For every good prime \(q\equiv2\bmod 3\) the cube map
on \(\mathbf F_q\) is bijective, so \(\#E_D(\mathbf F_q)=q+1\). Injection
on prime-to-\(q\) torsion and Dirichlet's theorem show that the rational
torsion order divides six. Use \(q\equiv5\bmod12\) for the 2-part,
\(q\equiv2\bmod9\) for the 3-part, and \(q\equiv1\bmod\ell\) in addition
to \(q\equiv2\bmod3\) to exclude each prime \(\ell\ge5\).
Order two requires \(Y=0\). Order three requires \(Y=\pm36D\) by the
3-division polynomial \(3X(X^3-1728D^2)\) and \(X>0\). The
\(X\)-coordinates of points of orders two and three would have cubes
\(432D^2\) and \(1728D^2\). Their ratio would be a rational cube root
of four, excluding order six. The checker verifies the curve equation
and all three inequalities for every point. [Torsion and change of variables](single_gap_limits.md)

Run the certificate from the repository root with Python 3.

~~~sh
python3 -B pair_difference_filter_verify.py
~~~

The verifier checks all four additive identities and all 36 differences,
which have 24 distinct positive magnitudes. It uses exact arithmetic and
the Python standard library. [Certificate and checker](../evidence/pair_difference_filter_verify.py)

Every one of the 24 differences also has infinitely many positive rational
cube-pair representations, by density on the connected real elliptic curve.
For any finite multiplicity threshold, choose that many disjoint pairs for
each difference and clear the denominators with one common scale for the
whole grid. The resulting integer grid still has a noncube ninth entry.
[Single-gap multiplicity](single_gap_limits.md)

## Finding the last point

PARI's `ellrank` reported `[1,1,0,[]]` for \(D=537562907\).
Its first entry can exceed the number of independent points found by one
when the remaining Cassels pairing kernel has odd dimension. The explicit
point avoids that parity assumption. The smaller three certificates came
from PARI point searches. [PARI 2.19.1, `ell2selmer` in `src/basemath/ellrank.c`](https://pari.math.u-bordeaux.fr/pub/pari/unix/pari-2.19.1.tar.gz)

In Magma, combine the cover returned by `ThreeDescentByIsogeny(E)`
with the 4-cover from `FourDescent(TwoDescent(E)[1])` using
`TwelveDescent`. A search with height bound 1000 on the two resulting
curves found the point
\[
(-14:-8:-12:3:2:-4:-16:18:8:4:0:15).
\]
The map to the 4-cover gives
\[
(37704440467721821:-22876103461960994:-4323086715679989:8517973493284843).
\]
`AssociatedEllipticCurve` maps this point to \(E_{537562907}\).
Choosing positive \(Y\) and inverting the cube-difference map gives
the last certificate in the checker. The search used
`SetClassGroupBounds("GRH")`. Substitution of the resulting integers
proves the claimed rank lower bound unconditionally. [Magma handbook on twelve-descent](https://magma.maths.usyd.edu.au/magma/handbook/text/1570#18340)
