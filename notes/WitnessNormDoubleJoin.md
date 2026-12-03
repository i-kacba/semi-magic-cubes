# R93 doubled adjacent gaps with norm-constrained halves

The two norm conics give 20 half parameters and 17 positive
strips. Joining a second doubled mark at the shared top-row
corner gives 340 labels. Neither of the two forced cells is a
rational cube at any label. A separate transverse construction
gives 34 admissible eight-root trials with six equal sums and
a ninth noncube. The retained control has a rational half on
the first adjacent gap, while good reduction excludes any
rational half on the second.
[Exact scope](../lean/WitnessNormDoubleJoin.lean)
· [Scan and control](../evidence/WitnessNormDoubleJoin.scan.jsonl)

## Half parameters and the common corner

Use \(L=a^2-ab+b^2\) on the primitive integral half pair.
Its split factor \(B\) is \(L/3\) when \(3\mid L\) and \(L\)
otherwise. Choose the subfamily given by the square classes
\(L=c\eta^2\) with \(c=1,3\).
Normalize the positive half pair to \(H=(1,r)\). A line of
slope \(t\) through \((r,\eta)=(1,1)\) for \(c=1\), or through
\((2,1)\) for \(c=3\), gives
\[
 r_1(t)=\frac{2t-t^2}{1-t^2},\qquad
 r_3(t)=\frac{6t^2-6t+1}{3t^2-1}.
\]
The corresponding \(\eta\) is \(1+t(r-1)\) or \(1+t(r-2)\).
Lean proves the conic identity at any common rational scale.
The search takes every reduced slope \(t=m/n\) with
\(0<m\le n\le24\) for which the displayed fraction is defined
and \(1<r,\ r^3<2\). There are 15 labels in class 1 and five in
class 3.

For each normalized half, compute \(L\) on the reduced
integer direction and remove the possible factor of 3.
Lean checks \(B>1\), that each prime of \(B\) is \(1\bmod3\),
and \(B^3\mid x^2+xy+y^2\) on the corresponding primitive
doubled pair \((x,y)\). This uses the split factor in the
common-corner search.
[Split factors of doubled marks](WholeSquareAxialDoubleSplit.md)

On \(y^3-x^3=r^3-1\), take the row marks \(2H,H,-kH\) for
\(k=6,7,8\). Retain finite pairs with six distinct roots and
strictly increasing positive lower roots. Because the gaps
are equal, the upper roots are positive and in the same order.
Write the top pair \((a,b)=2H\), the next lower root \(d=1\)
and the last lower root \(u\). This family has \(P_0=2P_1\).
The R92 relation would then force \(2P_2=0\). Lean checks that
the third mark doubles to a finite point in all 17 strips.
[R92](WitnessShortMiddleJoin.md)
· [Tangent doubling](../lean/WholeSquareBiaxialDescentMap.lean)

For a second selected half ratio \(r'\), the upper-to-lower
root ratio after doubling is
\[
 T(r')=\frac{2r'^3-1}{r'(2-r'^3)}.
\]
Scale the second half so that its double has lower root \(b\);
its upper root is then \(z=bT(r')\). Clear the three top-row
denominators to obtain integral roots \(A,M,C\).
For the two split factors \(B_1,B_2\), the common-corner test is
\(\gcd(B_1,B_2)^3\mid(C-A)(A+M+C)\). Lean verifies this
condition, both rational doubles and both norm tests on every
label before checking the forced values
\[
 z^3+d^3-a^3,\qquad z^3+u^3-a^3.
\]
These two exact noncube tests cover all 17 times 20 labels,
with arbitrary rational roots in the two forced positions.
The exact scan counts 54 labels where the two split factors
have a common prime.

## Transverse trials and a control with no second half

The first two rows supply two marks \(A,B\) on their transverse
gap. The alternate trial uses the nine words
\(A+B,A-B,B-A,2A,2B,2A-B,2B-A,2A+B,A+2B\).
Its decoded pair supplies both top entries of the last column
and the southeast value is forced. The certificate checks all
153 labels, positivity, distinctness, the six equal sums and
the ninth noncube on the 34 eligible labels. In the exact scan
each also has a good prime where the second adjacent top mark
has no half.

The retained control tests the following implication for
positive distinct eight-root arrays: a half on the first
adjacent top-row mark, whose norm belongs to one of the
selected square classes, forces a rational half on the second
adjacent top-row mark. In this control \(H=(1,13/11)\),
\(L(H)=3(7/11)^2\) in the normalized pair. The primitive
norm is \(147\) and its split factor is \(49\). The tail is
\(-6H\), and the transverse
word is \(A-B\). The top row is
\[
 (2015/12936,\;1021/1176,\;1787958131/1197657216).
\]
The second gap curve reduces at 11 to \(Y^2=X^3+10\).
The second mark reduces to \((3,2)\). The complete finite-field
check misses it in the image of doubling, including the origin,
so a rational second half is impossible at every height. Lean
checks the good-reduction transfer for this control. Its eight
known roots, exact forced value and six-sum total are in the
scan. Its normalized support is absent from the saved primitive
fixed-sum archive.

## Reproduction

Run at the pinned checkout in the original environment through the shared
slot with the recorded axial census in `jobs/axial-secant-archive-audit`.

~~~sh
bin/slot /usr/bin/timeout -k 5s 110s sh -c 'cd src && python3 -B WitnessNormDoubleJoin.py 24 > ../jobs/WitnessNormDoubleJoin.scan.jsonl'
bin/slot /usr/bin/timeout -k 5s 240s bin/build-module WitnessNormDoubleJoin
~~~

[Pins, SHA-256 and Lean axiom audit](../evidence/WitnessNormDoubleJoin.kernel.log)
