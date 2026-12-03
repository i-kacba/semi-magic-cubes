# At least five scalene Fermat lines in a physical grid

Every positive rational semi-magic cube grid with nine distinct roots has
at least five scalene coefficient triples among its six physical packets.
They also represent six distinct unordered projective shapes. These
statements hold for either sign of the common Heron value \(D\).
In the additive layout \(h_{ij}=g_{j-i,j+i}\) on \(\mathbf F_3\), the
transversal \(j=i+t\) supplies the three original columnwise products of
the retained row pair. The transversal \(j=t-i\) supplies the transposed
packet. The two parities thus mean the two axes of the physical packets.
[Note12, item 1](<../reviewed/vectors/shapes/REPORT.md#1-opposite-parities-cannot-both-be-isosceles>) · [Index and product dictionary](WholeSquareHeronTransversalIsogeny.md)

## Opposite parities

At a shared cell in the additive layout, order the two row arms as
\(x<X\) and the two column arms as \(y<Y\), in cubed values. The two packets
of cubed products have the forms \((xy,XY,C)\) and \((xY,Xy,C')\),
possibly after exchanging the packets. Their traces
\(xy+XY-C=xY+Xy-C'\) coincide. The cross products lie strictly between
\(xy\) and \(XY\). If the first packet has a repetition, its trace is
one of the two extremes. If the second packet has a repetition, its
only possibility is \(xY=Xy=H\). Thus \(C'+\text{trace}=2H\), an
arithmetic progression of positive rational cubes with
\(\text{trace}\ne H\).

The pinned theorem is the signed classification
\(u^3+w^3=2v^3\) if and only if either \(u=v=w\), or \(v=0\) and \(u=-w\),
for rational \(u,v,w\). Here all three roots are nonzero and positive.
The proof is the existing elementary 2-isogeny descent. Fermat's Last
Theorem for exponent three concerns \(u^3+w^3=v^3\) and is used in the
same-parity step below.
[Signed progression theorem](../lean/CubeProgressions.lean) · [Darmon–Merel, Main Theorem part 1](https://www.math.mcgill.ca/darmon/pub/Articles/Research/18.Merel/paper.pdf) · [Pinned Mathlib FLT3](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/FLT/Three.lean)

## Same parity

The source computes the three oriented line classes in parity \(\epsilon\)
as \(\alpha-\epsilon\beta+\{0,\sigma,-\sigma\}\). For the class grid
\(a_i-b_j\) with \(\sum a_i=\sum b_j=\sigma\), the three forward
differences of \(b\) are \(\beta,\beta+\sigma,\beta-\sigma\). Reversing
the step negates them. Thus for \(\sigma\ne0\) a parity has at most one
zero, and for \(\sigma=0\) it has zero or three. The geometric check
does exclude three repetitions. In the sorted additive chart with shifts
\(0,a,a+b\) and \(0,c,c+d\), the identity permutation is scalene by strict
product comparison at every noninversion. A tie in each adjacent swap
would require \(a(m+a+b)=c(m+c+d)\) and \(b(m+c)=d(m+a)\).
The first forces opposite signs of \(a-c\) and \(a+b-c-d\), while the
second makes \(b-d\) have the sign of \(a-c\). The case \(a=c\) repeats
two cells. Both parities therefore contain a scalene transversal.
[Source parity calculation and line-class equivalence](<../reviewed/vectors/lines/REPORT.md#2-linear-algebra-and-the-grid-twist-rank>)

The formal proof works directly in physical coordinates. For a packet
with coefficients \((a,b,c)\), set \(A=a^3,B=b^3,C=c^3\),
\(s^2=D=(A+B-C)^2-4AB\), and
\[
 q_A=(A-B-C+s)/2,\qquad
 q_B=(B-A-C+s)/2,\qquad
 q_C=(C-A-B+s)/2.
\]
Use the quadratic algebra \(\mathbf Q[s]/(s^2-D)\), which also handles
square \(D\). The marks are units by their nonzero norms. Their product
is \((abc)^3\). A repetition makes two marks equal, and the product
identity makes all three classes equal in the quotient of units by
cubes. The trace transpose identity gives the same marks on the two
axes. Thus if two parallel packets repeat, their constant classes force
constant classes in the third packet by the three perpendicular product
identities.

A scalene packet cannot have constant classes. Equality of \([q_C]\)
and \([q_A]\) would make \(q_C\overline q_A\) a cube \(z^3\), since
\(N(q_A)=(bc)^3\). Its norm gives \(N(z)=ab^2c\) and its trace gives
\[
 t^3-3ab^2c\,t=B(A+C)-(A-C)^2,\qquad t=\operatorname{Tr}(z).
\]
With \(x=(ct+a^2b)/(C-A)\), the cleared polynomial identity gives
\((cx)^3+c^3=(ax+b)^3\). Fermat for exponent three forces \(x=0\)
or \(ax+b=0\). The first gives \(b=c\), and the second gives
\(x=-1\) and \(a=b\).
[Existing Cardano change](../lean/WholeSquareHeronDefectTransfer.lean) · [Quadratic-algebra proof](../lean/WholeSquareHeronScalene.lean)

For the remaining geometric step, suppose all three retained row pairs
have a tie in their products of cubed values. Two incident pairs cannot
tie at the same pair of columns by the exact gap identity. The three
pairs of columns are therefore distinct. Relabel columns so that the
rows \((a,b,c),(d,e,f),(g,h,i)\) have ties \(ad=be,\ ag=ci,\ eh=fi\).
Put \(t=(e-a)/c\). The balances give
\[
 e=a+ct,\qquad i=a-bt,\qquad h=c(1-t),\qquad af=c(a-(a+b)t).
\]
The third tie gives
\[
 ct\{a(c+2b)-(ac+b(a+b))t\}=0.
\]
Distinctness gives \(t\ne0\). The remaining factor yields
\((ac+b(a+b))(a-(a+b)t)=-ab(a+b+c)<0\), contrary to \(f>0\).
The same argument applies after transposition. It uses just positivity,
distinctness and the common sums of the cubed values.
[Incident gap identity](../lean/WholeSquareHeronDoubleGap.lean) · [Direct same-axis proof](../lean/WholeSquareHeronScalene.lean)

## The residual line and the two-line height template

The six coefficient triples are pairwise distinct modulo permutation and
positive scale by the common nonzero \(D\) and the exact six-shape theorem. In
particular two low-height parallel triples must use different unordered
primitive triples, and at most one can be nonscalene. If the unique
exception is \((a,a,b)\), \(a,b>0\), then \(D=b^3(b^3-4a^3)\).
The line \(aX+aY+bZ=0\) passes through the flex \([1:-1:0]\).
Writing \(r=b/a\), its remaining intersections on \(Z=1\) have
\(X+Y=-r\), \(XY=(r^3-1)/(3r)\), and quadratic discriminant
\((4-r^3)/(3r)=(-3D)/(3ab^2)^2\). For \(a\ne b\) the quadratic
is nonsplit by FLT3. The residual points are real for \(D<0\) and
nonreal for \(D>0\). The equilateral case \(a=b\) gives \(D=-3a^6\).
The written exclusion of the entire sextic class \([-3]\)
removes that case on a full grid. In particular every packet is scalene
if \(-3D\) is a rational square. This uses the written class exclusion.
[Six-shape theorem](WholeSquareHeronSixShapes.md) · [Written \([-3]\) exclusion](<../reviewed/vectors/physics/REPORT.md#the-eisenstein-unit-case>)

A shape menu covering a physical sextic class must contain at least five
scalene shapes and six shapes in total. Also, the existing inequality
\(Z^3<12(H_1H_2)^6\) for any parallel pair of primitive line heights
implies at most one height at or below \((Z^3/12)^{1/12}\) on each axis.
Together these facts force at least three scalene lines above that
threshold. They restrict the possible line types and menus. A uniform
upper bound on the height product of some parallel pair per grid remains
open.
[Two-line height theorem](WholeSquareHeronTwoLineHeight.md)

Lean checks the same- and opposite-parity implications, the signed
progression input, the quadratic-algebra arithmetic, the count for the
integer predicate `Physical`, the distinctness of projective shapes
and the two isosceles discriminant statements. The residual quadratic
description and the height consequence above are written calculations.
[Lean](../lean/WholeSquareHeronScalene.lean) · [Pinned axiom audit](../evidence/WholeSquareHeronScalene.kernel.log)
