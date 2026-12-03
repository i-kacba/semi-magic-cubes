# Integral rank tests and the visible Heron scale

For a positive integer grid of distinct cubes write \(D=d u^6\ne0\),
with \(d\) signed and sixth-power-free. The rank of the common
Heron curve is **at least two when \(u=1\)**, for both signs.
At higher scale the argument applies when enough physical marks
stay integral on the required short model. In particular a visible
part of the scale is necessary in the torsion-free nonsquare branch
and in the odd-square branch. The raw near-maximum rank-five test
also holds with its joint gcd hypothesis.
[Incoming packing report](../reviewed/vectors/packing/REPORT.md) · [Ghadermarzi](https://arxiv.org/abs/2204.10950v3)

## Wild primes without a grid census

Work in the original square order \(m_{ij}=g_{ij}^3\). On any two
rows, let \(A,B,C\) be their three column products of cube values.
Their common Heron value is \((A+B-C)^2-4AB\), for each row pair.

At 2 these products reduce to bits. If \(D\) is even then every
pair of row supports has overlap zero or two. At 3 take the signed
cube representatives \(0,1,-1\) modulo 9. The six signed line sums
are integers in \([-3,3]\), congruent modulo 9, so they are equal.
Their support-size parities are therefore all equal. The three
products of signed values belong to \(\{-1,0,1\}\). The Heron value
modulo 9 belongs to \(\{0,1,4,5,6\}\). Residue zero requires
overlap zero or two, and residue four requires overlap two.

Three overlaps of size two are impossible under common row and
column support parity. A row of size two forces both its columns
to have size three, violating parity. If there is no such row, all
three rows must have size three, also violating the overlap count.
Thus at 2 when \(D\) is even and at 3 when \(9\mid D\) there is a row
pair with zero overlap. All three raw products on it are divisible
by \(p^3\), since a nonunit cube is divisible by \(p^3\). The Heron
value is quadratic in the products. This gives
\[
 2\mid D\ \Longrightarrow\ 2^6\mid D,\qquad
 9\mid D\ \Longrightarrow\ 3^6\mid D,\qquad
 D\bmod9\in\{0,1,5,6\}.
\]
The binary support implication uses only nine Boolean entries in
Lean. The rest checks a single triple at a time and transfers via
the marginal sums and the actual cube residues. [Lean](../lean/WholeSquareHeronIntegralRank.lean)

Thus \(u=1\) implies \(d\) odd and \(v_3(d)\le1\). Both
\(16d\) and \(-432d\) are sixth-free short-model coefficients, since
their valuations at 2 are 4, and their valuations at 3 are at most
1 and 4, respectively. Ghadermarzi's hypothesis is this
**quasi-minimal short equation**, not global minimality of that
equation at 2 and 3. In the square branch \(d=m^2\) it follows that
\(m\) is odd, cube-free, prime to 3, and \(m^2\equiv1\bmod9\).
[Ghadermarzi, §1](https://arxiv.org/html/2204.10950v3#S1)

## Five and four integral points

In the additive order, the abscissae have at least five distinct
values. To check the collision argument, write the sorted cube
values as \(m+r_i+s_j\) with \(r_0=s_0=0\). Along a fixed line the
variable part of the cubed abscissa is proportional to
\(f(A)=(A+x)(A+y)/A\), where \(x,y\) are the shifts to the other
two lines. Its difference at \(B>A\) has sign \(1-xy/(AB)\).
The middle and largest lines increase strictly, and opposite
corners increasing in both indices compare by cancelling the common
two roots. If there were only four abscissae, the two chains through
\((0,0),(1,1),(1,2),(2,2)\) and
\((0,0),(1,1),(2,1),(2,2)\) would force
\(x_{00}=x_{01}=x_{10}\) and \(x_{12}=x_{21}\).
The equalities give \(be=1+c,\ cf=1+b\) and
\((1+b)(1+f)=(1+e)(1+c)\) for
\(b=r_1/m,c=s_1/m,e=r_2/m,f=s_2/m\). These force \(b=c\),
repeating two cells. The dual side has four distinct \(H\)'s.
An inversion-creating swap sorts two assigned columns against their rows:
the common opposite product decreases, and the other two products
keep their product while their sum decreases. In
\(H=a^2+a(b+c)+(b+c)^2-bc\) both varying quantities decrease.
Three such swaps from the identity to the reverse permutation
give the four distinct dual abscissae.
[Ordering proof, incoming kill report §4](../reviewed/vectors/kill/REPORT.md)

Good-prime reduction at \(p\equiv2\bmod3\) bounds rational torsion
orders by divisors of six. On \(E_{16d}\), rational 2-torsion
requires \(-16d\) to be a cube, impossible when \(d\) is odd.
Rational 3-torsion requires either \(d\) square (the zero abscissa)
or the sextic class of \(-27\) (the nonzero 3-division abscissa).
The latter and the class \(1\) are excluded by the rank-zero Fermat
cubic and the physical nontorsion mark. Hence the nonsquare curve
at \(u=1\) is torsion-free. A rank-one group with an affine integral
point has an integral generator on the same integral equation:
if the generator has a denominator at some prime, it lies in
the formal subgroup at infinity and so do its multiples.
Ghadermarzi Theorem 1.3 permits at most three positive absolute
indices greater than one, hence at most four integral abscissae.
Five distinct marks yield a contradiction.
[Physical rank floor](WholeSquareHeronRankDensity.md) · [Ghadermarzi, Theorem 1.3 and §6.1](https://arxiv.org/html/2204.10950v3#S6.SS1)

For \(d=m^2>0\) odd use \(E_{-432d}\). It has no 2-torsion by the
valuation at 2, and nonzero 3-torsion would force \(d\) a sixth
power, by the nonzero 3-division abscissa. The zero abscissa is
unavailable because the coefficient is negative. At \(u=1\) its
four distinct affine integral marks therefore exhaust the possible
indices if rank one holds. The generator is integral and its
index 1 must be among those marks.

With the short affine coordinates \(x=12H,y=-36N\), the doubling
slope has absolute value \(6H^2/N\). Its square minus the integral
\(2x\) is integral precisely when the slope is integral. At \(u=1\),
\(4H^3-3N^2=m^2\equiv1\bmod9\) implies \(3\nmid HN\), and \(N\) is
odd. For \(p\ge5\), an integral double and \(p\mid N\) give
\(p\mid H,m\). If the \(p\)-orders of \(N,m\) differ, the identity
gives \(3v_p(H)=2\min(v_p(N),v_p(m))\in\{2,4\}\), impossible.
It follows that \(N\mid m\), whereas \(H^3<N^2\) implies \(N>m\).
Thus neither index 2 nor its multiple 4 can occur.

At 2, the change \(x=4x',y=8y'+4\) gives the integral equation
\[
             y'^2+y'=x'^3+(-27m^2-1)/4.
\]
The last coefficient is odd, so reduction is smooth with three
points. All four marks give finite reductions since
\(x'=3H\) and \(y'=(-9N-1)/2\) are integral. Thus their indices are
prime to 3. Ghadermarzi's only index-5 case is \(E_{108}\), which
has the opposite coefficient sign. Theorem 1.1 rules out any
index greater than 5 with a prime factor below 11. Lemma 5.1 allows
at most one index from 11 through 28, and Theorem 1.2 at most one
from 29 onward. Together with index 1 this leaves at most three
indices. The four exceptional points of Theorem 1.1 do not weaken
Theorem 1.3 or any of these last index exclusions. In particular no
canonical-height lower bound needs to be applied to a small
exceptional coefficient in this argument.
[Ghadermarzi, Theorems 1.1–1.3 and Lemmas 3.13, 5.1](https://arxiv.org/html/2204.10950v3) · [Good model comparison, BES Lemma 26](https://arxiv.org/html/1610.05759#Thmtheorem26)

## The higher-scale test and its limits

On the short model for \(E_{16d}\), divide the raw coordinates by
\((s_Eu)^2,(s_Eu)^3\), where \(s_E=2\) if \(v_2(d)\ge2\) and
\(s_E=1\) otherwise. At each prime \(p\), a rectangle mark is
integral precisely when
\[
       v_p(4P_{rc})\ge2v_p(s_Eu).
\]
The ordinate then follows from the curve equation. On the dual
short model use \(s_F=2^{[v_2(d)\ge2]}3^{[v_3(d)\ge3]}\) and the
same test with \(12H\). In the torsion-free nonsquare branch, five
distinct integral rectangle abscissae suffice. The integral test
does not require that they constitute complete packets.

The wild-prime congruences give \(2\mid u\) for even \(d\) and
\(3\mid u\) whenever \(v_3(d)\ge2\). If \(3\nmid u\), then
\(D\equiv d\bmod9\), so \(d\bmod9\) must be \(1,5,6\).
In particular an odd square class with \(3\nmid m\) and
\(m^2\equiv4,7\bmod9\) needs \(3\mid u\) even before imposing
the rank-one condition.

Let \(G=\prod_\sigma G_\sigma\), where \(G_\sigma\) is the gcd of
the six roots off the permutation \(\sigma\). Its factors have
disjoint prime supports, and \(G\mid u\). At any prime of
\(G_\sigma\), each rectangle contains at least two off-permutation
roots and every paired product in a row or column packet contains
at least one. Hence \(u=G\) makes every short-model \(E\) abscissa
integral, including the possible extra factor 2, and makes all
\(H/u^2,N/u^3\) integral by their homogeneous degrees. If \(s_E=1\),
the exact ordinary denominator identity makes all rectangle marks
integral when \(u\mid2G\). Thus rank one on a torsion-free \(E\)
requires \(u/G>2\) for \(s_E=1\), or \(u/G>1\) for \(s_E=2\).
The \(E\) condition is a torsion-free test. In particular a signed
class \(d=4a^3\) can have rational 2-torsion. The eight-point bound
from Theorem 1.3 cannot be used on both torsion translates at once.
Ghadermarzi's torsion-2 analysis is separate and its quoted
point caps alone do not contradict the guaranteed five abscissae.
[Permutation cancellation](WholeSquareUnitaryScale.md#the-nine-reduced-denominators-and-their-contents) · [Ghadermarzi, §6.2](https://arxiv.org/html/2204.10950v3#S6.SS2)

For **any odd square class \(d=m^2\)** the dual argument extends to
four distinct marks with integral \(H_1=H/u^2,N_1=N/u^3\).
It includes \(u=G\). These scaled coordinates still satisfy
\(4H_1^3-3N_1^2=m^2\) and \(N_1>m\). The following cases account
for the additional wild digits and height exception.

- If \(3\nmid m\), \(H_1\) is a unit at 3 and \(N_1\) is odd.
  The doubling argument above at the tame primes gives
  \(N_1\mid3m\) instead of \(N_1\mid m\). Since \(N_1>m\) and the
  quotient is odd, the only possibility is \(N_1=3m\). Then
  \(H_1^3=7m^2\), which by cube-freeness of \(m\) forces
  \(m=H_1=7,\ N_1=21\). The double has \(x=28\), which is not a
  multiple of 12. Under the rank-one hypothesis the four chosen
  marks exhaust the integral abscissae, and \(28\) is unavailable
  among them. This eliminates the double even on
  \(E_{-21168}\), one of Ghadermarzi's explicit exceptions.
  The good model at 2 still has three points.
- If \(v_3(m)=1\), the displayed discriminant equation with
  integral \(H_1,N_1\) cannot have depth 2. Indeed \(3\mid H_1\),
  and the term \(3N_1^2\) either has depth 1 or at least 3.
- If \(v_3(m)=2\), depth 4 in that identity requires cancellation
  between terms both of depth 3. Thus
  \(v_3(H_1)=v_3(N_1)=1\). Put \(m=9m_0\),
  \(h=H_1/3,\ n=N_1/3\). The short model is now
  \(y^2=x^3-48m_0^2\), with points \((4h,-4n)\) and
  \(4h^3-n^2=3m_0^2\). The doubling test is \(n\mid6h^2\).
  Here \(n\) is odd and a unit at 3. At \(p\ge5\), an integral
  double again forces \(v_p(n)=v_p(m_0)\) at each \(p\mid n\).
  This would give \(n\mid m_0\) against \(n>3m_0\).
  The good 2-model with the same change has last coefficient
  \((-3m_0^2-1)/4\), also odd. Thus the marked indices are
  prime to 3 and the negative short coefficient excludes index 5.

The same three-index contradiction follows in both viable cases.
In particular a rank-one grid in an odd square class requires
\(u>G\). This extension uses four specified integral scaled
\(H,N\) pairs. Even square classes at higher scale have a
different short equation at 2 and this argument does not give
the order-three reduction there.

The unresolved alternative is explicit. At a tame prime \(p\mid u\)
with all roots units, all nine \(P_{rc}\) are units. All six \(H\)
are units as well: \(H\equiv0\) and \(D\equiv0\) would force
\(N\equiv0\), contradicting \(N=s_1H-s_3\) with \(s_3\) a unit.
The whole depth \(v_p(u)\) is therefore in every marked denominator.
The existing local families realize this situation at fixed
\(d\ne0\), with arbitrary depth at eligible primes. Thus local
conditions alone do not force even one complete integral packet.
This statement permits global arithmetic to exclude such profiles.
[Fixed-twist local denominator examples](WholeSquareUnitaryScale.md#local-obstructions-at-fixed-twist)

There is a global upper restriction on the mass of these common
primes in rank one. Let \(Q=\prod p^{v_p(u)}\) over the tame scale
primes at which all nine roots are units. All the indicated marks
belong to the intersection of the formal subgroups at these depths.
Each nonzero point in that subgroup has canonical height at least
\(\log Q-.62\), by the Lattès estimate below. In a torsion-free
rank-one \(E\), the five distinct abscissae give an absolute
index at least five in this subgroup. Hence
\[
 25(\log Q-.62)\le2\log Z+1.064 .
\]
For odd square \(d\) use the torsion-free dual curve and four
distinct abscissae, giving
\(16(\log Q-.62)\le2\log Z+2.51\).
These upper bounds use the raw integral coordinates, for which
\(X_E\le4Z^4,\ X_F\le72Z^4,\ |D|\le3Z^{12}\).
They constrain collective depth at all-unit primes. The remaining
moving nonunit primes and the distribution of integrality among
marks still prevent a universal rank-two floor at every scale.

## Near-maximum raw discriminant

Use the half-abscissa Néron–Tate height throughout. For a Mordell
equation with coefficient \(K\) put \(t=x^3/K\). The duplication
forms on \(t=A/B\) are
\(A(A-8B)^3,64B(A+B)^3\). At coprime integral inputs their gcd
divides \(2^6 3^6\): at 2 the odd input cases give the bound 6,
and at 3 the two factors \(A+B,A-8B\) differ by \(9B\), so their
common order is at most 2. The unreduced maximum has bounds
\((7/8)^3\max(|A|,|B|)^4\) and \(729\max(|A|,|B|)^4\).
For the archimedean lower bound, if \(|A|\ge|B|\), the first
form suffices outside \(1/64<B/A<1/4\) and the second suffices
inside. If \(|B|\ge|A|\), the second suffices for
\(|1+A/B|\ge1/4\) and the first otherwise.
Summing the duplication defects gives
\(\frac16 h(t)-.62\le\widehat h\le\frac16 h(t)+.37\).
With \(x=A/b^2\) in lowest terms, the main term is
\(\log b+\frac16\log(|K|/\gcd(A^3,|K|))+
\frac12\log\max(1,|x|/|K|^{1/3})\). This follows by clearing the
denominator of \(t=A^3/(K b^6)\). Ghadermarzi also uses the
half-height convention; PARI's rational output is twice this.
[Ghadermarzi, Lemma 2.1 discussion](https://arxiv.org/html/2204.10950v3#S2) · [Helfgott–Venkatesh, §3](https://arxiv.org/abs/math/0405180)

Let \(L=\log Z\). The three report hypotheses
\(L\ge1000,\ |D|\ge Z^{12-1/100}\) and
\(\max_i\gcd(X_i^3,16|D|)\le Z^{1/100}\)
give \(\widehat h(Z_i)\ge1.996L\) for every raw rectangle mark.
For off-axis pairs the common transversal chords have raw
numerator bound \(36Z^8\) and denominator root at most \(Z^2\)
before cancellation. The same-axis chord numerator bound is
\(256Z^{12}\) and its denominator root at most \(4Z^4\).
The formula for height therefore gives upper bounds \(4L+2.17\)
and \(6L+3.15\) for **each** of the sum and difference in the two
types. If the off-axis abscissae coincide, the plus formula is
the tangent and the difference is the origin. Parallelogram and
the lower diagonal bound give absolute correlations less than
\(.01\) and \(.51\), respectively.

In the smallest row and smallest column, at most one pair
collides in each. Dropping one from each collision, away from
their common corner when both occur, leaves \(n=9,8,7\) and at
most \(s=18,14,10\) same-axis pairs. The unit Gram trace bound
\[
 \operatorname{rank}\ge
 \frac{n^2}{n+2s(.51)^2+(n(n-1)-2s)(.01)^2}>4
\]
is strict in each case. Thus the nine marks already have rank at
least five, giving the same floor to the ambient class. The bound
uses the raw \(D=d u^6\) and the raw gcd, not the size of \(d\).
For example \(G^6\) divides each of those gcds, by the two
off-permutation factors in each raw rectangle and \(G\mid u\).
The gcd hypothesis in particular forces \(G\le Z^{1/600}\).
To use the test in lower rank, at \(L\ge1000\) at least one of
its two raw inequalities must fail. Any parameter-density bound
for rank five applies only to classes admitting one grid that
satisfies both raw tests.

## Relation to absolute height bounds

Lang-type lower bounds for nontorsion heights, such as the explicit
Voutier–Yabuta cases, constrain multipliers when the mark heights
are bounded. A general rank-dependent integral count in the
Lang–Silverman setting is much larger than the five or four marks
here: Ghadermarzi's introduction reports \(3.28\cdot10^{33}\)
from Gross–Silverman in rank one with integral \(j\).
Ghadermarzi's sharp cyclic bound supplies the necessary
small count only after checking integrality. Habegger's bounded
height theorem applies to the geometric open with its subgroup
hypotheses. In the full rank-one sector it gives an upper height
qualitatively, while the two-parallel-packet argument gives an
explicit cutoff independently of integrality. The single cyclic
packet bound \(\log|d|<552\) controls the class even at arbitrary
ambient rank, but does not by itself control the scale.
[Ghadermarzi, §1 for the Lang comparison](https://arxiv.org/html/2204.10950v3#S1) · [Habegger scope on the Heron variety](WholeSquareHeronHabegger.md) · [Cyclic class bound](WholeSquareHeronCyclicHeight.md)

For the report's separate rank-two height criterion, the use of
\(\ell_F=(\log|B_F|)/36-1.3\) is conservative in all four
Voutier–Yabuta cases on the sixth-free model. The least logarithmic
coefficient is \(1/36\), and the largest subtracted constant is
less than \(1.3\). A signed free index of absolute value at least
four for negative \(D\), or three for positive \(D\), combined with
the raw upper bound \(2\log Z+2.51\), gives the stated criterion.
For negative \(D\) the four distinct dual marks lie in the real-log
arc \((0,1/10)\), and a nonzero torsion target has distance at
least \(1/3\) from the identity after excluding the rank-zero
order-six class. For positive \(D\) their arc is \((0,1/3)\)
and only 2-torsion can occur. Both signs of a free index can occur
there only when its logarithm modulo \(1/2\) is in \((1/6,1/3)\).
That interval and its double are disjoint modulo \(1/2\), so
absolute indices 1 and 2 supply at most three marks.
[Real arcs, incoming ranksieve report §1](../reviewed/vectors/ranksieve/REPORT.md) · [Voutier–Yabuta, Theorem 1.2](https://arxiv.org/html/1305.6560v4#S1.Thmtheorem2)

The projective form of the inverse cancellation yields
\(\log Z\le\tfrac12\sum_i h(w_i)\) for the nine algebraically
normalized fixed-cubic abscissae \(w_i\). It uses the projective
fourth-power root table and the fact that clearing the inverse
leaves squares of monomials with one numerator or denominator
choice at each of the nine slots. The two-packet height cap
\(3\sum_i h(w_i)\le8\cdot1\,221\,748+21\log2\) then yields
\(\log Z<1\,629\,000\), with no penalty for the sextic class or
its scale. Ambient rank one makes every packet cyclic, so this
applies even when none of the marks is integral. The integrality
tests above restrict which scales could occur below that cutoff.
[Projective transfer and explicit cutoff](WholeSquareHeronRankOneCutoff.md) · [Rational inverse cancellation](WholeSquareHeronSmallTwist.md)

The Lean audit covers the wild-prime transfer, the collision
identity, homogeneity and the additional depth-four calculation
at 3, the good 2-model transformations, the exceptional double,
the index-count implication and the packing constants.
The arithmetic theorems about elliptic reduction, torsion and
integral multiples, and the Lattès height and lattice arguments
are stated written inputs. [Lean](../lean/WholeSquareHeronIntegralRank.lean) · [Pinned axiom audit and exact source SHA-256](../evidence/WholeSquareHeronIntegralRank.kernel.log)
