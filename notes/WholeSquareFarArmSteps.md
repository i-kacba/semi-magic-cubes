# Height from two far-arm steps

Let \(g\) be a sorted additive grid of positive distinct integer roots. For
\(i<k\) and \(j<l\), write \(d=g_{kl}\), \(U=g_{2l}\), \(V=g_{k2}\) and
\(Z=g_{22}\). The far steps are \(a=U-g_{2j}\) and \(b=V-g_{i2}\).
Their gaps are \(A=U^3-g_{2j}^3\) and \(B=V^3-g_{i2}^3\).

## The common ninth cube

The same \(A,B\) occur at the selected rectangle, whose southeast steps
are \(\alpha=d-g_{kj}\) and \(\beta=d-g_{il}\). Every chord from \(x\) to \(y\)
with step \(h=y-x>0\) satisfies
\[
4(y^3-x^3)=h[3(y+x)^2+h^2],\qquad
h y^2<y^3-x^3\le3h y^2 .
\]
For \(R=d-\alpha-\beta\), the rectangle identity gives
\[
R^3-g_{ij}^3=3\alpha\beta(2R+\alpha+\beta).
\]
Since \(R-g_{ij}\) is a positive integer, \(R^3-(R-1)^3\) is a lower
bound for the right side. If \(m=\alpha\beta\) and \(d>5m\), then
\(\alpha+\beta\le2m\) and \(R\ge3m+1\). On that range
\(3R^2-3R+1>6mR+6m^2\), exceeding the right side. Thus \(d\le5\alpha\beta\)
and
\[
 Z^2<A+B<d^3,\qquad
 d^5\le45abU^2V^2\le45abZ^4.
\]
The lower bound uses the ninth cube \(U^3+V^3=Z^3+d^3\) and \(U,V\le Z\),
which together give \(Z^2<U^2+V^2\). The weighted upper bound also gives
\(d^5\le45AB\). Hence \(A,B\le T Z^2\) and \(Z\le Ld\) imply
\(Z\le45T^2L^5\). If the two steps end at \(Z\), then \(Z\le5ab\)
directly. [Lean bounds](../lean/WholeSquareFarArmSteps.lean)

## One arm ending at the largest root

Suppose \(k=2\). The other orientation follows by transposing the grid.
Put \(C=45ab\), \(M=12aC\), \(L=100M^6\). The upper bound above cancels
\(d^2\) and gives \(d^3\le CZ^2\). For \(Z>2C\), the full vertical span
of cubes in the far column is less than \(CZ^2\), so
\(q=Z-g_{02}\le C\) and \(g_{12}>Z/2\). Write \(r=g_{12}-g_{02}\),
\(x=g_{1l}\), \(u=g_{0l}\), and \(c=g_{1l}-g_{1j}\). Then \(Z^2<4x^3\),
and the horizontal middle step satisfies \(a<c\le12aC\).

The leading coefficient of the comparison of two horizontal chord
equations and the two vertical spans is
\[
E=a^3q^2-c^3r^2.
\]
If \(E=0\), the near-square identities give the difference of two
integer squares
\[
3a\big[(cr(2d-a))^2-(aq(2x-c))^2\big]=(c^3-a^3)(cr)^2 .
\]
Its positive factorization gives \(d\le M^7\). If \(E\ne0\), the same
chord identities give
\[
9|E|Z^4\le 9M^4d^5+8M^4 Z^2(u^3+9M^2Z).
\]
For \(d,Z\ge L\), this inequality precludes \(Lu^3\le d^3\). Consequently
\(d^2\le Lu^2\), and all three horizontal steps across the same column pair
are at most \(3aL\). The checked reduction has an explicit parallel-step
height-cap premise. The external superelliptic theorem of
Bérczes–Evertse–Győry supplies it with
\(B_{\mathrm{par}}(K)=\lceil \exp(12^{17172}K^{36450})\rceil\).
The resulting height cutoff for fixed \(a,b\) is the maximum of
\(L^2\), \(M^{21}\), and \(B_{\mathrm{par}}(3aL)\).
[Lean reduction](../lean/WholeSquareFarArmStepsLeading.lean) · [Parallel-step bound](increment_height.md) · [Effective theorem](https://arxiv.org/pdf/1301.7168#page=4)

## Remaining shapes

For disjoint arms the only selected rectangle has \(i=j=0,\ k=l=1\).
The missing adjacent gaps sum to \(Z^3-d^3\). The verified bounds permit
\(Z^{2/3}<d\le(45ab)^{1/5}Z^{4/5}\), leaving fixed-parameter finiteness in
this range open. A global bound also requires uniform control when both
smallest adjacent gaps lie on one axis, and when every transverse choice
has a gap exceeding \(TZ^2\) or has \(Ld<Z\). The existing fourth-power
lower bound on axial gaps is compatible with these regimes.
[Lean position and dichotomy](../lean/WholeSquareFarArmSteps.lean) · [Axial lower bound](../lean/WholeSquareSharpAxialGap.lean)

The completely disjoint position admits an unbounded family of positive
distinct additive integer values with five certified cubes. For every integer
\(t\ge40\), take \(U=3t\), \(V=4t\), the far steps \(a=b=1\), and
\(Z=W-2\), where \(W^3\le91t^3<(W+1)^3\). Then \(Z>4t\), the fifth
certified cube is \(Z^3\), and the other four values are forced by
\(D=91t^3-Z^3\) and the two small gaps. Both gaps are at most \(3Z^2\) and
are the two smallest adjacent gaps. The remaining arithmetic condition is
that all four northwest values be cubes. A cutoff for this disjoint
configuration must use some of that cubicality.
[Lean construction](../lean/WholeSquareFarArmStepsControl.lean)
