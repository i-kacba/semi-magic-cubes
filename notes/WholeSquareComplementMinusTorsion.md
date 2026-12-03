# Rational torsion on the minus marks of the complement sextic

Let \(Q\in(0,1)\) be the common product of the two complement factorizations on a normalized full grid. Set \(s=4Q-2\), \(d=-s-2=-4Q\), and use
\[
 E_-:\quad y^2=x^3+(3x-d)^2 .
\]
For a factorization \((1-u^3)(1-v^3)=Q\) with \(0<u,v<1\), put \(X=u/v\), \(Y=2u^3-(X^3+1)\). A finite minus image with \(X\ne1\) has
\[
 x=\frac{4QX}{(X-1)^2},\qquad y=\frac{dY}{(1-X)^3},\qquad
 1+\frac{x}{Q}=\left(\frac{X+1}{X-1}\right)^2 .
\]
Swapping \(u,v\) negates the minus image. Thus each nonzero mark can be oriented by \(X>1\), giving \(x>0,\ y<0\), on the connected real arc from \(O\) to \(T=(0,d)\). This arc is \((0,1/3)\) in the oriented group circle. Off the crossed tie, both marks lie on this arc and have different abscissae. On the tie there is only the diagonal mark on the arc, and \(Q\) is a square. These facts use the strict rectangle ordering and positivity. The arguments below use only the two actual factorizations and rational lifts, so they apply in particular after imposing the common axis scale and ninth cell. [Mark equations, orbit separation and tie](../lean/WholeSquareComplementSexticMarks.lean) · [Lift square in Lean](../lean/WholeSquareComplementMinusTorsion.lean)

Mazur's classification and the rational flex give connected rational torsion of order \(3,6,9\), or \(12\). Rank zero would put both marks inside that cyclic subgroup. For order \(9\), the two possible angles are \(1/9,2/9\), hence the points are \(P,2P\) with \(3P=T\). For order \(12\), the possible angles are \(1/12,1/6,1/4\). Two distinct marks then include an order-\(12\) or an order-\(6\) mark. [Mazur's classification](https://www.numdam.org/item/PMIHES_1977__47__33_0/) · [Arc count in Lean](../lean/WholeSquareComplementMinusTorsion.lean)

## Orders six and twelve

Use the cubic descent homomorphism \(\delta:E_-(\mathbb Q)\to \mathbb Q^\times/\mathbb Q^{\times 3}\) defined by the flex tangent \(\ell=y+3x-d\). Its divisor is \(3(T)-3(O)\). Evaluating \(\ell\) on a degree-zero divisor disjoint from \(T,O\) gives the homomorphism: by Weil reciprocity, changing the representative by a principal divisor multiplies the evaluation by a cube. At a point in the support one can use the leading coefficient in a local parameter, whose choice changes the value by a cube. The descent evaluation at \(T\) is obtained from
\[
 \ell=\frac{x^3}{y-3x+d},
 \qquad \delta(T)=[(2d)^{-1}]=[Q]^{-1}.
\]
Here \(x\) is a local parameter at \(T\), and the leading coefficient of \(\ell\) at \(O\) is a cube with the conventional parameter \(-x/y\). Equivalently this is the usual descent on the Tate equation \(Z^2-6xZ+2dZ=x^3\) with \(Z=\ell\). On a physical minus mark,
\[
 \ell=\frac{2d(u^3-1)}{(1-X)^3},\qquad
 \delta(P)=[Q A],\quad A=1-u^3,\quad B=1-v^3,\quad Q=AB .
\]

An order-six point on the arc satisfies \(2P=T\). Its descent equation forces \(Q^3 A^2\) to be a cube, and therefore \(A\) is a cube. An order-twelve point on the arc satisfies \(4P=T\). Its descent equation forces \(Q^2 A=A^3 B^2\) to be a cube, and therefore \(B\) is a cube. Each conclusion is impossible by Fermat at exponent three for \(0<u,v<1\). This removes two of the three allowed angles in the cyclic order-twelve case without needing to enumerate specializations of \(X_1(12)\). [Tangent and Fermat certificates](../lean/WholeSquareComplementMinusTorsion.lean)

## Order nine and the two lift squares

Use the Tate normal form for the pointed elliptic curve \((E_-,P)\),
\[
 y_T^2+(1-c)x_T y_T-b y_T=x_T^3-b x_T^2,\qquad P=(0,0).
\]
The tangent and secant lines \(y_T=0\) and \(y_T=cx_T\) give \(2P=(b,bc)\) and \(3P=(c,b-c)\). Put \(h=b-c\). Completing the square gives monic coordinates \((x_T,Z)\) with \(Z=y_T+(1-c)x_T/2-b/2\). At \(3P\), \(2Z_T=h-c^2\) and twice the derivative of the cubic is \(c^3+c^2-3ch-h\). The condition that \(3P\) is a flex is
\[
 (c^3+c^2-3ch-h)^2-(h-c^2)^2(1+6c+c^2-4h)
   =4(h^3+c^3h-c^5)=0 .
\]
Here \(c\ne0\) since \(3P\ne\pm P\), and the equation forces \(h\ne0\). Taking \(t=c^2/h\) gives the \(X_1(9)\) parametrization \(c=t^2(t-1),\ h=t^3(t-1)^2\). In terms of \(K=t^3-3t^2+1\), the completed-square ordinate of the flex is \(-t^3(t-1)^3/2\) and its tangent slope is \(-K/2\). The map to \(E_-\) translates \(x_T\) by \(-c\) and scales by \(\lambda^2,\lambda^3\), where \(\lambda=6/K\) to normalize the tangent slope to \(-3\). Consequently
\[
 Q=(3t(t-1)/K)^3,\quad x(P)=-\lambda^2t^2(t-1),\quad
 x(2P)=\lambda^2t^3(t-1)^2 .
\]
Both lifts would require the rational squares
\[
 1-\frac{4K}{3t(t-1)^2},\qquad 1+\frac{4K}{3(t-1)}. \tag{1}
\]

Write \(t=m/n\) in lowest terms, \(C=m^3-3m^2 n+n^3\). Clearing squares in (1) shows that the two integers
\[
 A_9=3m[3m(m-n)^2-4C],\qquad B_9=3(m-n)[3n^2(m-n)+4C]
\]
are squares. If \(3a\) is an integer square then \(3\mid a\). Applying this to \(A_9,B_9\) and reducing mod \(3\) forces \(m,n,m-n\) to be units and \(m+n=3k\) for an integer \(k\). Substituting \(m=-n+3k\) gives
\[
 \begin{split}
 A_9 &=27 m\,(-4 n^2 k+9n k^2-3k^3),\\
 B_9 &=27 (m-n)\,(-2n^3+13 n^2 k-24n k^2+12k^3).
 \end{split}
\]
A square of the shape \(27a\) again implies \(3\mid a\). The first equation forces \(k=0\bmod3\), while the second forces \(k=2n\bmod3\). This contradicts \(3\nmid n\). It rules out two finite positive marks of order nine on the same curve. On the crossed tie, an individual order-nine diagonal mark also fails: \(3P=\pm T\) implies \(\delta(T)=1\), so \(Q\) is a cube, and \(Q=(1-r_{12}^3)^2\) would make \(1-r_{12}^3\) a cube. [Tate identity, lift squares and integer congruences in Lean](../lean/WholeSquareComplementMinusTorsion.lean)

## Crossed tie and order four

The only remaining rank-zero case is a crossed tie with the diagonal minus mark of order four. Let its double be the real two-torsion point on the identity component. Its abscissa is the largest root of \(x^3+(3x-d)^2\). Every real root is negative. At a root \(e\), \((-e)^3=(3e-d)^2\), so the rational largest root has the form \(-w^2\) with \(w>0\), and \(4Q=3w^2\pm w^3\). The plus polynomial \(3w^2+w^3\) is strictly increasing on positive inputs and reaches \(4\) at \(w=1\). Its unique solution for \(4Q\) is smaller than every solution of the minus sign. Thus the largest root corresponds to the plus sign and \(0<w<1\).

After shifting the largest root to zero, write \(v=x+w^2\). The model is \(y^2=v(v^2+A v+B)\), with \(A=9-3w^2\), \(B=3w^3(w+2)\). The tangent at the order-four point goes through the two-torsion origin. Intersecting its line \(y=m v\) with the cubic shows that \(v^2=B\) and \(m^2=A+2v\). Set \(z=v/w^2\), so that
\[
 z>3,\qquad w(z^2-3)=6,\qquad x=w^2(z-1),\qquad Q=w^2(w+3)/4 .
\]
The extra order-four ordinate condition is \((z-1)(z+3)\) a square, since
\[
 (z^2-3)^2(A+2v)=9(z-1)^3(z+3).
\]
This is a conic parameter condition for a point of order four together with \(T\) of order three, hence for a point of order twelve.

On the tie \(Q\) is a square, so the following three expressions must be squares:
\[
 H=(z-1)(z+3),\qquad J=w+3=\frac{3(z^2-1)}{z^2-3},\qquad
 L=1+\frac{x}{Q}=\frac{4z^2+3z-9}{3(z+1)} .
\]
They are incompatible over \(\mathbb Q_3\). If \(v_3(z)<0\), then \(v_3(J)=1\). If \(z\equiv1\bmod3\), then \(v_3(H)=v_3(z-1)\) while \(v_3(J)=1+v_3(z-1)\). If \(z\equiv-1\bmod3\), then \(H\equiv2\bmod3\). Finally if \(z=3u\) is integral at 3 and divisible by 3, then \(v_3(L)=1\), since \(4u^2+u-1\) has no root modulo \(3\).

The Lean proof clears the three squares for \(z=m/n\) in lowest terms, obtaining \((m-n)(m+3n)\), \(3(m^2-n^2)(m^2-3n^2)\), and \(3n(m+n)(4m^2+3mn-9n^2)\). The case \(m\equiv n\bmod3\) is checked by taking the product of the first two squares and cancelling the square \((m-n)^2\), leaving \(3\) times a unit. The other cases reduce as above. The obstruction uses the order-four ordinate condition, the rational diagonal lift, and the crossed equality. [Order-four formulas and the three-square contradiction](../lean/WholeSquareComplementMinusTorsion.lean)

If one omits the ordinate condition on the tie, the other two squares give \(W^2=(z^2-3)(z-1)(4z^2+3z-9)\), a squarefree quintic of genus two. Away from the tie, the order-four conic and the lift condition have disjoint branch sets of respective sizes two and four, giving a fixed genus-three cover. Those two fixed curves offer qualitative finiteness routes. The three-square obstruction excludes the whole rank-zero layer directly.

## Consequence for the full grids and the rank test

Every full grid, including a crossed tie, has \(\operatorname{rank}E_-(\mathbb Q)\ge1\). Off the tie at least one of the two marks has infinite order. On the tie the diagonal mark itself has infinite order. Thus the rank-zero layer, including the pair \((1,0)\), is empty without a rational-point finiteness theorem.

The plus quotient has rank at least one on every full grid. The two quotients are non-CM and nonisogenous over \(\mathbb Q\) there. Their \((-3)\)-twist isogeny identifies the quadratic anti-invariant part of the common elliptic target with the minus factor up to isogeny. Over \(\mathbb Q(\sqrt{-3})\) the rank of the full target is therefore the sum of the two rational quotient ranks. The rank is at least two on every full grid, so it never satisfies the strict two-map Demjanenko–Manin inequality. The subgroup generated by the marked images also has rank at least two after transport to the common target, since a nontorsion image in each sign gives independent vectors in different quadratic eigenspaces. The same rank lower bound follows for the Jacobian over \(\mathbb Q\) from the product isogeny. A uniform height estimate for \(Q\) would therefore require a different arithmetic input. [Plus rank and twist](WholeSquareComplementSexticMarks.md) · [Finite menu of \(Q\)](../lean/WholeSquareCornerComplementProduct.lean) · [Demjanenko–Manin rank condition](https://arxiv.org/abs/1609.04615)

Lean checks the coordinate and congruence identities, the Fermat contradictions, and the real cyclic order enumeration. The group-theoretic descent, torsion classification, passage to Tate form, and rank interpretation are written arguments. [Module](../lean/WholeSquareComplementMinusTorsion.lean) · [Pinned audit](../evidence/WholeSquareComplementMinusTorsion.kernel.log)
