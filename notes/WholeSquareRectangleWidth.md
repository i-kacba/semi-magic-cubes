# The smallest normalized width of one rectangle

For a sorted positive cube grid, each of the nine rectangles has roots \(a,b,c,d\) in northwest, northeast, southwest, southeast order. Put
\[
 G=\gcd(b-a,c-a,d-a),\qquad W=(d-a)/G.
\]
The three differences from \(a\) generate the gcd of all six differences. The minimum over the nine choices is therefore invariant under scaling the grid. The four-root content \(s=\gcd(a,b,c,d)\) is a separate integer. Write \(a_0,b_0,c_0,d_0\) for the primitive corner roots obtained by dividing by \(s\). [Lean definitions and bounds](../lean/WholeSquareRectangleWidth.lean)

## Effective shape menu and the exact first width

Dividing by \(s\) divides \(G\) by \(s\) and leaves \(W\) unchanged. Work temporarily in the primitive rectangle and put \(M=b+c-a-d>0\). The common step lemma gives \(G^2\mid M\), since a prime of \(G\) dividing \(d\) would divide all four primitive roots. The mixed difference is divisible by \(6\) by cubing modulo \(6\). Thus \(D=M/G\) satisfies \(G\mid D\) and \(6\mid D^2\), so \(D\) is a positive multiple of \(6\). [Common step lemma](../lean/WholeSquareRootStepProduct.lean)

Let \(L=d-a\), \(S=a+d\), and \(T=b-c\). The equality of the two opposite cube sums gives
\[
 3SL^2=3S(SM+M^2)+M^3+3(S+M)T^2 .
\]
In particular \(SM+M^2<L^2\), so \(2Md=M(S+L)<L^2+ML-M^2\le 5L^2/4\). Using \(G^2\le M\) gives the bound on the primitive shape
\[
 8d_0<5W^2 .
\]
A width cap therefore gives an explicit integer box for the primitive corner shapes, including for a rectangle chosen separately on each grid.

For the exact lower bound let \(B=(b-a)/G\) and \(C=(c-a)/G\). Expanding the cube equality gives, with \(t=a/G>0\),
\[
 3Dt^2=3(W^2-B^2-C^2)t+W^3-B^3-C^3 .
\]
If \(B^3+C^3\ge W^3\), then \(B^2+C^2>W^2\) by \(B,C<W\). Both terms on the right would be nonpositive. Hence
\[
 (W+D)^3=(B+C)^3\le4(B^3+C^3)<4W^3.
\]
Together with \(D\ge6\) this forces \(W\ge11\). At \(W=11\), \(D=6\) and \(\{B,C\}=\{8,9\}\). The other distinct pair \(\{7,10\}\) fails \(B^3+C^3<W^3\). The quadratic then factors as \((t-1)(t+5)=0\), giving the unique primitive rectangle \((1,9;10,12)\) up to transposition. It realizes width \(11\) as a rectangle. Existence of a full grid on this slice is open.

## Exact completion on the elliptic product

Reorder the selected two rows and columns first, keeping their internal order. Divide the entire grid by \(s\). The five exterior roots \(x,y,u,v,w\) satisfy
\[
 y^3-x^3=h,\qquad v^3-u^3=k,\qquad w^3=x^3+u^3-a_0^3,\qquad
 h=b_0^3-a_0^3,\quad k=c_0^3-a_0^3 .
\]
The first two equations are the product \(E_h\times E_k\), and the last equation is the actual common ninth root. Conversely, the three equations and the corner identity give the additive nine-cube table for every positive distinct rational completion. Sort rows and columns by their cube offsets and clear the least common denominator to recover the primitive grid. Write \(P=\operatorname{den}(x)=\operatorname{den}(y)\), \(Q=\operatorname{den}(u)=\operatorname{den}(v)\), and \(R=\operatorname{den}(w)\). The ninth equation gives
\[
 s=\operatorname{lcm}(P,Q)=\operatorname{lcm}(P,R)=\operatorname{lcm}(Q,R).
\]
The arguments are independent of whether the omitted row or column comes before, between, or after the selected rows or columns, and the ninth entry may be the minimum. The Lean transfer uses an injective map from primitive grids at each labelled rectangle to the positive distinct rational completion locus. [Primitivity and the exact scale](../lean/WholeSquareNineCornerCharts.lean) · [Ninth-root denominator equalities](../lean/WholeSquareEllipticDenominatorGcd.lean)

Bounding the minimum width leaves a finite union of these surfaces. On each shape the product map is generically finite, with degree three after adjoining the ninth root. The existing smooth compact model is of general type and its geometric curves of genus at most one lie outside the positive distinct locus. Thus a proper closed constraint on the image of the eligible rational points in the product suffices. Pull it back and apply Faltings to the higher-genus curve components. Conversely finiteness of eligible points implies such a proper closed constraint. Weak Bombieri–Lang for these finitely many surfaces supplies the constraint. Proving it unconditionally for the full rational locus remains the missing step even on the first width slice. [Geometry and arithmetic hypotheses](WholeSquareFixedRectangleAlbanese.md)

## One more scalar and effectivity

- A finite list for **one** of \(x,u,w\) suffices for qualitative finiteness of the bounded-width slice. With \(x\) fixed, the opposite side and the ninth root give the three cubes \(t,t+k,t+(x^3-a_0^3)\). The three offsets are distinct. Collisions would repeat a grid entry. The case with \(u\) fixed is symmetric. With \(w\) fixed, use \(x,y,-u\) to obtain offsets \(0,h,-a_0^3-w^3\). For any offsets \(0,H,K\) in these cases, let \(z\) be the product of the first two roots divided by the third. The ordinate \(Y=2t+H-z^3\) satisfies
  \[
  Y^2=z^6+(4K-2H)z^3+H^2 .
  \]
  Its polynomial is squarefree since \(HK(K-H)\ne0\). The ordinate and abscissa recover \(t\), and the five rational roots are then unique. This is the existing monic smooth-sextic finiteness input applied to the full completion. [Lean slices](../lean/WholeSquareRectangleWidth.lean)

- One bounded **intrinsic side denominator** \(\min(P,Q)\) is already enough. For a fixed gap \(h\) and a bounded common denominator \(P\), write \(x=X/P,\ y=Y/P\). The integral gap gives \(Y^2<Y^3-X^3=hP^3\), an effective finite menu for the first side. The other side and the ninth root are then on the smooth-sextic slice above. A fixed finite prime support for one side denominator also suffices, by effective \(S\)-integral points on the corresponding fixed elliptic curve. If \(w\) is the smallest of the real roots, the inequalities \(0<w<a_0\) and \(R\le M\) likewise enumerate \(w\). These enumerations of the projected coordinate leave a rational-point finiteness input on the remaining curve. [Intrinsic denominators and effective \(S\)-integrality](WholeSquareFixedSectionEffective.md)

- An upper bound for **any two** of \(P,Q,R\) bounds \(s\) explicitly by their product. Each pairwise lcm gives its exact value. The kernel-checked bound is \(Z^2<4(sd_0)^3\) for the largest root \(Z\). In particular width at most \(B\) and scale at most \(S\) give \(Z^2<4(5SB^2)^3\). Each of the four physical exterior side roots has square less than the corresponding physical axial gap, and both gaps are below \((sd_0)^3\). Put \(M\) equal to the largest of the eight non-ninth roots. The ninth cube is less than \(2M^3\). These inequalities give \(Z<2M\) and \(M^2<(sd_0)^3\). [Effective bounds in Lean](../lean/WholeSquareRectangleWidth.lean)

- A different effective supplement is one bounded side denominator and a bound on the **physical** ninth root \(e=sw\). Fix the finite menu of \(x\) above and put \(X=Px\in\mathbb Z\), \(L=s/P\). Then \(e^3=(su)^3+(X^3-(Pa_0)^3)L^3\). Distinct positive nonzero \(x,a_0\) and FLT3 make the coefficient a noncube, so for each positive bounded integer \(e\) an effective binary Thue bound controls \(L\) and \(s\). The argument with \(u\) transposes the roles. This uses the genuine ninth root as the integral right-hand side. [Thue bounds and their hypotheses](WholeSquareFixedSectionEffective.md)

For a fixed width cap \(B\), finiteness is equivalent, under the smooth-sextic input, to a uniform bound on one intrinsic side denominator at some qualifying rectangle on each grid. The reverse implication follows by taking the largest of the finitely many chosen denominators. Thus an infinite family with bounded minimum width must have both intrinsic side denominators escape every fixed bound on all qualifying rectangles, apart from finitely many grids for each bound.

The explicit shape menu, exact full-grid lift, genus-two projection, and bounded-denominator transfer are checked in Lean. Faltings, the compact-surface geometry, and the effective Thue or \(S\)-integral algorithms enter as external results in the scope stated above. [Kernel record](../evidence/WholeSquareRectangleWidth.kernel.log)
