# Multiplicative normalization for the semi-magic cube problem

Every positive rational four-cube rectangle with strict axis gaps has infinitely many positive eight-cube completions. The two new axis parameters can be chosen in prescribed open intervals, with the ninth entry a noncube. For the full problem the missing condition is the existence of a four-cycle in the graph below. Its existence remains open.

## The graph and the exact target

Take the vertex set \(S=\{1-r^3:r\in\mathbb Q,\ 0<r<1\}\), joining \(u,v\) if \(1-uv\) is a rational cube. Normalize the least entry of a positive additive cube grid to 1. If its two larger first-column entries are \(a_i\) and its two larger first-row entries are \(b_j\), put \(u_i=1-1/a_i,\ v_j=1-1/b_j\). These parameters belong to \(S\). With \(u_0=v_0=0\), each entry is
\[
 g_{ij}=a_i+b_j-1=\frac{1-u_i v_j}{(1-u_i)(1-v_j)}.
\]
The denominator is a rational cube. Thus the four interior entries being cubes is equivalent to all four cross edges.

Equality between entries from different rows and columns, since the axes strictly increase, can occur only on an antidiagonal of a rectangle. Its three distinct values would then be positive rational cubes in arithmetic progression, excluded by \(x^3+y^3=2z^3\). The graph also has no loops. If \(u=1-r^3\) and \(1-u^2=s^3\), then \(r^3+(s/r)^3=2\), giving \(r=1\). Hence a \(K_{2,2}\) with two distinct vertices on each side is a genuine four-cycle, and all nine entries are automatically distinct. Clear the cube-root denominators and use the two orthogonal Latin squares as in the [additive-grid equivalence](README.md). For the arithmetic progression theorem see [Darmon–Merel](https://doi.org/10.1515/crll.1997.490.81).

## A global obstruction for every exponent

**No element of \(S\) is a proper power in \(\mathbb Q_{>0}\).** If \(1-r^3=s^2\) with \(0<r,s<1\), the point \((-r,s)\) on \(Y^2=X^3+1\) would have \(-1<X<0\). The rational points of this rank-zero curve are the origin, \((-1,0),(0,\pm1),(2,\pm3)\). This excludes every even exponent. [Batta–Szikszai–Tengely, §4, curve 36a1](https://doi.org/10.1007/s11139-025-01209-0)

For an odd exponent \(n\ge3\), suppose \(1-r^3=(a/b)^n\), with \(0<a<b\) coprime. Then \(r^3=(b^n-a^n)/b^n\) is in lowest terms, so \(b^n-a^n=c^3\) for an integer \(c>0\). This gives the nontrivial primitive solution \((b,-a,c)\) of \(X^n+Y^n=Z^3\). Part 3 of Darmon and Merel's Main Theorem excludes it, using modularity of elliptic curves over \(\mathbb Q\), subsequently proved by Breuil, Conrad, Diamond and Taylor. [Darmon–Merel, Main Theorem](https://www.math.mcgill.ca/darmon/pub/Articles/Research/18.Merel/paper.pdf) · [Breuil–Conrad–Diamond–Taylor](https://doi.org/10.1090/S0894-0347-01-00370-8)

Consequently every distinct pair of elements of \(S\) is multiplicatively independent. A dependence between numbers in \((0,1)\) would give \(u^m=v^n\) with coprime positive \(m,n\). Prime valuations would make \(u\) an \(n\)-th power and \(v\) an \(m\)-th power, forcing \(m=n=1\). In a witness all four axis parameters are therefore pairwise multiplicatively independent. All four \(u_i v_j\) must also be indivisible in the group of positive rationals. For instance \(u=1-(4/7)^3\) and \(v=1-(8/9)^3\) each have infinitely many neighbors, but \(uv=(31/63)^2\) rules out the edge between them.

For every increasing rectangle with roots \(a,b;c,d\), let \(H=b^3-a^3,\ V=c^3-a^3\). The obstruction is that \(HV/(bc)^3=1-(ad/(bc))^3\) is never a proper rational power, for any exponent. In particular it works on the scale-invariant fraction, including exponents other than three.

## One vertex has dense neighbors

Fix \(u=1-r^3\) in \(S\). A neighbor \(v\) corresponds to the positive rational coordinates \(x^3=1-v,\ y^3=1-uv\). Hence \(y^3-u x^3=r^3\). Sending \((x,y)\) to \((p,q)=(y/x,r/x)\) gives \(p^3-q^3=u\), with inverse \(x=r/q,\ y=rp/q\). The interval \(0<v<1\) corresponds to \(q>r\) on the positive real branch, with \(v=1-(r/q)^3\).

The point \((1,r)\) gives a positive rational pair for \(u\). Such a point has infinite order on the usual Mordell model \(Y^2=X^3-432u^2\). This real elliptic curve is connected, so its rational points are dense in its real circle. Every prescribed open subinterval of \(0<v<1\) consequently contains infinitely many neighbors of \(u\). The [positive-pair proof and coordinate changes](single_gap_limits.md) give the torsion argument.

## Two distinct vertices have only finitely many common neighbors

Fix \(u\ne U\) in \(S\). A common neighbor gives a rational point on the smooth completion of
\[
 C_{u,U}\colon x^3=1-v,\quad y^3=1-uv,\quad z^3=1-Uv.
\]
Over \(\overline{\mathbb Q}\) the three cube classes in the function field of the \(v\)-line are independent by their distinct finite simple zeros. The cover has degree 27 and four branch values \(1,1/u,1/U,\infty\), each with inertia order three. Riemann–Hurwitz gives \(2g-2=27(-2+4\cdot2/3)=18\), hence \(g=10\). Faltings' theorem gives a finite intersection \(N(u)\cap N(U)\). The bound supplied by this argument is finiteness for the fixed pair. [Faltings](https://doi.org/10.1007/BF01388432)

These two facts realize every finite tree as an induced subgraph, with each vertex placed in any prescribed open subinterval of \((0,1)\). Start at a vertex in its interval, using density of \(S\). To attach a leaf to \(u\), choose among the infinitely many neighbors of \(u\) in its interval. For each previously chosen \(w\ne u\), the forbidden set \(N(u)\cap N(w)\) is finite. Exclude these sets and the previously used vertices. In particular one can start at any prescribed edge \(u,v\), choose \(U\in N(v)\), and then choose \(V\in N(u)\setminus N(U)\). Placing \(U>u,V>v\) adds a row and column to the prescribed four-cube rectangle. Only its final corner is a noncube. Any accidental equality of two entries can be avoided by choosing smaller open intervals for \(U,V\): the entries are sums of one of three distinct row offsets and one of three distinct column offsets, and a coincidence imposes an equality of a row gap and a column gap. The two fixed original gaps already differ.

One numerical instance starts with \(1^3+12^3=9^3+10^3\). Write \(u_i=1-r_i^3,\ v_j=1-s_j^3\), and take
\[
 (r_1,r_2)=\left(\tfrac19,\tfrac{29970030}{994003001}\right),
 \qquad (s_1,s_2)=\left(\tfrac1{10},\tfrac{14329251}{384234031}\right).
\]
The cube roots of \(1-u_1v_1,\ 1-u_1v_2,\ 1-u_2v_1\) are \(2/15,\ 389010439/3458106279,\ 1002994001/9940030010\), respectively. The last value \(1-u_2v_2\) reduces to 43 modulo 97, with \(43^{32}\equiv35\pmod{97}\), and is a noncube. Yet \(v_5(u_2v_2)=1\), so the missing edge passes the proper-power obstruction for every exponent.

## No rational symmetry can produce another common neighbor

There is a stronger rigidity statement for every such pair. Write the first column as the strictly increasing rational cube triple \(h_i\in\{1,1/(1-u),1/(1-U)\}\), ordered as needed. Set \(t=v/(1-v)\). The common-neighbor curve becomes the simultaneous translation curve
\[
 C_h\colon X_i^3=t+h_i \qquad(0\le i<3).
\]
Indeed multiply the appropriate cube roots on the \(v\)-chart by \(\sqrt[3]{h_i}/\sqrt[3]{1-v}\); for \(h_0=1\) use \(X_0=1/\sqrt[3]{1-v}\). The formulas are birational, and extend to the smooth projective curves.

For two triples \(h,k\) of distinct positive rational cubes, **a nonconstant rational map \(C_h\to C_k\) exists exactly when their unordered triples differ by translation and multiplication by a nonzero rational cube**. If the map exists it is unique. This holds even with maps defined over any totally real number field.

1. Each curve is a generalized Fermat curve of type \((3,3)\), with deck group \((\mathbb Z/3)^3\) over \(\mathbb C\). Both genera are 10, so Riemann–Hurwitz forces any nonconstant map to be an isomorphism. The uniqueness theorem for the generalized Fermat group makes this isomorphism descend to a Möbius transformation between the \(t\)-lines, carrying their branch sets to one another. [Hidalgo–Kontogeorgis–Leyton-Álvarez–Paramantzoglou, Theorem 3](https://arxiv.org/abs/1409.3063)
2. The branch fiber over infinity contains the rational point \([1:1:1:0]\) in the homogeneous coordinates \([X_0:X_1:X_2:W]\). A finite branch \(t=-h_i\) has no point over a totally real number field. Such a point would supply a cube root of \(h_j-h_i\) for \(j\ne i\). This nonzero rational number is a noncube by Fermat's theorem for exponent three. Its real cube root has nonreal conjugates. Thus the descended map fixes infinity and has the form \(t'=a t+b\). Matching two rational finite branch values makes \(a,b\) rational.
3. After permuting indices, \(k_j=a h_i-b\). The ratio of the target root to the corresponding source root has cube \(a\), so it is algebraic over the constant field. A geometrically integral curve has no additional algebraic constants. Over a totally real field such a cube root of \(a\in\mathbb Q^*\) must lie in \(\mathbb Q\). Conversely these equalities give a map by multiplying the corresponding roots by \(\sqrt[3]a\). This lift is unique since a totally real field has no nontrivial cube root of unity.
4. An affine self-map preserving three distinct reals either fixes all three or reverses their order and makes them an arithmetic progression. Three distinct positive rational cubes cannot form such a progression. Thus the possible affine matching between two triples is itself unique.

In particular \(\operatorname{Aut}_{\mathbb Q}(C_h)=1\). Every rational self-map is constant or the identity. Even with several independent points, every rational map \(C_h^m\dashrightarrow C_h\) over \(\mathbb Q\) is a constant or a projection. Over the algebraic closure, restrict to one factor over the generic point of the other factors. A nonconstant restriction is an automorphism by Riemann–Hurwitz. The geometric automorphism group is finite and stays the same after any algebraically closed extension of constants, so this automorphism is independent of the other factors. Descent to \(\mathbb Q\) makes it the identity. A constant restriction factors through the other factors, giving the claim by induction. This rules out a rational secant-style rule that universally generates an additional point on a fixed pair's common-neighbor curve. It leaves individual extra points possible.

## Relation to published tuple results

- Batta, Szikszai and Tengely prove infinitely many extensions for cubic rational Diophantine pairs apart from two exceptions (Theorem 4.9), and construct rational quadruples (Theorem 4.11). Their condition is \(1+ab\in\mathbb Q^3\) on each pair of a clique. In the present setting the two signed shores are \(\{1,u_1,u_2\}\) and \(\{-1,-v_1,-v_2\}\). The special pair \(1,-1\) gives zero at their intersection. An extension of that pair would have to satisfy both \(1+w\) and \(1-w\) cubic; the grid imposes only the edge to the opposite shore. The nonextension result for \(\{-1,1\}\) therefore does not apply. [Higher power rational Diophantine tuples](https://doi.org/10.1007/s11139-025-01209-0)
- Yip's \(BD_k(n)\) concerns positive integer sets with \(ab+n\) a positive integral \(k\)-th power. In the rational normalization the two signed shores and their zero-product-shift edge violate these hypotheses. Clearing denominators generally changes the shift. Tsang and Yip also give an integral ordered bound for three factors on one side in the cubic case. The earlier bound at \(n=1\) permits up to six on the other side. None of these bounds excludes the four-cycle here. [Yip](https://arxiv.org/abs/2312.14450) · [Tsang and Yip, §1](https://doi.org/10.1007/s40993-026-00709-2)

