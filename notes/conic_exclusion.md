# No conic through a distinct positive semi-magic cube grid

Let \(X\subset\mathbb P^8\) be the common zero locus of the differences of the three row sums and three column sums of the coordinate cubes. No real projective conic contained in \(X\) passes through a point with a positive representative and nine distinct coordinates. In particular, no rational conic of solutions contains a positive distinct rational grid.

## The four forms at an intersection

Write \(a,b\) for the two remaining row forms and \(c,d\) for the two remaining column forms after canceling their common cell. They satisfy \(a^3+b^3=c^3+d^3\) on the curve. Fix a point \(P\) with positive distinct root coordinates and a positive representative for its evaluation.

On a projective line, the cubes of at most four pairwise nonproportional nonzero linear forms are linearly independent. Choose an affine coordinate in which their constant terms are nonzero, divide by the cubed constant terms and use the Vandermonde matrix in their slopes. Consequently, a rank-two quadruple on a line in the cubic surface \(a^3+b^3=c^3+d^3\) must split into two proportional pairs. Indeed, group nonzero forms by proportionality and apply independence. No class can be a singleton and rank two requires at least two classes. Over the reals, unique real cube roots give exactly these three lines:

\[
(a=c,\ b=d),\qquad (a=d,\ b=c),\qquad (a=-b,\ c=-d).
\]

The same independence argument on a complex line through \(P\) rules out rank two at each intersection. In a proportional pair the ratio is positive at \(P\), so identity of the cubed terms with opposite signs forces equal coordinates there. A pair with the same sign cannot cancel. Thus all intersection quadruples along such a line have rank one. Two intersections with different row and column indices share two cells, and this adjacency relation on the nine intersections is connected. As the cells are nonzero at \(P\), their rank-one spans coincide, forcing the entire line to be a point. A geometrically reducible or double conic through \(P\) would supply a complex line through it.

Now suppose the conic \(C\) is smooth. Let \(V\) be the three-dimensional real vector space whose projective plane spans \(C\), and let \(q\) be a nondegenerate quadratic form defining \(C\). Each root coordinate is a linear form in \(V^*\). A rank-two quadruple projects \(C\) dominantly to a line in the cubic surface. Indeed, the ratio of two independent linear forms is nonconstant on a conic spanning the plane. The classification above and evaluation at \(P\) rule out rank two.

## Constraints from a rank-three quadruple

A rank-three quadruple maps the plane of \(C\) isomorphically onto a plane section of the cubic surface. The section's cubic is nonzero because the surface is smooth and contains no plane. A plane component of a cubic surface would meet the complementary quadric and produce a singularity. The cubic is divisible by the defining quadratic of \(C\), so its remaining factor defines one of the three real lines listed above.

For either pairing across row and column, interchange \(c,d\) if necessary. A plane through \(a=c,\ b=d\) imposes \(a-c=\lambda(d-b)\) for a nonzero finite \(\lambda\). Both differences are nonzero at \(P\), where the cube identity shows they have the same sign. Thus \(\lambda>0\). Set \(u=a+c,\ v=b+d,\ s=d-b\). For the pairing within row and column, the plane instead imposes \(a+b=\lambda(c+d)\), again with \(\lambda>0\) at \(P\). Set \(u=a-b,\ v=c-d,\ s=c+d\). In both cases \(u,v,s\) are independent and the cubic factors as

\[
4(a^3+b^3-c^3-d^3)
  =s\bigl(3\lambda u^2-3v^2+(\lambda^3-1)s^2\bigr).
\]

The quadratic factor is proportional to \(q\), so \(\lambda\ne1\). For the first pairing the two matched pairs of forms are \((u\pm\lambda s)/2\) and \((v\pm s)/2\). For the second they are \((\lambda s\pm u)/2\) and \((s\pm v)/2\). These expressions show that no two forms in a rank-three quadruple are proportional.

If any intersection has rank one, every adjacent intersection must also have rank one, since it shares two proportional forms and ranks two and three have been ruled out in that circumstance. Connectedness then forces all nine forms to have a common rank-one span. This contradicts the fact that the conic spans its plane. Thus every intersection has rank three.

## The norms form a Latin square

Use the inverse of the matrix of \(q\) as a symmetric bilinear form \(G\) on \(V^*\). The norm here means the quadratic value \(G(f,f)\), which can have either sign. In the basis \(u,v,s\) the form \(G\) is diagonal with entries proportional to \(1/(3\lambda),-1/3,1/(\lambda^3-1)\). Each of the two matched pairs at an intersection therefore has equal norm. The two norms are distinct. In both pairing cases, their equality would give

\[
\frac{1}{3\lambda}+\frac{\lambda^2}{\lambda^3-1}
  =-\frac13+\frac1{\lambda^3-1},
\qquad
(\lambda-1)(\lambda+1)(\lambda^2+4\lambda+1)=0,
\]

which is impossible for \(\lambda>0\) and \(\lambda\ne1\). For an across-row-and-column pairing, the two paired differences are parallel and nonisotropic, since they are nonzero multiples of \(s\) and \(G(s,s)\ne0\).

Label each of the nine cells by its norm. Every intersection, omitting its center, consists of two cells of each of two distinct labels. Fix one label. Its row counts and column counts have the same parity, since the population of that label in each intersection has even cardinality. An odd label occurs at least three times. An even label that occurs has either four or six cells. Its occurrences form a subgraph of the bipartite row-column graph in which every nonisolated vertex has degree two, so they form a cycle of length four or six.

If there is an even label, there must be exactly one odd label and no other even label by cardinality. When the even label fills six cells, the odd label fills a permutation of three cells, and the intersection at one of those three cells has four even cells. When the even label fills a two-by-two rectangle, the intersection at the unused row and unused column has four odd cells. Both contradict the two distinct norms per intersection. Without even labels, one odd label occupying all cells gives the same contradiction. There must be three labels, each occurring once per row and per column.

Relabeling the rows, columns and norm classes gives the Latin square with class \(i+j\) at \((i,j)\), with indices modulo 3. To verify this, normalize the first row and column to \(0,1,2\). The entry at \((1,1)\) must be 2, since 0 there would force a second 2 in column 2. The other entries are then determined. In particular, the matching at every intersection pairs across the row and column, because each row and each column has distinct labels.

## The matching contradicts positivity and distinctness

Let \(p_{k,i}\) be the form of class \(k\) in row \(i\). At the intersection centered at \((i,k-i)\), set \(\alpha=k+1\) and \(\beta=k-1\). The row contains \(p_{\alpha,i},p_{\beta,i}\) and the column contains \(p_{\alpha,i+1},p_{\beta,i-1}\). The matching and cube identity give parallel edges

\[
p_{\alpha,i+1}-p_{\alpha,i}\ \parallel\ p_{\beta,i}-p_{\beta,i-1}
\]

and equality of the corresponding ordered cube differences on \(C\). These edges have positively proportional directions, as their evaluations at \(P\) are nonzero and have the signs of the corresponding cube differences. Relabel the forms of each class by \(P_{k,l}=p_{k,l-k}\). Since \(\beta=\alpha+1\) modulo 3, the matched edges now have the same index \(l\) in both classes, namely \(P_{\alpha,l+1}-P_{\alpha,l}\) and \(P_{\beta,l+1}-P_{\beta,l}\). Every pair of distinct classes is matched for all three edge indices in this way.

The three forms of a single class are noncollinear in \(V^*\). Otherwise the quadratic norm restricted to their affine line would take the same value at three distinct points, making the restriction constant. Its direction would then be isotropic, in conflict with the nonisotropic matched edges. Fix two classes. The three oriented edges of their triangles sum to zero. In each triangle the edges span a plane, so the only relation among the three is a multiple of their sum. Their positively proportional corresponding edges must therefore all have the same positive proportionality factor \(m\). The triangles are related by \(P_{\beta,l}=mP_{\alpha,l}+A\) for a single linear form \(A\).

Evaluate at \(P\), writing \(u_l=P_{\alpha,l}(P)\) and \(b=A(P)\). The cube differences along aligned edges agree, so the three distinct positive numbers \(u_l\) are roots of \((mu+b)^3-u^3-D\) for one constant \(D\). If \(m=1\), this polynomial has degree at most two, so it is zero and \(b=0\). Then the two classes have equal corresponding coordinates at \(P\), contradicting distinctness.

If \(m\ne1\), exchange the two classes if necessary to obtain \(0<m<1\). Viète's formula for the sum of the pairwise products of the three roots gives

\[
u_0u_1+u_1u_2+u_2u_0=\frac{3mb^2}{m^3-1}\le0,
\]

which contradicts the positivity of the \(u_l\).

The argument uses the degree-two plane section to obtain the residual line. It excludes conics of solutions and makes no claim about isolated solution points or curves in higher-dimensional spans.
