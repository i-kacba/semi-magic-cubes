# Quartet phases and split-prime lifts of a semi-magic square of cubes

**PROVEN.** A positive rational nine-cube square with \(D<0\) has **no unitarity-triangle angle that is a rational multiple of \(\pi\)**. In particular, the discriminant sextic classes \(-3,-16,-27\) are excluded. More generally, if \(F=\mathbb Q(\sqrt D)\) is imaginary quadratic and \(3\nmid h_F\), the sorted transversal must have a split prime \(p\) and a quartet with norm \(u^3\) such that
\[
 3\nmid v_p(D),\qquad 3v_p(u)>v_p(D).
\]
This includes the Eisenstein field. Squarefree negative \(D\) therefore forces \(3\mid h_F\). The angle conclusion also implies by Gelfond–Schneider that every angle divided by \(\pi\) is transcendental.

**PROVEN.** Smith types in explicit diagonal gauges at every split prime are \((0,0,v_p(S))\) for the integral branch and \((0,r,v_p(S))\) for a pole of order \(r\), on a locally primitive square. Outside \(D\), the dephased entry valuations are multiples of three. An exact \(p=13\) example shows that the unit parts can still prevent a diagonal twist to entrywise cubes. An exact \(p=5\) example shows that even the valuation divisibility can fail at split primes of \(D\).

**OPEN.** These conditions leave general negative and positive \(D\) possible. The split-prime defect depends on the square part of \(D\) and on the grid.

## 1. The phase obstruction

Use \(M_{ij}=P_i-Q_j=c_{ij}^3\) for the additive grid, \(A\) for the semi-magic rearrangement, \(S=\sum P_i-\sum Q_j\) and \(D=\operatorname{disc}(g-f)\). Take integer roots after clearing rational denominators. For a transversal, relabel its three cells to the diagonal and put
\[
 a=c_{12}c_{21},\qquad b=c_{02}c_{20},\qquad c=c_{01}c_{10}.
\]
The three squared side lengths, before division by \(S^2\), are \(a^3,b^3,c^3\). Write \(L_a=a^3-b^3-c^3\) and its cyclic variants. In the quadratic algebra with \(s^2=D\), put \(z_a=(L_a+s)/2\) and likewise \(z_b,z_c\). Then
\[
 z_a\bar z_a=(bc)^3,\qquad z_a z_b z_c=(abc)^3,\qquad
 z_b+\bar z_c=-a^3.
\]
If \(D<0\) and \(s=i\sqrt{-D}\), \(z_a/\bar z_a=e^{-2i\theta_a}\) for the angle opposite \(a^{3/2}\). In the cube-class group \([z_a/\bar z_a]=2[z_a]\). Cubeness of the quartet and cubeness of its phase are equivalent. The algebraic identities also hold in the split algebra for positive square \(D\). [Companion points and transversal identities, §§1–3](../kill/REPORT.md) · [Dunkl–Życzkowski, §3 and Eqs. (10)–(16)](https://arxiv.org/abs/0909.0116) · [Harrison–Dallison–Scott, Eqs. (2)–(3)](https://arxiv.org/abs/0904.3077).

### Two cubes force a quadratic point on the Fermat cubic

**PROVEN.** In any transversal with three different positive pair products, at most one \(z\) can be a cube in a quadratic field \(F\) over \(\mathbb Q\). If two are cubes, the product identity makes the third a cube. The three oriented side vectors \(1,\bar z_c/a^3,z_b/a^3\) sum to zero. Their cube roots give a point on \(X^3+Y^3+Z^3=0\) over \(F\) with all coordinates nonzero. Its three coordinate norms are \(1,b/a,c/a\). It cannot be rational, by Fermat's theorem at exponent three. The line through the point and its conjugate is rational, so its third intersection is rational and has a zero coordinate. Permute coordinates so this intersection is \((1:-1:0)\). Normalize the third coordinate of the original point to 1. The rational line has equation \(X+Y=t\), where \(t\ne0\) since \(X^3+Y^3=-1\). Then \(XY=(t^3+1)/(3t)\). The coordinates \(X,Y\) are conjugate, so their norms are equal. Equality of two coordinate norms persists under projective normalization, contradicting three different pair products. In the split algebra all three cube classes trivial would directly give a rational Fermat point in either component.

The sorted diagonal is always scalene. Sort the \(P_i\) increasingly and the \(Q_j\) decreasingly. The roots increase in both indices, and coordinatewise comparison gives \(c_{01}c_{10}<c_{02}c_{20}<c_{12}c_{21}\).

### The exact valuation defect

**PROVEN.** Each \(z\) is an algebraic integer with a rational integral cube norm. At a nonsplit rational prime, the residue degree is 1 or 2, so the sole valuation over that prime is divisible by three. At a split prime write \(d=v_p(s)\), \(x=v_p(z)\), \(y=v_p(\bar z)\) in one branch. Then
\[
 x+y=3v_p(u),\qquad x\ne y \ \Longleftrightarrow\ 3v_p(u)>2d,\qquad
 x\not\equiv0\bmod3 \ \Longleftrightarrow\
 \bigl(3\nmid 2d\ \text{and}\ 3v_p(u)>2d\bigr).
\]
Indeed \(z-\bar z=s\), so unequal valuations have minimum \(d\), and equal valuations are both at most \(d\). In the unequal case they are \(d\) and \(3v_p(u)-d\). This gives the entire mod-three valuation map, including the prime 2 when it splits. Conjugation negates that map. In one transversal a split prime with a nonzero row of the map affects at least two of the three quartets since their product is a cube.

With these defects absent, \((z)\) is an ideal cube. Its cube-root ideal class has order dividing three. For \(3\nmid h_F\), each \(z\) is an element cube times a unit. In an imaginary quadratic field other than \(\mathbb Q(\omega)\) all units are cubes, including the units of \(\mathbb Q(i)\). The sorted transversal contradicts the preceding lemma. A split prime has even \(v_p(D)\), so squarefree \(D\) has no defect there. More generally the obstruction holds when all split primes dividing \(D\) have valuation divisible by three. This excludes the sextic class of the fundamental discriminant of every imaginary quadratic field with \(3\nmid h_F\). For a positive square \(D\), the same no-defect condition gives element cubes in \(\mathbb Q\times\mathbb Q\) by rational unique factorization. For a real nonsplit \(F\), the infinite unit remains an extra cube class. [Ideal-class exact sequence and related prior work, §§3.4 and 6](../foundations/REPORT.md).

### The Eisenstein unit case

**PROVEN.** Let \(K=\mathbb Q(\omega)\), with \(\omega^2+\omega+1=0\). Suppose the three quartets have no valuation defects. The Eisenstein integers are a principal ideal domain, and their units modulo cubes are generated by \(\omega\). The side-vector construction gives a point with three nonzero coordinates on
\[
 \omega^i X^3+\omega^j Y^3+Z^3=0
\]
over \(K\). Up to scaling, permutation and conjugation, the coefficients are all the same, two the same, or all different. The first two admit only points with a zero coordinate. For all different coefficients, all coordinate norm ratios of \(K\)-points are 1. A scalene transversal again requires a defect.

For the rank calculation, set \(E_\delta:Y^2=X^3+16\delta^2\) for \(\delta=1,\omega\). This is \(y(y+\delta)=x^3\) under \(X=4x,\ Y=8y+4\delta\). The 3-isogenous short model has coefficient \(-27\cdot16\delta^2\) and is \(K\)-isomorphic to \(E_\delta\) since \((1-\omega)^6=-27\). Both isogenies identify, up to an automorphism, with the complex multiplication endomorphism \([1-\omega]\). Its kernel consists of infinity and the two points with \(X=0\). The standard 3-isogeny Kummer map on \(E_\delta(K)\) is \(Y-4\delta=8y\) modulo cubes. For \(y\neq0,-\delta\), a negative valuation of \(y\) also equals the valuation of \(y+\delta\). A positive valuation of \(y\) makes \(y+\delta\) a unit. In either case \(v(y(y+\delta))=3v(x)\) implies \(3\mid v(y)\). The point at \(y=-\delta\) maps to a unit class and the \(y=0\) point is its inverse. Principality bounds the image by the three unit classes. Since \([1-\omega]^2=[-3\omega]\), the index of the image of \([1-\omega]\) on \(E_\delta(K)\) is \(3^{1+\operatorname{rank}(E_\delta(K))/2}\), including the three kernel points in torsion. Both ranks are zero. [Bhargava–Elkies–Shnidman, Proposition 18 and Remark 19](https://arxiv.org/abs/1610.05759).

For coefficients \((1,1,\delta)\), the Fermat change of variables gives \(Y^2=X^3-432\delta^2\), isomorphic over \(K\) to \(E_\delta\). On \(Z=1\) set \(k=-\delta\), \(X_E=12k/(X+Y)\) and \(Y_E=36k(X-Y)/(X+Y)\). For \(\delta=1\), reductions at split primes over \(7,13\) both give 9 points, so \(E_1(K)\) has at most 9 points. The Fermat cubic has 9 coordinate-zero points over \(K\). For \(\delta=\omega\), reductions \(\omega\mapsto4\bmod7\) and \(\omega\mapsto3\bmod13\) give 3 and 12 points. Prime-to-residue-characteristic injection bounds torsion by 3, since 7 is prime to 12 and 13 is prime to 3. The displayed cubic has exactly the three points with \(Z=0\), already all defined over \(K\).

For coefficients \((1,\omega,\omega^2)\), adjoin \(\zeta_9\) with \(\zeta_9^3=\omega\) and scale the second and third coordinates by \(\zeta_9,\zeta_9^2\). On the ordinary Fermat cubic, the twisting automorphism is diagonal with entries \(1,\omega,\omega^2\). Its only possible projective fixed points are coordinate axes, which miss the cubic. A fixed-point-free automorphism of an elliptic curve over an algebraic closure is a translation, so the twist acts trivially on the Jacobian. The Jacobian over \(K\) is consequently \(E_1\). The nine points \((\omega^i:\omega^j:1)\) exhaust this rank-zero torsor since it has a \(K\)-point. Their coordinate norms are all 1.

### Application to CKM angles

**PROVEN.** If \(\theta/\pi\) is rational, \(2\cos(2\theta)\) is a rational algebraic integer because \(e^{2i\theta}\) is a root of unity and \(\cos^2\theta=L^2/(4u^3)\) is rational. The interior possibilities for \(\cos^2\theta\) are \(0,1/4,1/2,3/4\). A right angle gives a relation \(a^3+b^3=c^3\) in positive rational pair products. The other three possibilities give respectively
\[
 (u,D)=(t^2,-3t^6),\qquad (2t^2,-16t^6),\qquad (3t^2,-27t^6)
\]
by taking rational valuations in \(L^2=u^3,2u^3,3u^3\). The fields are \(K,\mathbb Q(i),K\). In all three cases the only prime outside the sixth power in \(D\) is ramified in its field and there are no split valuation defects. The class numbers are one. Thus none occurs in the full square. The exclusion of \(-27t^6\) also follows from the earlier Mordell rank argument. For \(D>0\), \(z/\bar z\) is real and cannot be a root of unity either, since equality to \(1\) would give \(D=0\) and equality to \(-1\) would give \(L=0\) and \(D<0\). [Earlier sextic exclusions, §4](../kill/REPORT.md) · [Angle-height identity, up to a uniform bounded error, §5](../wildcard/REPORT.md).

The proof uses Fermat over \(\mathbb Q\), rational cube and square classes, and the units and class group of an absolute quadratic field. For the cubic completion the norm \(u^3\) is in general only a cube norm in the enlarged base. For the Eisenstein control the lift is over a relative quadratic extension of \(\mathbb Q(\omega)\). The CKM row and column angle sums hold throughout the unistochastic chamber and impose no comparable rational restriction.

## 2. Split-prime geometry and exact synthesis

**PROVEN.** Use the dictionary's dephased lift \(V\), with row and column 0 consisting of ones, and let \(Y=\operatorname{diag}(t,1,1)V\) be the affine lift with
\[
 \det Y=S,\qquad Y_{ij}\operatorname{Cof}_{ij}(Y)=A_{ij}.
\]
Its six signed permutation monomials are the three offsets \(P_i-\rho\) and the three offsets \(\rho-Q_j\). As Gale duality exchanges the two lifts, normalization gives \(\bar V_{ij}=B_{00}(V^{-T})_{ij}/(B_{i0}B_{0j})\). In particular
\[
 W_{ij}=\frac{c^A_{i0}(c^A_{0j})^2}{c^A_{00}}\,V_{ij},\qquad
 W^*\operatorname{diag}(c^A_{i0})W
   = S c^A_{00}\operatorname{diag}(c^A_{0j}),
\]
where \(c^A\) is the root matrix in the layout of \(A\). The isometry weights vary with the square. [Explicit inverse and Gale transform, §2](../coble/dictionary/REPORT.md).

At a split prime use one branch in \(\mathbb Q_p\), write \(s_p=v_p(S)\), and let \(w_{ij}=v_p(Y_{ij})\). The Smith exponents before any further diagonal change are given by
\[
 e_1=\min w_{ij},\qquad e_1+e_2=\min\bigl(v_p(A_{ij})-w_{ij}\bigr),
 \qquad e_1+e_2+e_3=s_p .
\]
This uses the valuations of the 1-, 2- and 3-minors. The same calculation for \(W\) uses \(\operatorname{Cof}_{ij}(W)=B_{ij}\det(W)/W_{ij}\).

**Integral branch.** Assume at least one cell is a \(p\)-unit. If \(\rho\) is integral, all signed permutation monomials are integral. The minimum of their valuations is zero since otherwise every cell, being the sum of two of them, vanishes modulo \(p\). There is a diagonal gauge with integral entries and the same determinant valuation. Permute columns to put a minimizing permutation on the diagonal. Set \(d_i=w_{ii}\) and choose integers \(b_j\) with \(b_j-b_i\ge d_i-w_{ij}\). Such \(b_j\) exist because a positive-weight directed cycle would lower the minimum permutation weight. Longest paths from a common source give a solution. Row shifts \(-d_i-b_i\) and column shifts \(b_j\) make all entries integral and preserve the determinant valuation since \(\sum d_i=0\). At least one cofactor remains a unit by the unit cell. Hence the Smith type is \((0,0,s_p)\). For \(p\nmid S\), this fixes the standard lattice vertex in that gauge.

**Pole branch.** If \(v_p(\rho)=-r<0\), every offset has valuation \(-r\), as does \(t\). The dephased \(V\) has unit entries, determinant valuation \(s_p+r\), and cofactor valuations \(r+v_p(A_{ij})\). A primitive grid gives \((0,r,s_p)\). When \(p\nmid D\) and \(p\mid S\), \(E_2\) is a unit. There is one integral simple root and the other root has pole order \(s_p\). Thus the types in the two gauges are \((0,0,s_p)\) and \((0,s_p,s_p)\). These are relative positions after the indicated diagonal changes. The ungauged position depends on the original two diagonal lattices. [Werner, §2, lattice and apartment model](https://doi.org/10.4171/dm/105).

**Divisible valuations and counterexamples.** At \(p\nmid D\), an integral branch with \(p\nmid S\) has roots in distinct residue classes. In \(h(T)=S(T-\rho)(T-\bar\rho)\), at most one offset vanishes modulo \(p\) for an integral endpoint \(T\). The nonzero valuation is the sum of the three incident cell valuations, hence a multiple of three on a local cube grid. For the integral branch when \(p\mid S\), \(S(T-\bar\rho)\) is a unit, so the same conclusion holds. The pole branch has unit entries in \(V\). This proves divisibility of the entry valuations of \(V\).

- At \(p=13\) the first eight-cube seed is a **full** \(\mathbb Q_{13}\) cube grid since its missing cell is a unit cube in that completion. The lift with \(\sqrt D\equiv7\bmod13\) has dephased reduction with rows \((1,1,1),(1,3,8),(1,2,7)\). The residue 3 is a noncube. A row and column twist to cubes would make every dephased entry a cube because those entries are the cross ratios of the twisted entries with its first row and column.
- At \(p=5\) take \(P=(0,1,2)\), \(Q=(-125,-1,-7)\). The nine distinct positive rational cells are all cubes in \(\mathbb Q_5\), since 125 is the only nonunit and the unit cube map is bijective. Here \(S=136\), \(D=534025\), \(v_5(D)=2\), and \(D/25\equiv1\bmod5\) so the prime splits. In the branch with \(\sqrt D/5\equiv-1\bmod5\), the entry \((1,2)\) in zero-based indexing has valuation 1 and every other dephased entry has valuation 0. No diagonal twist makes all entry valuations multiples of three. The integral building gauge still has Smith type \((0,0,0)\).

The smallest denominator exponent in Clifford+T synthesis measures denominators in a fixed localized cyclotomic ring. Its reduction step uses a fixed gate set preserving that ring and the unitary equation. The dephased square has variable number field and weights, and the two examples show there is no corresponding cube-preserving reduction from the Smith type alone. For fixed imaginary \(F\), two fixed positive diagonal forms and a fixed multiplier, integral isometries form a finite representation set: the norm of each entry is bounded by the associated column target divided by its source weight, and the integers of \(F\) form a plane lattice. Golden-gate building orbits count points for particular fixed arithmetic groups. Applying such a count to one definite pair of forms gives a finite enumeration. [Giles–Selinger, Remark 4, Definition 4, Lemmas 3–7 and Theorem 1](https://arxiv.org/abs/1212.0506) · [Evra–Parzanchevski, §2.2 and Theorems 1.1–1.5](https://arxiv.org/abs/1810.04710).

**OPEN.** No descent by integral gate moves or uniform bound as the forms and \(F\) vary. The Q-specific leverage is the passage from a rational cube norm to ordinary rational prime exponents and the quadratic class group, as used in §1. The Smith formula and its diagonal gauge themselves work over an arbitrary split discrete valuation field.

## 3. Root-matrix signs, permanent and entropy

**PROVEN.** For the sorted additive matrix \(M_{ij}=x_i+y_j\), every \(2\times2\) minor of \(M^{\circ\alpha}\) is strictly negative for \(\alpha>0\), with the exponent entrywise. For \(0<\alpha<1\), its \(3\times3\) determinant is strictly positive, so this applies to both the sorted root matrix \(C\) and \(C^{\circ2}\). For \(1<\alpha<2\) the determinant is strictly negative, and at \(\alpha=1\) it vanishes. For the determinant, form the initial Wronskians for the functions \(f_j(x)=(x+y_j)^\alpha\). Factor out \(f_j(x)>0\) in each column and the falling factorial in derivative row \(k\). The remaining Wronskian is a Vandermonde in the decreasing numbers \((x+y_j)^{-1}\). Nonvanishing of the initial Wronskians implies nonvanishing of the evaluation determinant on increasing \(x\)'s. Its sign is obtained by making the \(x\)'s coalesce. At \(\alpha=1\), \(M\) has rank two by additivity. The signs concern the additive arrangement. [Gasull–Geyer–Mañosas, §2, Wronskian criterion](https://doi.org/10.1016/j.jde.2020.05.015).

For integer roots the two positive determinants are integers at least 1. Common scaling preserves the sign inequalities and enlarges both integer determinants. In the semi-magic arrangement the van der Waerden bound gives \(\operatorname{per}(A)>(2/9)S^3\) for nine distinct cells, with equality only at the flat doubly stochastic matrix. The row \(l^1\) bounds for \(A^{\circ(1/3)}\) are \(S^{1/3}<\sum_j A_{ij}^{1/3}<3^{2/3}S^{1/3}\), by the norm and strict Jensen inequalities. The positive cubic completion satisfies all these equations and inequalities with rational **cells**. An arithmetic bound on the positive integer determinants, or a classification of their divisibility, would use rationality of the **roots**. That step is open. [Egorychev, van der Waerden theorem](https://doi.org/10.1007/BF00968054) · [Falikman, proof of the van der Waerden conjecture](https://doi.org/10.1007/BF01163285).

## 4. Topology and index attempts

**PROVEN.** The componentwise real cube-root map gives a real analytic diffeomorphism from positive additive grids to positive real solutions of the root equations. In the open set \(D<0\), choose the sign \(s=i\sqrt{-D}\) globally and use the explicit lift. Multiplying \(V\) on the left by \(\operatorname{diag}(\sqrt{B_{i0}})\) and on the right by \(\operatorname{diag}(\sqrt{B_{0j}/B_{00}})\) gives a globally analytic unitary representative. Its three columns are global nonzero sections of their ordered column line bundles. Their first Chern classes vanish. On either real sign chamber away from the discriminant the marking cover of the 27 lines, with the remaining ambiguity a double-six swap, also has trivial permutation monodromy after the global choice of \(\sqrt D\). This concerns the line-marking local system. The complex ball-quotient monodromy of the cyclic cubic threefold has a larger action. [Cubic discriminant and exact line splitting, §1](../coble/dictionary/REPORT.md) · [Allcock–Carlson–Toledo, §§2 and 5, monodromy and local reflections](https://arxiv.org/abs/math/0007048).

**OPEN.** A topological invariant of the real lift is insensitive to the difference between rational roots and their real cubic completion. An arithmetic invariant using all embeddings or a Galois action may distinguish them. The real cubic control has a complex pair of embeddings in addition to the chosen real one.

## 5. Exact controls and literature scope

**CHECKED.** The script uses the first 400 distinct positive eight-cube multisets in the foundations enumeration, including 125 with \(D<0\). It checked 2,400 transversal phase identities, 800 triangles with all six off-transversal roots rational, and 400 root determinant signs by integer interval bounds. The exact cube-trace test found zero cubes among the 2,400 quartets on the complete triangles. None of the 2,250 exact angle tests for \(D<0\) gave one of the four rational-angle values. For odd primes through 97 the script checked 28,805 split quartet valuation formulas and 11,522 split-branch Smith types. There were 8,256 branches with \(p\nmid D\) and all nine cells cubes in \(\mathbb Q_p\). In 2,690 of those, at least one unit part prevented a diagonal twist to cubes. At primes dividing \(D\), 304 branches of locally complete grids had a dephased entry valuation indivisible by three.

**CHECKED.** The positive full cubic control has all 18 pair-product roots verified as monomials in the generator of \(\mathbb Q[T]/(T^3-543202659)\), all six phase identities, and both determinant signs. The \(p=13\) witness uses that same control with one missing cube completed in \(\mathbb Q_{13}\). The signed full control over \(\mathbb Q(\omega)\) has six phase-product and 18 root-monomial identities checked in the actual relative quadratic algebra, and split-branch Smith tests in eight embeddings into \(\mathbb Q_p\). Its signs and CKM angles lack the real positive interpretation. The small finite-field point counts in the Eisenstein rank argument were checked exactly. [Reproduction script](verify.py).

~~~sh
nice -n 19 python3 -B verify.py
~~~

**LITERATURE.** The sources cited above supply the unitarity triangles, angle array, 3-isogeny map, split lattice description, fixed-level synthesis and counting, determinant sign criterion, permanent inequality and cubic-surface monodromy. Focused searches covered quadratic points on Fermat curves, homogeneous cyclotomic perfect powers, CKM angle arithmetic, and these exact-synthesis and building comparisons. They surfaced adjacent results on Nagell–Ljunggren equations and on unramified classes from cube norms. I did not locate the square-specific angle exclusion or split-gauge calculation in those sources. Priority is open. [Bugeaud–Mihăilescu, introduction and hypotheses](https://doi.org/10.7146/math.scand.a-15038) · [Yamamoto, Part I, unramified classes in quadratic fields](https://doi.org/10.18910/10165) · [Earlier radical descent and its field changes](../descent/REPORT.md) · [Earlier star–triangle scalar and cube-class test](../potts/REPORT.md).

## 6. Next attempts, ranked

1. **Use the split-defect rows in the existing rank sieve.** Compute the rank of the explicit valuation rows on all nine marked classes, keeping the columns from unramified quartets, and compare it with the phase-class rank. A universal improvement needs a bound on the valuation rank or a forced kernel class with a nonzero Fermat obstruction. The \(p=5\) example shows that a split prime of \(D\) can carry a defect even on a full local grid.
2. **Test diagonal Fermat torsors with one surviving class.** For 3-class rank one, the side-vector argument produces a short list of diagonal coefficient patterns in one generator. The distinct pattern has product a cube and gives an untwisted Fermat Jacobian after the Kummer calculation. Compute its torsion and check whether any admissible norms can be scalene. The Eisenstein case gives a complete model for this test.
3. **Enumerate a fixed definite slice.** Choose a surviving field and multiplier, enumerate the bounded representation set with the actual weighted forms, and apply the entrywise rational cube filter. This tests the efficiency of the building description on one slice. Global enumeration needs a bound on fields and multipliers.
