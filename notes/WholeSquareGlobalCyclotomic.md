# The relative axial norm and private cyclotomic divisors

Let \(R=V_o/V_e=A/B\) be the signed ratio of the Vandermondes of the two cyclically ordered triples of cubed transversal products. Take \(A,B\) coprime. On \(AB(A^2-B^2)\ne0\) put
\[
  N(R)=6AB(A-B)(A+B),\qquad C=D_V/D_H,\qquad M_{ij}=V_iH_j .
\]
Here \(V_i,H_j\) are the vertical and horizontal differences of cubed entries omitting row \(i\) and column \(j\). The products of the three differences are \(D_V,D_H\). Signs do not affect a cubic class. A two-rectangle level is \(q=(1-a^3)(1-b^3)\) with \(a,b\) the directed ratios of opposite root products in two different rectangles.

The relative class is a norm from the pure cubic algebra defined by \(R\). It is also the quotient of two genuine two-rectangle levels modulo cubes. Four rectangle complements are necessary for the latter presentation. Each of the 135 distinct cyclotomic readings has its own simple horizontal divisor on the **full nine-root variety**. This gives 135 independent cubic classes in every layer, even modulo arbitrary rational functions of \(R\) and all nine physical marks. Thus transferring the known support of \(C\) to one cyclotomic reading would require an arithmetic restriction on rational grids. Below, that restriction is isolated as one equality of cubic classes in a four-point coordinate. [Relative support theorem](WholeSquareScalarMixedTower.md) · [Finite primitive fibers for each two-rectangle level](WholeSquareAnyRectangleProduct.md) · [Finite cyclotomic class menus](WholeSquareCyclotomicRectangleProduct.md)

## A norm over the scalar field and the minimum of four flags

Let \(K\) be the function field of the projective nine-root variety over \(\mathbb Q\). The joint marked norm identities give \(R=N_{K(\sqrt[3]{C})/K}(\alpha)\) when \(C\) is a noncube. Indeed both \(h_e=8D_HD_VV_e\) and \(h_o=-8D_HD_VV_o\) are explicit norms from the same pure cubic field, and \(-1\) is a norm. The earlier formula uses \(C^{-1}\), which gives the same extension. Its proof consists of identities of rational functions in the physical roots and applies over \(K\). The same proof applies to a rational specialization whenever the norms are nontrivial. [Explicit marked norm quotient](WholeSquareParityTwistGlobal.md#both-coefficients-are-norms-over-one-cubic-field)

The reverse norm has an explicit formula **over the original constant field**. Write \(d=C\), \(\alpha=a+b\sqrt[3]d+c(\sqrt[3]d)^2\). Put \(r=R=a^3+db^3+d^2c^3-3dabc,\ j=a^2-dbc,\ h=b^2-ac,\ \gamma=\sqrt[3]r\). Then
\[
  \beta=\frac{j^2-ar+(r-aj)\gamma+dbc\,\gamma^2}
               {d(h^2-ch\gamma+c^2\gamma^2)},\qquad
  N_{K(\gamma)/K}(\beta)=d.
\]
Indeed expansion gives the norm of the numerator equal to \(d\) times the norm of the denominator as a polynomial identity in \(d,a,b,c\). If \(r\) is a noncube, \(1,\gamma,\gamma^2\) are independent. Vanishing of the denominator would force \(c=0,\ h=0,\ b=0\) and \(r=a^3\). If \(R\) is a cube the field norm is the identity. If \(C\) is a cube its cube root has the required scalar norm in the nontrivial cubic extension. The quotients \(q_V/q_H\) below have the same norm property. At a valuation with residue characteristic different from 2 and 3 and \(R,R-1,R+1\) all units, the earlier common-margin proof gives \(3\mid v(C)\). Its scaling and four leading-slope arguments use only a discrete valuation and these unit hypotheses, so cover horizontal divisors and divisors over good scalar levels. On rational grids the cubefree representative is at most \(\operatorname{rad}(|N(R)|)^2\). The size of an element realizing the norm is uncontrolled. [Valuation proof and height of the class](WholeSquareScalarMixedTower.md) · [Reciprocal norm identity and denominator](../lean/WholeSquareGlobalCyclotomic.lean)

Write \(f_{ij}=1-a_{ij}^3\) for the complement of an oriented rectangle omitting \((i,j)\). Expanding its opposite cell products gives \([f_{ij}]=[V_iH_j]\) because its denominator is a product of two actual cubed entries. Reversing the orientation multiplies \(f_{ij}\) by \(-a_{ij}^{-3}\). Consequently, for either orientation on each rectangle,
\[
 q_V=f_{10}f_{20},\quad q_H=f_{01}f_{02},\qquad
 [q_V/q_H]=[C],\qquad
 \frac{M_{10}M_{20}}{M_{01}M_{02}}=C(H_0/V_0)^3 .
\]
In particular at every prime outside \(N(R)\) the two finite-fiber parameters have **equal valuation digits**. To see minimality, use the generic points of the six like-color collision hyperplanes in the cubed-value space. The raw radical cover is étale there because the nine values are generically nonzero. These valuations read the six separate gap exponents. A product representing \(C\) needs all row margins equal to one and all column margins equal to two modulo three. With at most three physical complements, each row and each column must contain exactly one nonzero digit. That digit cannot satisfy both margins. This minimum allows arbitrary integer exponents and concerns presentations solely by physical complements modulo cubes. [Physical transfer, support statement and exhaustive margin check](../lean/WholeSquareGlobalCyclotomic.lean)

There is no analogous norm representative of a single \(M_{ij}\) with all valuations divisible by three off the four scalar values. On the earlier exact-level nine-root arc the short horizontal difference has order one and a long vertical difference has order zero. Relabel the two axes to select the desired mark. The construction works with the scalar indeterminate as well as over every nonsplit scalar field. More intrinsically, over generic \(R\) the same chart varies the boundary cube rectangle \(a,b,c,b+c-a\) projectively in dimension two. Its singleton-collapse boundary, with the transverse parameter \(h\) and the simple implicit slope, gives a divisorial valuation of the threefold. All four boundary cells are generically nonzero and the cube roots lift after an unramified constant extension. Thus the mark has a divisor of order one even though \(C\) is unramified. [Exact boundary and nine lifted roots](WholeSquareScalarMixedTower.md#all-nine-roots-at-the-surviving-divisor)

## The cross-ratio of the four marks and the last rational cube

Normalize the six ordered marks to rows \((0,x,w)\) and columns \((\infty,1,z)\). The original affine pole is a further parameter. Write \(u=w/x,\ v=z\). In the four-star quotient choose denominators so the same two interior cells occur in numerator and denominator. For the two vertical flags use opposite pairs \((s_0,t_1),(s_1,t_2)\) and \((s_0,t_2),(s_2,t_1)\). For the horizontal flags use \((s_1,t_2),(s_2,t_0)\) and \((s_2,t_1),(s_1,t_0)\). Their matched quotient is
\[
 L=\frac{xw(z-1)^2}{z(w-x)^2}
   =\frac{u(v-1)^2}{v(u-1)^2}
   =\operatorname{cr}(1,v,1/u,v/u)
\]
where the cross-ratio convention is \((a-b)(c-d)/((a-c)(b-d))\). Thus \([L]=[C]\). The two score triples in this chart, up to common scale, are
\[
 E=((x-1)(w-z),\,z-x,\,-z(w-1)),\quad
 O=((x-z)(w-1),\,z-w,\,-z(x-1)).
\]
In particular \(z(w-x)^2(L-1)=(zx-w)(zw-x)=(O_1-O_2)(E_1-E_2)\). The value \(L=1\) forces a tied triple. On the nonsplit open both triples have distinct entries. This factorization also explains a further obstruction to using \(1-L\) as a second supported class. On a fixed good level the nine generic tie lines each identify one within-parity gap on both sides. A chosen pair of gaps has digit two on their common tie, digit one on the four other ties with exactly one chosen gap, and zero on the four with neither. At these generic ties the score and raw covers are unramified, the triple of row marks and the triple of column marks are each distinct and the pole is generic. The only possible mixed or mark collisions would force a mixed score-plane equality, absent there. Thus the five nonzero digits are genuine. [Chart identities](../lean/WholeSquareGlobalCyclotomic.lean) · [Generic same-parity ties and the raw cover](WholeSquareScalarMixedTower.md#which-further-projective-radicals-are-étale)

The four anchored ratios of cubed products are \(1-x,1-x/v,1-ux,1-ux/v\), in row order. Their zero positions on the \(x\)-line are exactly the four points in the cross-ratio. On the distinct-mark nonsplit chamber put
\[
 t=\frac{v-1}{u-1},\qquad s=\frac{Lx-t^2}{t(x-1)},\qquad
 u=\frac{L(t-1)}{t(L-t)},\quad v=\frac{u t^2}{L},\quad
 x=\frac{t(s-t)}{ts-L}.
\]
The excluded denominators correspond to a collision, zero anchored score, or tied transversal. For example \(t=1\) gives \(u=v\), \(t=L\) then forces \(t=1\), and \(t^2=L\) gives \(v=u\). One has \(s\ne t\) because \(x\ne0\) and \(t^2\ne L\). Define \(J=(t^2-L)/(ts-L)\). In these variables the four anchored ratios are
\[
                   J,\qquad
                   J\frac{1-s}{1-t},\qquad
                   J\frac{L-s}{L-t},\qquad
                   J\frac{s}{t}.                                      \tag{1}
\]
If all cells except the lower-right corner already have rational roots, the first three expressions are rational cubes. The fourth equals \(F_{00}F_{22}/(F_{20}F_{02})\), writing \(F_{ij}\) for the cubed cell values. **The missing root is rational if and only if \([s]=[t]\).** The first eight roots already impose \([1-s]=[1-t]\), \([L-s]=[L-t]\), and \([J]=1\). To see independence of the ninth-root condition, specialize at \(s=0\) and generic \(L,t\). The first three expressions and four pole-axis radicands are units, while \(Js/t\) has order one. [Cleared equations and ninth-root equivalence](../lean/WholeSquareGlobalCyclotomic.lean) · [Four pole-axis radicands](WholeSquareRectangleTorus.md#fibres-and-exceptions)

For fixed \(L\ne0,1\) the full grid thus gives two distinct rational base values on one twist of the degree-27 Kummer cover branched at \(0,1,L,\infty\), defined by adjoining cube roots of the three independent linear functions. Its genus is \(1+27(-1+4/3)=10\). The twist is determined by the three cubic classes of \(t,1-t,L-t\). Fixing \((L,t)\) fixes \(u,v\). Extracting the four anchored cubes from the \(x\)-line gives a connected degree-81 cover with five branch points (the four distinct zeros and infinity), each of index three. Its genus is 55. Each resulting four-ratio shape has the existing genus-82 pole fiber. Faltings and primitive normalization give the assertion. A bound on the joint heights of \(L,t\), or control of the two distinct rational points on the **same moving twist**, would constrain the full grids. Bounding the cubefree representative of \(L\) alone does not bound its rational height. [Complete pole fibers](WholeSquareRectangleTorus.md) · [Faltings](https://doi.org/10.1007/BF01388432)

In particular the new coordinates can be read directly from the physical grid. Write \(A,B,C',D\) for the four cubed anchored ratios in row order. Their determinant identity is \((1-A)(1-D)=(1-B)(1-C')\). Then
\[
 t=(A-B)/(D-B),\qquad s=tD/A,\qquad
 L=(A-B)(D-C')/((D-B)(A-C')),\qquad v=(1-A)/(1-B).
\]
On a sorted grid \(0<D<B,C'<A<1\). These strict inequalities give every denominator needed by the two-point transfer. The resulting Lean theorem quantifies over the primitive integer grids themselves. [Ordered shape and determinant](../lean/WholeSquareRectangleTorus.lean) · [Physical coordinate reconstruction](../lean/WholeSquareMatchedClassFibre.lean)

A smaller arithmetic input suffices at fixed \(L\). Put \(D_L(y)=y(1-y)/(L-y)\). Then
\[
  D_L(t)=-v,\qquad [D_L(s)]=[D_L(t)],\qquad
  \pi=(1-r_{11}^3)(1-r_{22}^3)
     =\frac{u x^2}{v}=L\left(\frac{s-t}{ts-L}\right)^2 .
\]
The two roots in \(\pi\) are the genuine diagonal rectangle ratios. More precisely \(D_L(s)/D_L(t)=BD/(AC')\), where \(A,B,C',D\) are the four physical cubed ratios above. This is a rational cube strictly between zero and one, since \(B<A\) and \(D<C'\). On the quadratic-in-\(y\) genus-two model the two points therefore have different hyperelliptic coordinates \(z\). Thus both \(s\) and \(t\) solve \(y(1-y)=d z^3(L-y)\) for the **same** \(d\) representing \([-v]\). This four-branch cyclic cubic has genus two. The existing smooth-sextic theorem applies with \(a=L,b=-1,c=0,k=1\) since its discriminant condition is \((2-4L)^2\ne4\), exactly \(L\ne0,1\). Hence for fixed rational \(L\) and a finite menu of \([v]\), there are finitely many \(s,t\), giving finitely many values of the genuine finite-fiber parameter \(\pi\). This proves qualitative finiteness of the primitive grids in this family using only the established smooth-sextic input. Moreover \(v=x/(x/v)\) is a quotient of two **actual** complements on the same row pair, so \([v]=[H_2/H_1]\) for the indicated labels. The single extra class has a physical meaning. For varying \(L\), the class equality \([\pi(s-t)/(ts-L)]=[C]\) is another exact transfer to the diagonal pair, with the displayed extra scalar. [Physical incidence, common sextic and finite transfer](../lean/WholeSquareMatchedClassFibre.lean) · [Four-branch sextic](../lean/WholeSquareFourBranchParameter.lean) · [Diagonal finite-fiber parameter](../lean/WholeSquareCornerComplementProduct.lean)

Even fixing \(L>0,\ L\ne1\) leaves this extra horizontal class locally free at good \(R\). Take
\[
 a=1-9^{-3},\quad b=1-10^{-3},\quad k=1-ab=(12/90)^3 .
\]
In the chart above set \(s=kt\), and choose the pole by the first row-axis complement \(a_1=-at\). The other three axis complements are \(a_2=ua_1,\ b_1=x/a_1,\ b_2=x/(va_1)\). As \(t\to0\) their four limits in row-then-column order are \(0,a,0,b\). Indeed
\[
 x=t^2 X,\ w=tW,\ z=tZ,\quad
 X=\frac{k-1}{kt^2-L},\quad W=\frac{L(t-1)}{L-t}X,\quad Z=\frac{t-1}{L-t}.
\]
All four axis cube values \(1/(1-a_i),1/(1-b_j)\) specialize to nonzero rational cubes. The anchored expressions (1) specialize to \(1,1,1,k\), also rational cubes. Thus every raw root lifts to \(\mathbb Q[[t]]\). These same simple unit roots converge in every \(\mathbb Q_p\) for sufficiently small \(t\). Dividing \(V_e,V_o\) by \(t^4\) gives regular functions whose limits are \(W^2(ZW-X)\), \(W^2(ZW+X)\) at \(X=(1-k)/L,\ W=-X,\ Z=-1/L\). Consequently
\[
     R(0)=\frac{1+L}{1-L},\qquad \operatorname{ord}_t(v)=1 .
\]
The limiting scalar lies off \(0,\pm1,\infty\). At every prime outside the finite bad set of these constant data one may take \(v_p(t)\) arbitrarily large and prime to three, obtaining **all nine local cube roots, this exact \(L\), and \(p\nmid N(R)\)** with a nonzero digit of \(v\). The real chamber is accessible with small negative \(t\). The two short axis increments in the normalized cube values have leading coefficients \(a,b/L\) in \(-t\). Swapping 9 and 10 guarantees they differ if necessary. The other limiting cube values \(9^3,10^3,12^3\) distinguish the clusters, and strict increase separates each two-cell cluster. This is a local obstruction to deducing a uniform menu of the extra class. [Vandermonde leading terms, pole limits and rational taxicab rectangle](../lean/WholeSquareMatchedClassFibre.lean)

## The horizontal divisors on the full fourfold

Write \(F_{ij}=T+X_i+Y_j\) on projective cubed-value space \(\mathbb P^4\), \(X_0=Y_0=0\). After extracting eight projective root ratios this is the full raw fourfold. A two-rectangle level is \(q=P/Q\), where \(P\) is a signed product of four like-color differences and \(Q\) is a monic product of four cell values, counted with multiplicity. For each primitive root \(\xi\) of order \(36\cdot3^k\), the fiber \(P-\xi Q\) is simple and geometrically irreducible on cubed-value space and stays so after lifting to all nine projective roots.

Here are the shape coordinates for this assertion. Relabel rows and columns so the rectangles use their common row and column as anchors. For two rectangles meeting in one cell take complements \(x,y=w/z\) with \(z\) free. For a common row pair take \(x,y=x/z\) with \(w\) free. Transpose for a common column pair. Reversal replaces a complement \(a\) by \(a/(a-1)\). Thus \(q=f(x)g(y)\) for \(f,g\) independently the identity or this involution. With \(Z=f(x)\) the fiber has \(g(y)=\xi/Z\), so is rational and reduced with two free coordinates on six-point moduli, plus the affine pole. Any extra component would have to be an excluded collision hyperplane. Those hyperplanes are defined over \(\mathbb Q\), \(P,Q\) are coprime, and \(\xi\) is nonrational.

Over its geometric generic point the first two cubed rectangle ratios have cubic classes represented by \((1-Z)^{\pm1}\), \((1-\xi/Z)^{\pm1}\), with private simple orders at \(Z=1,\xi\). The other two in the one-cell case have zeros at \(z=x,1/y\), from \(1-x/z,1-yz\). They are distinct since \(xy\ne1\) identically for these choices and \(\xi\ne1\). In the shared-row case they are \(1-w,1-w/z\), with zeros \(w=1,z\). Thus the anchored score cover retains degree \(3^4\). Over the pole line the four axis radicands have four different simple poles because the six marks are generically distinct on this fiber. They retain another factor \(3^4\), giving the full projective degree \(3^8\). The nine units ensure the cover is étale at the generic point. [Pole-line branch calculation](WholeSquareRectangleTorus.md)

These divisors dominate the \(R\)-line. In the one-cell case use \(w=x\) and \(z=1\) in the closure of the fiber. The two score triples then give \(R=+1,-1\) respectively with nonzero Vandermondes at generic \(x\). In the shared-row case \(w=x\) again gives \(+1\), whereas
\[
 V_o-V_e=wx(x-w)\{w(xz+x+z^2-4z+1)+xz^2-4xz+x-2z^3+3z^2+3z-2\}.
\]
The coefficient of \(w\) in braces tends to one as \(x\to0\), since \(z=x/y\to0\) for each pair of orientations. So equality fails generically. Transposition or relabeling changes \(R\) at most by sign or inversion. Every function in \(\mathbb Q(R)^\times\), every mark and \(C\) are units at the generic cyclotomic divisor. [Checked two boundary values and shared-row factorization](../lean/WholeSquareGlobalCyclotomic.lean)

To distinguish two such fibers, consider the two rational projective lines of quartics \(\langle P,Q\rangle,\langle P',Q'\rangle\). A shared component gives proportional quartics by irreducibility. Their projective point is nonrational, so the two rational lines coincide. The quartics \(P,P'\) are independent of \(T\) and \(Q,Q'\) are monic in \(T\) of degree four, giving \(P'=aP,\ Q'=Q+bP\). Unique factorization of \(P\) gives the same omitted row and column multisets. The \(T^3,T^2\) coefficients of \(Q\) determine the first two power sums of its four offsets \(X_i+Y_j\). The linear coefficients give the nonzero row and column counts. The coefficients of \(2X_iY_j\) in the second sum recover the counts of individual cells with both indices positive. Subtraction recovers the remaining counts. Hence \(Q'=Q\). Conversely these three multisets determine the reading up to sign.

The kernel counts 135 distinct signatures among 144 physical flags. The two gap multisets allow at most two matchings of the omitted rows and columns. For a fixed matching, the denominator cells unique to each rectangle specify each orientation, so there are 126 singletons and nine doubletons. The sign has no effect on the even cyclotomic polynomial, and \(-\xi\) has the same order as \(\xi\) at these layers. Each signature and layer has a private rational prime divisor with 12 geometric components for \(k=0\), or \(12\cdot3^k\) in general. Its order in \(\Phi_{36\cdot3^k}(q)\) is one. All other signatures and layers are units there. Taking residues proves linear independence modulo cubes, modulo all physical marks, \(C\), and all scalar functions. A product over any finite set of layers has exactly the sum of their 135 ranks. Even a quotient of cyclotomic norms from several physical readings must cancel the same signature in the same layer with total exponent zero modulo three. An additional norm from outside this list would have to provide the same horizontal residue. [Signature enumeration](../lean/WholeSquareCyclotomicPrivatePlaces.lean) · [Original cyclotomic finite-menu theorem](WholeSquareCyclotomicRectangleProduct.md)

## Specialization with eight rational roots and 135 private good primes

Use the positive additive ellipse \(F_{ij}(n)\) with eight integer roots and remaining value \(W=F_{02}+F_{20}-F_{00}\). The certificate tests all 144 physical flags. The representative of each of the 135 distinct signatures has a packet \((j,p,n,r)\). At that residue the nine entries are distinct units, \(W=r^3\), and \(V_eV_o(V_e-V_o)(V_e+V_o)\ne0\bmod p\). Exactly the indicated signature has \(\Phi_{36}(q)=0\bmod p\). Finally \(q(n+p)\ne q(n)\bmod p^2\), with unit denominators, and \(p\equiv1\bmod36\), which proves the contact is simple in the varying parameter. For example the first packet is \((4,1117,618,682)\). The table checks these statements on the actual ellipse polynomials. Encodings use \(4(9a+b)+2e+f\) for distinct rectangle labels \(a<b\) and orientations \(e,f\), and base-five cell multiplicities. [All 135 kernel-checked packets](../lean/WholeSquareCyclotomicPrivatePlaces.lean) · [Ellipse, positivity and integral roots](../lean/WholeSquarePivotDenominatorEscape.lean)

Each packet lifts by Hensel to a simple algebraic contact \(\theta\in\mathbb Q_p\) with every other signature, all gaps and the good scalar factors units there. Adjoin all \(\theta\), a cube root of every nonzero cell and of every axial difference there, to a finite normal number field. Completely split primes away from the finite exceptions give infinitely many choices for each private place. At such a place prescribe \(n\equiv\theta+p\bmod p^2\). The selected norm has valuation one and all the other norms have valuation zero. All nine roots exist in \(\mathbb Q_p\), and all individual gap units can be made local cubes. Choose distinct primes, as many as desired for each signature outside any prescribed finite set, and apply CRT simultaneously with \(n\equiv-1\bmod31\) and \(n\ge100\). On **one** positive eight-root array the 135 cubic classes are independent even modulo the primes of the *moving* \(N(R(n))\), any specified fixed primes and all physical marks. Each private prime individually sees a local ninth cube, while \(W\) fails its rational cube test at 31. Primitive rescaling of the eight roots leaves \(R,q\) unchanged. On the full ellipse the global ninth-root curve has genus four and has only finitely many rational points by Faltings. [Existing CRT construction and single-reading contacts](WholeSquareCyclotomicContact.md) · [Ninth-root sextic](witness_search.md)

### Heights and large cyclotomic indices

For this ellipse every one of the 135 maps \(q:\mathbb P^1\to\mathbb P^1\) has degree 24, and \(R\) has degree 54. Over \(\mathbb F_{1009}\) all six gap polynomials and all nine cell polynomials have degree six. The product of their 54 pairwise resultants (gaps first, index increasing within each pair for the differences) is 611. The two score Vandermondes have degree 54 and resultant 244. The kernel independently verifies two Bézout certificates by evaluation at 174 and 108 elements of this field. The first pairs the product of the 15 cell and gap factors with the sum of its 15 cofactor products, certifying that no two factors share a root. The second pairs the two Vandermondes. Their respective identity degrees are at most 173 and 107. Full leading degrees and reduction certify coprimality over \(\mathbb Q\). [Bézout coefficients, samples and leading terms](../lean/WholeSquareCyclotomicPrivatePlaces.lean)

Along every one of the above progressions, in logarithmic projective height,
\[
 h(q(n))=\tfrac49 h(R(n))+O(1),\qquad
 h(\Phi_{36\cdot3^k}(q(n)))=\tfrac{16}{3}\,3^k h(R(n))+O_k(1).
\]
Indeed \(h(f(n))=\deg(f)h(n)+O_f(1)\) on \(\mathbb P^1\). For the reduced integer norm, homogeneity and \(3/4\le 1-y+y^2\le1\) for \(0\le y\le1\) give the same leading coefficient for its logarithm. There are finitely many signatures, so adaptive choice of the pair at fixed \(k\) preserves the slope. A two-way estimate \(h(q)\le a h(R)+O(1)\), \(h(R)\le b h(q)+O(1)\) on these locally completed arrays needs \(a\ge4/9,\ b\ge9/4\). It cannot close with \(ab<1\). This rules out that deduction from eight rational roots and local ninth roots at the witnessing primes. It supplies no lower bound for heights of genuine full rational grids.

The same eight-root calculation gives
\[
  \deg(L,t,s,v,(s-t)/(ts-L))=(36,18,24,12,18).
\]
For reproduction write \(A,D,U,C,B,J,S,K,W\) for the nine **cell values** in row order, \(h=D-A,\ i=U-A,\ j=U-D,\ p=C-A,\ b=S-A,\ e=S-C\). The five reduced expressions before canceling constant factors are
\[
 \frac{bpj^2CS}{hie^2DU},\quad
 \frac{-jpS}{ieD},\quad
 \frac{-jpWC}{ieUB},\quad
 \frac{hU}{iD},\quad
 \frac{-hie}{CjS}.
\]
Their numerator-denominator resultants modulo 1009 are respectively \(401,582,466,126,104\). For example \(h(L(n))/h(R(n))\to2/3\), \(h(v(n))/h(R(n))\to2/9\). These are heights of the rational values. Extracting cubefree representatives can decrease them.

There is also a uniform large-layer version of the private-contact construction on this same ellipse. For two distinct signatures the curve \((q_i(n),q_j(n))\) in the two-dimensional torus has an irreducible rational relation of bidegree at most \((24,24)\). Each degree is bounded by the degree of the opposite projection from the parameter line. The image is geometrically irreducible. If it were a torsion translate of a subtorus, equality of the two nonzero degrees would force \(q_j=\pm q_i\) or \(q_j=\pm1/q_i\), since any root of unity relating these rational functions belongs to \(\mathbb Q\). The private base-layer certificate excludes all four.

At a torsion pair, partition the evaluated Laurent monomials of a defining equation into minimal vanishing rational sums. By Mann's theorem all monomial quotients in each block have orders dividing the squarefree product \(B\) of the primes up to the number of terms. The lattice of exponent differences **over all blocks** has rank two. Otherwise its annihilator contains a one-dimensional subtorus, whose translate through the torsion point preserves each vanishing block and lies in the image curve. For two independent differences the determinant \(D\) satisfies \(1\le |D|\le2\cdot24^2=1152\). Inverting that two-by-two matrix after raising to \(B\) shows that each coordinate order divides \(B|D|\). Hence its 3-adic order is at most \(1+6=7\). At a primitive level \(36\cdot3^k\) with **\(k\ge6\)** no other signature takes *any* root of unity at that point. The scalar bad points have degree at most 54 and the gap and cell zeros at most six, while the cyclotomic degree is \(12\cdot3^k\). Moreover a degree-24 map has at most three target values whose entire fiber is ramified, by Riemann–Hurwitz. Conjugacy of the primitive target values thus gives a simple good preimage. Consequently any finite selection from \(k=0\) and \(k\ge6\) has simultaneous private primes outside the moving \(N(R)\) by the same splitting and CRT argument. This bound concerns specialization on the ellipse. The independence on the generic full fourfold above holds at every layer. [Mann, *On linear relations between roots of unity*](https://doi.org/10.1112/s0025579300005210) · [Earlier simple-fiber argument](WholeSquareCyclotomicContact.md)

For a **full rational grid**, the independent elementary noncube theorem and the primitive-order calculation already imply that every reading has a nonzero cubic digit outside \(N(R)\) once \(36\cdot3^k>\max(\{p:p\mid N(R)\}\cup\{0\})\). Neither that conclusion nor the norm formula bounds \(R\). The remaining height question is on the simultaneous rational values \(s\ne t\) in (1), including their common four-branch twist and the additional absolute cube \(J\). [Noncube theorem for every actual pair](WholeSquareCyclotomicCube.md) · [Primitive prime order](WholeSquareCyclotomicRectangleProduct.md)

## Kernel scope

On actual primitive grids, \(\mathtt{matched\_axial\_class}\) identifies \([L]\) with \([C]\), \(\mathtt{physical\_horizontal}\) identifies the additional direction class with a horizontal gap ratio, and \(\mathtt{finite\_physical\_level}\) proves finiteness at fixed \(L\ne0,1\) and fixed direction class assuming only the earlier \(\mathtt{SmoothSexticFiniteness}\). The latter is the indicated case of Faltings. The coordinates in this statement are computed from the grid itself. The norm-polynomial identity, the minimum of four flags, the coordinate and specialization identities, the 135 residue packets, the modular coprimality certificates and the small determinant bound have separate kernel declarations. \(\mathtt{supported\_pair\_quotient}\) takes the earlier good-reduction support statement as input. \(\mathtt{private\_independence}\) proves the linear implication from private valuations. The geometric construction of those valuations in every layer, Hensel and Chebotarev lifting, the height asymptotics and the application of Mann's theorem are written arguments. The kernel does not formalize those steps. [Reciprocal norm and minimum](../lean/WholeSquareGlobalCyclotomic.lean) · [Primitive finiteness and local geometry](../lean/WholeSquareMatchedClassFibre.lean) · [Private places and polynomial certificates](../lean/WholeSquareCyclotomicPrivatePlaces.lean) · [Pinned compiler, revisions, source hashes and axiom reports](../evidence/WholeSquareGlobalCyclotomic.kernel.log)

The shared verification machine slot checked all 48 declarations with Lean 4.33.1 on formal-conjectures revision `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. All three source SHA-256 digests match the compiled files. Every axiom report is a subset of `propext`, `Quot.sound`, and `Classical.choice`. The logged build completed without warnings. [Compiler transcript and hashes](../evidence/WholeSquareGlobalCyclotomic.kernel.log)
