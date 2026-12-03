# A fixed six-gap cube class on rational eight-root perimeters

Fix the core \(1,10;9,12\), the transpose of \(1,9;10,12\), and normalize its first root to one. The two arms have actual rational roots \((X,Y)\), \((Z,W)\) on the elliptic strips
\[
 E_V:\ Y^3-X^3=999,\qquad E_H:\ W^3-Z^3=728.
\]
Write
\[
 F_V=(X^3-1)(X^3-729),\qquad F_H=(Z^3-1)(Z^3-1000).
\]
The six-gap product is exactly \(\Delta=727272 F_VF_H\). Thus fixing \([\Delta]\) is equivalent to \(F_VF_H=\delta u^3\) for a fixed representative \(\delta\ne0\) after dividing the target by \(727272\). This equation is placed on the **product of the two rational elliptic strips**. A positive admissible perimeter is a point in the open region with \(X>9,\ Z>10\), with distinct additive values and any other required real ordering. The other two arm roots are uniquely determined by the marked ones. [Eight rational roots](WholeSquareMixedCubicPerimeter.md) · [Normalization and fixed class in Lean](../lean/WholeSquareFixedSixGapClass.lean)

## The exact common twist

Choose a representative \(c\) of \([F_V]\). The two arms must lie on
\[
 C_{V,c}:\ F_V=c\,v^3,\qquad
 C_{H,\delta/c}:\ F_H=(\delta/c)\,w^3
\]
over their respective elliptic strips. Conversely points on those two covers give \(u=vw\). Representatives differing by a rational cube give the same condition after rescaling the added root. The classes \(c\) in this union still vary. [Inverse twist and both directions in Lean](../lean/WholeSquareFixedSixGapClass.lean)

On each compact plane cubic the affine first-root coordinate has a simple pole at each of the three points at infinity. A factor \(X^3-r^3\) with \(r=1,9\) has nine simple zeros. The three possible first roots are nonzero and the ordinate cubed at each is also nonzero. The derivative in the ordinate is nonzero, so the first coordinate is a local parameter. For \(F_V\) the two zero sets are disjoint, giving eighteen simple zeros and poles of order six. The same argument applies to \(F_H\) with \(r=1,10\). The cubic cover of a strip is geometrically connected, since a simple zero rules out a cube. The eighteen zeros have ramification index three and the poles are unramified. Riemann–Hurwitz gives \(2g-2=18(3-1)=36\), or \(g=19\), including after any nonzero constant twist. Faltings therefore makes each individual two-arm twist fibre finite. [Riemann–Hurwitz](https://stacks.math.columbia.edu/tag/0C1B) · [Explicit finiteness hypothesis and reduction](../lean/WholeSquareFixedSixGapClass.lean)

For any subset of the fixed-class perimeters, including the positive distinct ones, finiteness is equivalent to a **finite menu for \([c]\) on that subset**. A fixed finite prime support for either axis suffices. Fixing \(X\) already fixes \([c]\) and gives finitely many \(Z\), and the transpose argument fixes \(Z\) first. Away from the prescribed product support, a nonzero digit on one axis must be canceled by the opposite digit on the other. The private-prime construction for moving \([\Delta]\) forces the other axis to be a unit and hence cannot be used to keep \([\Delta]\) fixed. [Finite menu equivalence, support and coupled digits](../lean/WholeSquareFixedSixGapClass.lean)

## The cubic surface cover and its elliptic curves

The surface \(S_\delta\) is the normalization of \(E_V\times E_H\) in the extension \(u^3=F_VF_H/\delta\). Geometrically it is
\[
 (C_{V,1}\times C_{H,\delta})/\mu_3,\qquad
 \zeta:(v,w)\longmapsto(\zeta v,\zeta^{-1}w).
\]
The function \(u=vw\) is invariant. The two individual radicands are independent over the product function field because each has a simple zero along a divisor where the other is a unit. The degree-nine product cover thus has the stated degree-three quotient. The fixed points of the diagonal action come precisely from two branch zeros, one on each factor. At the resulting \(18^2\) points the local weights are \(1,-1\) modulo three and the quotient singularity is \(A_2\). The quotient is unramified in codimension one, its canonical class pulls back to the ample canonical class of the product, and the minimal resolution is crepant. It follows that the surface is of general type, with \(K^2=2\cdot36^2/3=864\). [Volume arithmetic](../lean/WholeSquareFixedSixGapClass.lean)

There is **no curve of geometric genus zero or one meeting the open where both arm functions are finite and nonzero**. Consider the smooth projective normalization of any such curve. At least one projection to an elliptic strip is nonconstant because the map from the surface to the product is finite. Genus zero is then impossible by Riemann–Hurwitz. In genus one each nonconstant projection is unramified. At a preimage of a branch zero on one side the order of its pulled-back factor is one. The other factor has order either one or a multiple of three. A constant projection on the open contributes order zero. The sum is therefore one or two modulo three, whereas \(F_VF_H/\delta=u^3\) requires a multiple of three. The branch contributions have the same sign, so even coincident branch sets cannot cancel. This argument also applies to a different fixed positive core, with the two factors on each side formed from its two seed starts, even if the strips are isogenous. For the seed they are already nonisogenous over \(\mathbf Q\) since \(999/728\) is not a rational cube, by the cubic-twist isogeny criterion. [Order obstruction in Lean](../lean/WholeSquareFixedSixGapClass.lean) · [Cubic-twist isogeny criterion](WholeSquareMixedCubicBand.md#rational-isogenies-and-the-product-cover) · [Seed class check](../lean/WholeSquareTwistMenuDescentStripEscape.lean)

In fact a curve with one constant projection in the open has geometric genus \(19\) by the fibre calculation. If both projections are nonconstant, put \(d_V,d_H\) for their degrees. At a point over the branch zeros let \(e,f\) be the respective ramification indices, counted as zero if the corresponding projection does not land at a branch zero. Then \(e+f>0\) is a multiple of three and
\[
 e+f\le3\big((e-1)_++(f-1)_+\big).
\]
Summing over the pulled-back zeros gives \(18(d_V+d_H)\le3(4g-4)\). Each degree is at least two, since degree one would give genus one. Thus \(g\ge7\). [Ramification charge and genus bound in Lean](../lean/WholeSquareFixedSixGapClass.lean)

The only elliptic curves on the indicated compactification lie in the ramification boundary. Over a branch zero of one arm, the reduced fibre is the other entire elliptic strip. Over a pole the unramified lifted points are permuted transitively and the reduced geometric fibre is instead the genus-\(19\) cover of the other strip. Exceptional curves over the intersections are rational. Each arm has two rational branch zeros, precisely the original two rows or two columns. Thus four elliptic boundary curves can have rational points over \(\mathbf Q\). On them a row or column is repeated and \(F_VF_H=0\), so none describes a positive distinct perimeter with a nonzero six-gap class. [Seed equations](../lean/WholeSquareFixedSixGapClass.lean)

A direct projection to a fixed curve of genus at least two is also unavailable. Compose such a hypothetical map with the quotient map from \(C_{V,1}\times C_{H,\delta}\). The pullbacks of two independent regular differentials extend across the indeterminacy set of codimension two. They are invariant under the diagonal action. Its invariant regular one-forms are precisely the two one-dimensional spaces pulled back from the two elliptic strips, since invariants on each individual curve descend through the cubic quotient. Two independent elements of that sum have nonzero wedge, while two forms from a curve have zero wedge.

## The remaining arithmetic and the ninth value

An infinite family of rational perimeters with fixed \([\Delta]\) would have to be **Zariski dense on this surface**. Otherwise it would lie in finitely many curves, and the ones meeting the eligible open have genus at least two, so Faltings applies. Weak Bombieri–Lang for this fixed surface would therefore imply finiteness. General type and the absence of elliptic curves alone supply no unconditional finiteness result here. In particular, passage to the product of two fixed genus-\(19\) curves does not reduce the arithmetic to a fixed finite set of twists. [Finiteness on each twist](../lean/WholeSquareFixedSixGapClass.lean) · [Faltings](https://doi.org/10.1007/BF01388432)

The obstruction to a finite unramified descent is visible in the resolution. At the intersection of two branch divisors the local equation is \(xy=u^3\) after taking the two strip functions as parameters and absorbing the constant. In the \(u\)-chart of the blow-up write \(u=st,\ x=s^2t,\ y=st^2\). The two exceptional components give valuations \(2,1\) and \(1,2\) of \(x,y\), respectively. Thus adjoining a cube root of the first factor ramifies on the resolution. The common twist may acquire primes from simultaneous approach to two branch divisors. At a good prime where this happens the missing value can still reduce to a nonzero seed cube, since
\[
 N=X^3+Z^3-1
   =g_{ij}^{\,3}+(X^3-g_{i0}^{\,3})+(Z^3-g_{0j}^{\,3})
 \qquad(i,j\in\{0,1\}).
\]
The last two terms vanish at the chosen double branch. The local ninth-cube condition at such good primes does not force avoidance of those components. This explains a ramification issue in the descent rather than furnishing rational points on the fixed-class surface. [Coupled digits and exact ninth specialization](../lean/WholeSquareFixedSixGapClass.lean)

For genuine full grids one must impose \(n^3=N\) on the fixed-class surface. This is a separate cubic cover. On \(E_V\times E_H\) the function \(N\) has a simple zero away from both strip branch divisors. Indeed at generic \(X\), take \(Z^3=1-X^3\). Both coordinates are nonzero, so are their ordinates away from the finite exceptional choices, and the derivative of \(N\) in the \(Z\)-coordinate is nonzero. There the six-gap cover is unramified, so the order of \(N\) remains one after adjoining \(u\). Hence the ninth root adds a geometrically independent cube condition, leaving the dimension two. At fixed \(X>9\) the additional radicand on \(E_H\) is \(Z^3+a\) with \(a=X^3-1>728\). Its nine simple zeros are disjoint from the eighteen branch zeros of \(F_H\), and its poles have order three. The joint cover of that strip has degree nine, with index three at all twenty-seven branch points, giving genus \(82\). Each fixed-arm slice with both cube conditions has finitely many rational points by Faltings. The additional cover inherits the exclusion of rational and elliptic curves on the eligible open, since their images under a finite map would have genus at most one. On the elliptic boundary \(N\) becomes one of the known arm cubes, while the repetition still excludes an eligible full grid. [Fixed-arm disjointness and genus arithmetic](../lean/WholeSquareFixedSixGapClass.lean)

Lean checks the class normalization, common twist reductions, support finiteness implication, local order constraints and numerical Riemann–Hurwitz consequences. The smooth projective models, branch enumeration, surface geometry and application of Faltings are written inputs. [Lean](../lean/WholeSquareFixedSixGapClass.lean) · [Source SHA-256 and pinned kernel](../evidence/WholeSquareFixedSixGapClass.kernel.log)
