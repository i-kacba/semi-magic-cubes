# A product shape for the entire additive cube grid

Let \(g_{ij}\) be **cube values** in an additive grid of nine distinct positive rational cubes. Independently sort the rows and columns. The corner \(b=g_{00}\) is the smallest value. Define \(U_i=1-b/g_{i0}\) and \(V_j=1-b/g_{0j}\). Both axes run strictly increasingly from zero to a value below one. Set
\[
k=U_1/U_2,\qquad v=U_2V_1,\qquad w=U_2V_2,\qquad h=1/U_2 .
\]
The triple \((k,v,w)\) is a complete invariant under reciprocal axis rescaling \((U_i,V_j)\mapsto(sU_i,V_j/s)\) for nonzero reference coordinates. The reciprocal reference scale \(h\) recovers both axes. [Normalization](../lean/WholeSquareProductShape.lean) · [Equality of shapes](../lean/WholeSquareProductShapeObstruction.lean)

## Exact lift criterion

For fixed rational \((k,v,w,h)\), a sorted positive additive grid of nine distinct rational cubes with these coordinates exists if and only if all of the following hold.

- \(0<k<1\) and \(0<v<w<1\).
- The four numbers \(1-v,1-w,1-kv,1-kw\) are rational cubes.
- \(1<h<\min(1/v,1/w)\).
- The four numbers \(1-1/h,1-k/h,1-hv,1-hw\) are rational cubes.

Additivity gives \(g_{ij}=g_{i0}+g_{0j}-b\), hence \(1-U_iV_j=b\,g_{ij}/(g_{i0}g_{0j})\) is a cube. The boundary complements are ratios of cube values. Conversely, put \(U=(0,k/h,1/h)\), \(V=(0,hv,hw)\). After normalizing the corner to one, the reconstructed values are
\[
G_{ij}=\frac{1-U_iV_j}{(1-U_i)(1-V_j)}
      =\frac1{1-U_i}+\frac1{1-V_j}-1.
\]
The first formula gives rational cubes and the second gives additivity, strict order on both axes and positivity. Distinct axes and positive cube translates give nine pairwise distinct cells by the existing rational cube-progression theorem. Re-extraction from the reconstructed grid gives precisely the specified coordinates. Clearing denominators and applying the established additive-grid equivalence connects this fixed-shape criterion to the official natural-number statement. [Extraction, reconstruction and official equivalence](../lean/WholeSquareProductShapeGrid.lean) · [Distinctness](../lean/CubeProgressions.lean) · [Additive equivalence](../lean/AdditiveGrid.lean)

## An ordered shape with no rational lift

Take \((k,v,w)=(189/208,26/27,2248064/2248091)\). Its four positive interior roots are \(1/3,3/131,1/2,59/131\), in the order \((1-v,1-w,1-kv,1-kw)\). The admissible interval contains \(1000001/1000000\). For **every** nonzero rational \(h\), at least one of the four boundary conditions fails. [Exact roots and local obstruction](../lean/WholeSquareProductShape97.lean) · [No grid at the given shape](../lean/WholeSquareProductShapeObstruction.lean)

Write \(h=n/d\) in lowest terms, and clear the coefficients using \(L=208\cdot27\cdot2248091\), a unit modulo 97. The affine numerators and denominators reduce projectively to
\[
A=n-d,\quad B=n-62d,\quad C=d-80n,\quad E=d-20n
\qquad (\bmod 97).
\]
If two integral forms \(A',B'\) divided by a common denominator \(H\) are rational cubes, then \(A'H^2,B'H^2,(A')^2B'\) are integral cubes. Indeed, writing \(A'=Hx^3,B'=Hy^3\), their rational roots are \(Hx,Hy,Hx^2y\), and an integer with a rational cube root has an integer cube root. Reduction and removal of the common cube factor \(L^3\) therefore force \(An^2,Bn^2,Cd^2,Ed^2,A^2B,C^2E\) to be cube residues. This argument also applies when \(n\) or \(d\) vanishes modulo 97.

A cube residue \(z\) must satisfy \(z=0\) or \(z^{32}=1\). Each test is homogeneous of degree three before taking the residue character, so it suffices to check the 97 points \([t:1]\) and the point \([1:0]\). None survives. At \([0:1]\) the mixed product \(A^2B=-62\) fails. At \([1:0]\) the mixed product \(C^2E=(-80)^2(-20)\) fails. The same certificate applies to every rational triple reducing to \((62,80,20)\) with a common denominator prime to 97. The theorem `no_lift_of_residues` takes that denominator and its three integral numerators as inputs. Coprimality rules out simultaneous vanishing of \(n,d\) modulo 97. The finite check and the rational transfer were checked by the pinned Lean kernel. [Projective certificate](../lean/WholeSquareProductShape97.lean) · [Kernel transcript](../evidence/WholeSquareProductShape_kernel_all.log)

## Uniform question

The example proves that the four interior conditions are simultaneously achievable and may still fail to lift. A disproof of the official target requires an obstruction for **every** ordered interior shape and every rational \(h\) in its admissible interval. The theorem `no_official_iff_uniform` makes that quantifier statement equivalent to a negative answer to the official problem. Conversely, a single shape satisfying all eight cube conditions at an admissible scale supplies a full witness. The uniform statement remains open. [Exact quantifiers](../lean/WholeSquareProductShapeGrid.lean)
