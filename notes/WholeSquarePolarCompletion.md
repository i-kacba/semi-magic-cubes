# Effective completion from a polar line and bounded residuals

Let \(g\) be a positive sorted primitive additive grid of cube roots and \(Z=g_{22}\). Write \(d_i,e_j\) for the full row and column contents. Mark any row \(i\), with primitive shape \(a_j=g_{ij}/d_i\), and set \(X=a_2\). The column case follows by transposition. In the units of \(d_i\), the three reduced fractions \(g_{rj}/d_i=n_{rj}/w_r\) in row \(r\) have a common denominator because the differences of their cubes are integral. The residual \(c_{rj}=g_{rj}/(d_r e_j)\) is a positive integer. [Physical cell factors](../lean/WholeSquarePhysicalScale.lean) · [Common widths](../lean/WholeSquareSingleLineHeight.lean)

## One small residual in each shifted row

The two contents determine the denominator and numerator multiplier of row \(r\).
\[
 w_r=\frac{d_i}{\gcd(d_i,d_r)},\qquad
 s_r=\frac{d_r}{\gcd(d_i,d_r)},\qquad
 n_{rj}=s_r e_j c_{rj}.
\]
In particular \(\gcd(s_r,w_r)=1\). The identities
\[
 n_{r\ell}^3-n_{rj}^3=(a_\ell^3-a_j^3)w_r^3
\]
give \(s_r^3\mid a_\ell^3-a_j^3\). The outer gap is positive and less than \(X^3\), so \(s_r\le X\). Also \(e_j\mid a_j\), so \(e_j\le X\). Consequently one residual \(c_{rj}\le K\) gives \(0<n_{rj}\le X^2K\). [Lean reduction](../lean/WholeSquarePolarThue.lean)

- If \(j>0\), use column 0. The positive integer gap gives \(w_r^3\le n_{rj}^3-n_{r0}^3<n_{rj}^3\).
- If \(j=0\), put \(D=a_2^3-a_0^3\) and \(m=n_{r0}\). Then \(u^3-Dw_r^3=m^3\) with \(u=n_{r2}\) and \(1\le m\le X^2 K\). The cubic \(t^3-D\) is irreducible over \(\mathbb Q\). Any rational root would be integral and contradict Fermat at exponent three for \(a_0\) and \(a_2\). The remaining middle root is tested at its required integer cube value.

Theorem 3, equation (3.3) of Bugeaud–Győry applies to \(F(U,W)=U^3-DW^3\), with degree \(n=3\), coefficient bound \(H=\max(3,D)\) and right-hand side bound \(B=\max(3,M)^3\), where \(M=X^2K\). The constant \(3^{3(n+9)}n^{18(n+1)}\) is \(3^{108}\). Their bound is \(\max(|u|,|w_r|)<\exp(3^{108}H^4(\log H)^5\log B)\). Using \(\log H\le H\), \(\log B\le 3\max(3,M)\), and \(e<3\) gives the integer majorant
\[
 B_{\rm Thue}(D,M)=3^{\,3^{108}\max(3,D)^9(3\max(3,M))}.
\]
Lean takes this specialization as the explicit premise `ThueBound bugeaudGyoryBound`. For concrete instances, `thue(thueinit(t^3-D,1),m^3)` is PARI/GP's unconditionally certified call. The explicit estimate gives a terminating search even for instances that exceed the implementation's limits. [Bugeaud–Győry, Theorem 3](https://doi.org/10.4064/aa-74-3-273-292) · [PARI/GP reference](https://pari.math.u-bordeaux.fr/dochtml/html-stable/Polynomials_and_power_series.html#thueinit)

One bounded residual in **each** shifted row suffices. The two columns may coincide. For supplied \(X,K\), set
\[
 S=\max\left(X^2K,\max_{0\le D\le X^3}B_{\rm Thue}(D,X^2K)\right).
\]
Both reduced widths are at most \(S\). The marked content is their lcm, and `height_of_two_start_denominators` gives \(Z<X^2S^3\). The exact normalized score of a matching \(\sigma\) is
\[
 k_\sigma=P\prod_r c_{r,\sigma(r)},\qquad P=\prod_r o_r\prod_j o'_j,
\]
where the six \(o\)'s are the shared reduced widths. Thus \(k_\sigma\le K\) gives the two residual inputs. Bounding just \(\prod_r c_{r,\sigma(r)}\) also suffices. If \(\sigma(i)=0\), both shifted rows use \(j>0\), giving the elementary bound \(Z<X^8K^3\). This includes the identity matching when the mark is the first row. [Exact transversal](../lean/WholeSquareTransversalWidths.lean) · [Marked height from denominators](../lean/WholeSquareTwoShiftEffectivity.lean)

## Scope of the shared-width condition

If \(o_i\le O\), the width from either other row \(r\) back to the marked row is \(s_r\). Hence \(o_r\mid s_r\) and \(o_r\le X\). Each \(o'_j\) divides \(e_j\le X\). In particular all six overlaps are bounded and \(P\le OX^5\).

If a second distinct positive rational start with root width \(w_0\) is supplied, every further positive start distinct from the first two has \(o_i\le w_0\). Ordering the three starts and taking the primitive physical representative retains the marked primitive shape, and distinctness of the nine positive cubes is automatic. The six overlap bounds thus hold throughout this third-start search. A cutoff in \(X,O\) alone would give a decision procedure for the unrestricted third start on these inputs. The argument for full \(k_\sigma\) uses the extra residual factors. [Overlap transfer](../lean/WholeSquarePolarCompletion.lean) · [Marked reconstruction](../lean/WholeSquareTwoShiftEffectivity.lean) · [Distinctness](../lean/CubeProgressions.lean)

For the shape alone, each shifted triple still requires \(T,T+H,T+D\) to be rational cubes with fixed \(0<H<D\). The exact transverse ratio parametrizes the same fiber. The homogenized two-cubic system is a smooth complete intersection in \(\mathbb P^3\) of genus 10. The equation \(T(T+H)(T+D)=Y^3\) only imposes cubeness of their product. Its \(S\)-integral bound needs the width-prime support in advance. The existing Faltings reduction gives finiteness for a fixed shape, and the rank methods require additional fiber data. A general effective estimate for these unrestricted shifted rows remains open here. [Shift fiber and arithmetic scope](WholeSquareTwoShiftEffectivity.md) · [Genus and rank audit](WholeSquareGenusTenDemjanenko.md)

## Two finite searches

For the physical ratio \(q_r=g_{rj}/g_{ij}\) within a fixed perpendicular line, the exact relation is \(a_jq_r=n_{rj}/w_r\). Its reduced denominator is \(a_jw_r/\gcd(a_j,n_{rj})\). Thus a width bound and a bound on the denominator of \(q_r\) are equivalent up to the fixed multiplier \(a_j\le X\). The complete shifted row is determined by \(q_r\) and the two marked gaps whenever the two other prescribed values are positive rational cubes. A bound on the separate crossing ratio of primitive entries gives the earlier mixed height estimate. [Width divisibility and crossing ratio](../lean/WholeSquarePolarCrossCode.lean) · [Comparison](WholeSquareExactPolar.md#one-datum-from-the-perpendicular-direction)

With supplied bounds \(V,K\) on a polar coordinate and a normalized score, choose the marked line among all six and take \(X=3V^2\). The exact menu contains its primitive shape. Transposition sends a matching to its inverse and preserves its score. Use \(w_r\le S\) and \(0<n_{rj}\le X^2K\) at the selected column to test the other two integer cube values of each shifted row. Clear the two widths at their lcm, check the exact score and root conditions, and keep each distinct primitive grid. Equivalently, exhaust the resulting physical height interval. The fixed caps give an unconditional finite algorithm by Bugeaud–Győry. Uniform caps \(V,K\) valid together for every grid remain open.

With supplied bounds \(V_h,V_v\) on perpendicular polar coordinates, the nine positions and two exact `lineTable` menus give a direct finite search. At each position take the lcm of the two primitive corner roots and restore the row and column at that scale. Exactly four further positive integer cube tests suffice. The kernel proves the exact existence equivalence and \(Z<9V_h^2V_v^2\). Uniform perpendicular caps remain open. [Exact menu and both cutoffs](../lean/WholeSquarePolarCompletion.lean) · [Intersection code](../lean/WholeSquarePolarCrossCode.lean) · [Pinned kernel](../evidence/WholeSquarePolarCompletion.kernel.log)
