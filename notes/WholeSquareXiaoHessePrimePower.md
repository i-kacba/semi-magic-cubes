# Prime-power cutoffs and transversal concentration

Work on a full primitive physical grid in the branch \(Q=t^3>Z^3\),
where \(Q=b/\gcd(b,B)\) is the Hesse denominator excess and \(L=kt^3\)
with \(k=1\) or \(2\). The weight at \((r,c)\) is \(d_{rc}^3\).
The nine roots \(d_{rc}\) are pairwise coprime and multiply to \(t\).
Let \(D_r=\prod_c d_{rc}\), \(E_c=\prod_r d_{rc}\).
[Definitions and saturation](WholeSquareXiaoHesseFermat.md)

## An effective cutoff on both physical axes

At a pivot of weight root \(a=d_{rc}\), divide the two opposite-row
roots in column \(c\) by \(D_r/a\). Call the positive integer quotients
\(H<G\). The opposite row gap pays \(D_r^3\). Thus
\[
 a^3\mid G^3-H^3,\qquad G<aV,\qquad V=t/D_r.
\]
Each prime of \(a\) sees both opposite roots as units. For \(p\ne3\),
the full \(p^{3e}\) for \(p^e\mid a\) lies in one of
\(G-H\) and \(G^2+GH+H^2\). For \(p=3\), the linear factor
carries at least \(3^{3e-1}\), by the unit cube-depth theorem.
The same reasoning applies to columns. This gives
\[
 p^{3e}<3a^2\min(t/D_r,t/E_c)^2
 \qquad(p^e\mid a,\ e>0).
\]
If two physical positions share a line and \(a\ge b\) are their
weight roots, let \(J=t/(ab)\), the product of the other seven.
Using their shared line makes \(V\le J\). When \(a=p^e\), cancellation
gives \(a<3V^2\) and \(t<9J^5\). Both conclusions are Lean theorems
on the full grid, and the prime \(3\) and unit weights on the
other seven positions are included. [Lean](../lean/WholeSquareXiaoHessePrimePower.lean)

## What the factor split gives for composite weights

On the shared line of the two selected weights let \(a=\ell q\),
where \(\ell\) consists of the prime powers paid by the linear factor
and \(q\) consists of those paid by the quadratic factor. Allocate
the power of \(3\) to \(\ell\). Using the same normalized opposite gap
gives
\[
 \ell^3<3Va,\qquad q^3<3V^2a^2 .
\]
Cancelling powers of \(a\), and using \(t=Jab\le Ja^2\), gives
\[
 t<3JVq^3,\qquad t<9JV^4\ell^6 .
\]
The two weaker bounds with \(V\) replaced by \(J\) are checked in Lean
with the factor inequalities as explicit hypotheses. In particular
\(q=1\) gives \(t<3J^2\). For a wholly quadratic weight \(\ell=1\)
the bound is \(t<9J^5\) regardless of its number of prime factors.

An effective global premise for this aligned approach is that, for
some selection of an aligned pair with \(a\ge b\) on each grid, one
of \(JVq^3\) and \(JV^4\ell^6\) is at most \(C t^{1-\varepsilon}\)
with fixed \(C,\varepsilon>0\). Then \(t^\varepsilon<9C\).
A simpler condition using \(J\) alone and one factor is
\(J\ll t^\theta\), \(q\ll t^\psi\) with \(2\theta+3\psi<1\), or
\(J\ll t^\theta\), \(\ell\ll t^\phi\) with \(5\theta+6\phi<1\).
Pure power comparisons \(t<KJ^m\) and \(J^n\le C t^s\)
give \(t^{n-ms}<K^n C^m\) when \(ms<n\). The Lean implication
states this strict exponent margin explicitly.
[Factor and concentration implications](../lean/WholeSquareXiaoHessePrimePower.lean)

## The six transversals and the two normalized marks

Write \(A_x\) for the product of the four physical arms of \(x\).
The charge identity gives \(g_x A_x=t d_x e_x\), with \(e_x\) a
positive integer. The exact coordinate reduction identifies
\(t/A_x=\operatorname{lcm}(U_i,V_j)\) in crossed coordinates.
Since \(U_iV_j=d_x\operatorname{lcm}(U_i,V_j)\), the residue \(e_x\)
is the crossed residual root and \(\prod_x e_x=B\).
[Exact coordinate reduction](WholeSquareXiaoHesseFermat.md)

For a physical transversal \(\sigma\), let \(T_\sigma\) be the product
of its three weight roots, \(M_\sigma=t/T_\sigma\) the product of the
other six, and \(B_\sigma=\prod_{x\in\sigma}e_x\). Each outside weight
occurs in exactly two of the three arm products, so
\[
 \prod_{x\in\sigma}A_x=M_\sigma^2,\qquad
 \prod_{x\in\sigma}(g_x/t)=t B_\sigma/M_\sigma^3 .
\]
The common sum of the three normalized cubes is \(k\). The
arithmetic–geometric mean inequality therefore gives
\[
 3t B_\sigma\le k M_\sigma^3,\qquad
 3 B_\sigma T_\sigma^3\le k t^2 .
\tag{1}
\]
For two nonattacking positions, complete their transversal by the
remaining intersection \(z\). Then \(M_\sigma=J/d_z\).
This sharpens the bound \(t<J^3\) by using the third position and
its residual. The least common multiple of the two selected
normalized denominators is exactly \(M_\sigma\), since their two
arm sets cover the six positions off the transversal. Hence an
upper bound \(M_\sigma\le C t^{1/3-\varepsilon}\) for some selection
would bound \(t\) effectively, by (1).

For two aligned positions the least common multiple of the two
normalized marks in the opposite rows and remaining column is
exactly \(J\). Their arm sets cover all seven remaining positions.
Thus the concentration premise on \(J\) is precisely a height
restriction on those two actual marks through their denominators.

Multiplying (1) over every transversal counts each position twice
inside and four times outside. It gives \(27 B\le k^3t^3\).
The Xiao height inequality and \(kt^3\le3Z^3\) also give
\(k^2t^3\le27B^9\). The resulting range runs from \(B\) of order
\(t^{1/3}\) to \(B\) of order \(t^3\), so this multiplication
leaves room for growing \(t\). Equivalently, if some transversal
satisfied \(T_\sigma\ge c t^{2/3+\varepsilon}\) with fixed
\(c,\varepsilon>0\), (1) would yield \(t^{3\varepsilon}\le k/(3c^3)\).
For the two largest individual weights, the formal order comparison
gives \(J^9\le t^7\). Indeed the other seven are each at most \(b\),
so \(J^2\le b^{14}\le(ab)^7\). The exponent \(7/9\) misses each
subcritical exponent above.
[Existing residual height inequality](WholeSquareXiaoHesseDenominator.md)

## All nine denominators and the width of the physical square

Put \(W=Z^3-g_{00}^3\), the sum of the two outer cube gaps. Each
normalized root \(g_x/t\) in lowest terms has denominator \(A_x\).
Since \(k/3\) lies strictly between the minimum and maximum
normalized cubes, every normalized cube has distance less than
\(W/t^3\) from \(k/3\). Equality to \(k/3\) is impossible for a
rational cube because its valuation at \(3\) is \(-1\). Clearing
one reduced denominator therefore gives
\[
 1\le \big|3\,\operatorname{num}(g_x/t)^3-k A_x^3\big|
     <3W A_x^3/t^3 .
\]
Each weight is in four arm products, so \(\prod_x A_x=t^4\).
Multiplying the nine strict inequalities gives the unconditional
constraint
\[
 t^5<27W^3 .
\tag{2}
\]
Lean checks the multiplication from the denominator product and
the nine separation bounds as explicit premises. The physical
denominator identifications and separations use the argument above.

There is a sharper written bound from all eighteen unordered pairs
on common physical lines. For such a pair \(x,y\), let \(z\) be
the third cell of its line. Then \(\gcd(A_x,A_y)=d_z\), as the arm
sets share exactly \(z\). If \(B_{xy}=\operatorname{lcm}(A_x,A_y)\),
the distinct normalized roots differ by at least \(1/B_{xy}\).
Each cell occurs in four pairs, and is the third cell in two, so
\[
  \prod_{\{x,y\}} B_{xy}=t^{16}/t^2=t^{14}.
\]
If \(W<t^3/6\), all normalized cubes exceed \(1/6\), since their
mean on every transversal is \(k/3\). Both roots in each pair then
exceed \(1/2\), so their cube difference has magnitude greater
than \(3/(4B_{xy})\). One pair has \(B_{xy}\le t^{7/9}\), giving
\(W>(3/4)t^{20/9}\) in this case. In the complementary width
range \(6W\ge t^3\). In both ranges we obtain
\[
 t^{20}\le(6W)^9 .
\tag{3}
\]
The product of all eighteen normalized cube differences is also
\((\Delta/t^{18})^3\), since each axial gap occurs three times.
In the narrow range the same lower bounds therefore give
\(\Delta>(3/4)^6 t^{40/3}\).

An effective global narrow-width estimate \(W^n\le C t^m\) with
\(9m<20n\) would now give \(t^{20n-9m}\le6^{9n} C^9\).
The available span budget \(W<2t^3\) falls outside this margin.
[Span budget](WholeSquareXiaoHesseWeights.md)

## Scope across the varying coefficients

The weight and factor-size inequalities allow an unbounded comparable
family even when all nine weights are composite. Choose distinct positive
integers \(a_i,b_i\), and take
\[
 \ell_i=a_iN+1,\qquad q_i=b_i^2N^2+b_iN+1,\qquad d_i=\ell_iq_i
 \quad(1\le i\le9).
\]
The eighteen polynomials are pairwise coprime over \(\mathbb Q\).
Choose \(N\) divisible by 6 and their nonzero pairwise resultants.
Every value is then one modulo every prime of a relevant resultant,
so the eighteen values are pairwise coprime. Every prime of a
quadratic factor \(q_i\) is \(1\bmod3\), because \(b_iN\) is a
nontrivial cube root of unity there. A choice of increasing \(a_i,b_i\)
and a permutation of the positions place the largest two weights
in either geometry. Now \(t\asymp N^{27}\), \(J\asymp N^{21}\),
\(T_\sigma\asymp N^9\), and \(V\asymp N^{18}\) for either axis at
each pivot. All nine arm inequalities and both factor-size inequalities
at every pivot have strict slack. Positive real additive cube profiles
with sum \(k\) satisfy the same size restrictions. This is a family
of coefficient and size controls. The construction leaves out the
simultaneous integer residue and ninth-root requirements.

For the whole-family band criterion, write
\(v_r=D_r^3m_r\), \(h_c=E_c^3n_c\) for the actual opposite gaps.
The mixed classes satisfy \([v_rh_c]=[m_rn_c]\) modulo cubes.
Thus a fixed prime support modulo cubes for the three \(m_rn_c\)
on some full band would suffice for qualitative finiteness of the
primitive grids. By the product-and-mark criterion, fixed supports
for \([n_0n_1n_2]\) and one \([m_r n_c]\) also suffice on a
row band, with the corresponding column statement by transposition.
This identifies which moving parameters must be controlled after
removing the nine weights. The whole-family review gives the finite
menu implication and ninth-cover avoidance for each shape. Avoidance
of the cover's image leaves the needed height or support restriction
on its rational image open.
[Entire-family review](WholeSquareUniformFamily.md) · [Band finiteness](WholeSquareMixedCubicBand.md)

The transversal and eighteen-pair calculations, the coefficient family and the comparison
with the whole-family criteria are written arguments. An unconditional
subcritical bound on the selected marks, or an effective absolute
bound for the composite saturated branch, remains open here.
