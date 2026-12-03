# Common gap content and three exact line norms

Work on one axis of a primitive, positive additive cube grid. Write the two common physical cube gaps as \(hL,hK\), where \(0<L<K\) and \(\gcd(L,K)=1\). On line \(i\), let \(c_i\) be the root content and let \(x_i<y_i<z_i\) be the primitive roots. Write \(H_i\) for the gcd of their two cube gaps. The physical and primitive contents satisfy
\[
 c_i^3 H_i=h.
\]

## What the lcm and widths measure

Primitivity gives \(\gcd(c_0,c_1,c_2)=1\). The exact lcm identities are
\[
 \operatorname{lcm}(H_0,H_1,H_2)=h,\qquad
 \gcd(c_j,c_k)^3\operatorname{lcm}(H_j,H_k)=h .
\]
In particular, the quotient in the earlier content-cube divisibility is exactly
\[
 \frac{\operatorname{lcm}(H_j,H_k)}{c_i^3}
   =\frac{H_i}{\gcd(c_j,c_k)^3},
 \qquad \{i,j,k\}=\{0,1,2\}.
\]
Thus the full lcm retains every prime power of the original gap gcd. Removing one line only removes the common cube factor of the other two line contents. [Earlier divisibility](../lean/WholeSquareOneLineGlobalHeight.lean) · [Exact identities](../lean/WholeSquareNormGapLcm.lean)

Divide by \(c_2\), the far-line content, and let \(w_j\) be the common reduced denominator on line \(j\) in that chart, for \(j=0,1\). The primitive roots on line \(j\) have a Bézout combination equal to one. The common denominator is consequently the reduced denominator of \(c_j/c_2\). Put \(W=\gcd(w_0,w_1)\) and \(D_j=\gcd(H_2,H_j)\). Then
\[
 w_j=\frac{c_2}{\gcd(c_2,c_j)},\qquad w_j^3D_j=H_j,\qquad
 (ZW)^3D_0D_1=z_2^3 H_0H_1.
\]
The last formula uses \(ZW=z_2w_0w_1\) and retains the exact width gcd. It compares all three primitive gap contents without discarding widths or prime powers. [Width estimate](../lean/WholeSquarePhysicalScale.lean) · [Exact width and height](../lean/WholeSquareNormGapLcm.lean)

## The contribution of the full norms

Write the step parameters as \(y_i=x_i+t_i m_i\), \(z_i=x_i+t_i n_i\), with \(0<m_i<n_i\) and \(\gcd(m_i,n_i)=1\), and set \(Q_i=m_i^2-m_in_i+n_i^2\). Let \(G_i\) be the coefficient content of the reversed quadratic and \(d_i=\gcd(x_i+y_i+z_i,z_i n_i+x_i(n_i-m_i))\). The outer norm multiplied by \(t_i n_i\), then divided by the common \(K\), gives
\[
 H_iG_i=3t_im_in_i(n_i-m_i)d_i,\qquad
 H_iG_i\,k_i=9t_im_in_i(n_i-m_i)Q_i,
 \qquad k_i=3Q_i/d_i\in\mathbf Z_{>0}.
\]
The first and outer norm equations also recover both primitive cube gaps from the first identity. In particular these norm equations synchronize the rows exactly as \(c_i^3H_i=h\), with shared reduced coordinates \(K,L\). [Original line norms](../lean/WholeSquareReverseLineNorm.lean) · [Forward and reverse implications](../lean/WholeSquareNormGapLcm.lean)


Write the upper norm multiple on line \(i\) as \(H_i k_i\). Exactly
\[
 \operatorname{lcm}_i(H_i k_i)
   = h\,\operatorname{lcm}_i\!\left(\frac{k_i}{\gcd(k_i,c_i^3)}\right).
\]
Thus taking the lcm of the upper multiples still retains \(h\) in full. Only factors of the extra multipliers can cancel against the line contents. [Exact lcm of the norm multiples](../lean/WholeSquareNormGapLcm.lean)

Using \(z_i^2<z_i^2+x_i z_i+x_i^2\) and the existing inequality \(ZW<z_0z_1z_2\) gives the combined bound
\[
 (ZW)^2\prod_i G_i
  <(3K)^3\prod_i m_i(n_i-m_i)d_i .
\]
It uses the actual \(d_i\) on each line. For example, an absolute upper bound \((3K)^3\prod_i m_i(n_i-m_i)d_i\le C Z W^2\prod_iG_i\) on either axis would give \(Z<C\). The exact lcm and width formulas above furnish equalities and do not supply this upper bound. [Combined inequality](../lean/WholeSquareNormGapLcm.lean)

## The remaining condition on three starts

The synchronized first and outer norms for three **distinct physical starts** already give a square. From the recovered gaps, the three values \((c_ix_i)^3\) and their translates by \(hL,hK\) are positive rational cubes. The existing distinct-start theorem supplies the distinctness of the entire array. There is no separate vertical norm condition to impose to obtain the official square. [Three rational starts](../lean/ThreeRationalTranslates.lean) · [Reduction from synchronized norms](../lean/WholeSquareNormGapLcm.lean)

For a control at unbounded height, repeat the primitive line \((r^2,r(r+1),(r+1)^2)\) in all three positions. Here \(t=1\), \(m=r\), \(n=2r+1\), \(K=r^3+(r+1)^3\), \(L=r^3\), and \(H=d=Q=3r^2+3r+1\). The coefficient identity and all three norm equations hold exactly. The contents and widths are one, the full lcm is \(H\), and the width inequality is \(z<z^3\). Both the lcm and the height diverge with \(r\), even though all three \(k_i\) equal three. There is also a primitive exact two-start control of unbounded height, obtained by transposing the Pell strip and repeating its upper line. These controls have fewer than three distinct starts. A uniform estimate for the actual three-distinct-start families, allowing the choice of axis, remains open. [Pell strip](../lean/WholeSquarePellStrip.lean) · [Controls and kernel transcript](../evidence/WholeSquareNormGapLcm.kernel.log)
