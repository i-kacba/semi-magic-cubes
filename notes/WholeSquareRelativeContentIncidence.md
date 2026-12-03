# Shared and private line contents in the relative height bound

Let \(g_{ij}=d_i e_j c_{ij}\) be a sorted primitive grid, with ordinary row and column root contents \(d_i,e_j\) and cores \(c_{ij}=\mathrm{crossGcd}(g,i,j)\). Write \(Z=g_{22}\), \(C=\max c_{ij}\), \(D=\operatorname{lcm}_i d_i\) and \(E=\operatorname{lcm}_j e_j\). Pick any increasing row pair \(i<k\) and column pair \(j<l\), and put \(B_r=d_k/\gcd(d_i,d_k)\), \(B_c=e_l/\gcd(e_j,e_l)\). These choices can vary by grid.

## Retain the selected numerator on both axes

For a triple of line contents \(a_0,a_1,a_2\) of gcd one, the last content \(a_2\) is the lcm of \(a_2/\gcd(a_2,a_0)\) and \(a_2/\gcd(a_2,a_1)\). If the selected pair ends at 2, this lcm divides the product of the selected numerator and the other terminal numerator.

If the pair is \(0,1\), put \(x=\gcd(a_2,a_1)\) and \(y=\gcd(a_1,a_0)\). The two divisors \(x,y\) are coprime by primitivity, so \(x\mid a_1/y\). Consequently
\[
 a_2=x\frac{a_2}{\gcd(a_2,a_1)}
   \ \mid\ \frac{a_1}{\gcd(a_1,a_0)}\frac{a_2}{\gcd(a_2,a_1)}.
\]
Thus any selected numerator pays one whole endpoint factor. Apply this statement in both orientations. The remaining endpoint numerators are at most \(B_c C\) and \(B_r C\) by the perpendicular bound. Hence
\[
 d_2\le B_rB_c C,\qquad e_2\le B_rB_c C,\qquad
 Z\le B_r^2B_c^2 C^3.
\]
Choosing an arbitrary perpendicular pair and using \(B_c\le B_r C\) gives \(Z\le B_r^4C^5\) for any selected row pair. Transposition covers any selected column pair. In particular \(4\beta+5\gamma<1\) now suffices for a cutoff with \(B\ll Z^\beta\), \(C\ll Z^\gamma\). With separate bounds on both choices, the condition is \(2\beta_r+2\beta_c+3\gamma<1\). [Primitive factor and root box in Lean](../lean/WholeSquareRelativeContentIncidence.lean) · [Perpendicular numerator](../lean/WholeSquareRelativeContentHeight.lean)

## The opposite rectangle pays for private prime powers

For the row pair \(i,k\) write \(t=\gcd(d_i,d_k)\) and \(L_r=\operatorname{lcm}(d_i,d_k)\). Let \(V_{ik}=g_{k0}^3-g_{i0}^3\). Additivity gives
\[
 V_{ik}=g_{kh}^3-g_{ih}^3\qquad (h=0,1,2).
\]
Each of these differences is divisible by \((t e_h)^3\). Taking the lcm gives the positive integer \(\lambda_{ik}=V_{ik}/(tE)^3\). Write \(s=\gcd(e_j,e_l)\), \(L_c=\operatorname{lcm}(e_j,e_l)\) and \(\mu_{jl}=H_{jl}/(sD)^3\) for the corresponding horizontal cube gap \(H_{jl}\).

In the selected rectangle, the difference of the two opposite products of cube values is \(V_{ik}H_{jl}\). Strip the common factor \((d_i d_k e_j e_l)^3\), and use \(t L_r=d_i d_k\) and \(s L_c=e_j e_l\). The exact result is
\[
 (c_{il}c_{kj})^3-(c_{ij}c_{kl})^3
 =\left(\frac{D}{L_r}\frac{E}{L_c}\right)^3\lambda_{ik}\mu_{jl}.
\]
The two quotients of lcms give precisely the positive excess of the depth at each omitted line over the maximum at its other two lines. The identity charges their product to the same core rectangle. It uses both actual cube gaps, including their common factors.

For the rectangle opposite \((2,2)\), define
\[
 S_r=\gcd(d_2,\operatorname{lcm}(d_0,d_1)),\qquad
 S_c=\gcd(e_2,\operatorname{lcm}(e_0,e_1)).
\]
The last row and column contents factor as
\[
 d_2=S_r\frac{D}{\operatorname{lcm}(d_0,d_1)},\qquad
 e_2=S_c\frac{E}{\operatorname{lcm}(e_0,e_1)}.
\]
The bound at this rectangle is therefore
\[
 Z^3\lambda_{01}\mu_{01}
   <\bigl(S_r S_c\,c_{22} c_{01}c_{10}\bigr)^3.
\]
Strictness uses the positive diagonal product \(c_{00}c_{11}\). In particular \(Z<S_r S_c C^3\), and \(Z<C^3\) on the locus with both shared endpoint contents equal to one. The gap quotients are obtained by exact division. This argument uses neither the common numerator of the rectangle profile nor fixed-core geometry. [Exact gap and core identities](../lean/WholeSquareRelativeContentIncidence.lean)

## Keep the gap quotients with the selected numerators

For any columns \(h,b\), the numerator \(e_h/\gcd(e_h,e_b)\) is at most \(E/e_b\), because \(e_b(e_h/\gcd(e_h,e_b))=\operatorname{lcm}(e_h,e_b)\mid E\). Therefore
\[
 \left(\frac{e_h}{\gcd(e_h,e_b)}\right)^3\lambda_{ik}
 \le \frac{V_{ik}}{(t e_b)^3}
 < (B_r c_{kb})^3 .
\]
The last step uses the positive lower endpoint of the same column gap. Transpose the estimate for the row contents. With the choices \(a,b\) of the remaining endpoint factors from the first section, the combined bound is
\[
 Z^3\lambda_{ik}\mu_{jl}
  <\bigl(B_r^2 B_c^2\, c_{kb} c_{al} c_{22}\bigr)^3 .
\]
Applying the displayed numerator bound once more with \(h=l,b=j\) eliminates \(B_c\) and gives
\[
 Z^3\lambda_{ik}^{\,3}\mu_{jl} < B_r^{12} C^{15}.
\]
Thus lower bounds \(\lambda_{ik}\gg Z^{\eta_r}\), \(\mu_{jl}\gg Z^{\eta_c}\) for the actual chosen pairs reduce the one-ratio threshold to \(4\beta+5\gamma-\eta_r-\eta_c/3<1\). The three actual core weights can be used in the two-ratio estimate. [Gap-weighted inequalities in Lean](../lean/WholeSquareRelativeContentIncidence.lean)

## Which prime powers remain

At a prime \(p\), primitivity gives \(\min_i v_p(d_i)=\min_j v_p(e_j)=0\). Cross contents are coprime, so nonzero line-content depths occur on at most one axis. In the shared endpoint one has
\[
 S_r=\gcd(d_2,d_0)\gcd(d_2,d_1),\qquad
 S_c=\gcd(e_2,e_0)\gcd(e_2,e_1).
\]
All four factors on the right, two on each axis, have pairwise disjoint prime support. Consequently the second height bound leaves only duplicated line content, with multiplicity the lesser depth at the two lines.

The cores obey a further exclusion. If \(p\mid D/d_i\), the three row-normalized roots \(g_{ij}/d_i\) have equal cubes modulo \(p\), since \(D^3\) divides every horizontal gap. If one of these roots vanishes modulo \(p\), all three vanish and \(pd_i\) divides every root in the physical row. This contradicts the definition of \(d_i\). In particular
\[
 \gcd\left(c_{ij},\,\frac{D}{d_i}\frac{E}{e_j}\right)=1.
\]
Equivalently the rational root \(g_{ij}/(DE)\) has reduced numerator \(c_{ij}\) and denominator \((D/d_i)(E/e_j)\). An occurring core prime cannot lie on a shallower line of the same axis. [Core incidence and shared factors in Lean](../lean/WholeSquareRelativeContentIncidence.lean)

The two global height bounds leave a quantitative condition on genuine simultaneous cube lifts. One sufficient input is a uniform upper bound for
\[
 \frac{S_rS_c}{(\lambda_{01}\mu_{01})^{1/3}}
\]
with exponent \(\sigma\) in \(Z\), together with a core exponent \(\gamma\) with \(\sigma+3\gamma<1\). The actual three-core product can replace \(C^3\) in that test. The alternative is a subcritical bound for \(B_r^2B_c^2C^3/(\lambda_{ik}\mu_{jl})^{1/3}\). Either estimate may be selected separately per grid.

Coprimality of the contents and the small directed numerators by themselves give no bound for \(S_rS_c\). The two integer triples \((n,1,n)\), \((n+1,1,n+1)\) have gcd one separately and all cross gcds equal to one. Their \(0,1\) directed numerators are one, while the shared endpoint product is \(n(n+1)\). These triples test the incidence constraints on contents alone. On actual grids the missing input must also use the size of the synchronized cube gaps or the actual core values. None of the estimates above establishes a subcritical bound on the entire rational nine-root locus. [Pinned audit](../evidence/WholeSquareRelativeContentIncidence.kernel.log)
