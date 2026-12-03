# An absolute sextic class bound for a cyclic Heron packet

Let \(Z\) be the largest root of a primitive positive distinct integer grid, and write its signed Heron discriminant \(D=d u^6\) with \(d\) a signed sixth-power-free integer. If any one of the six physical packets of three rectangle marks has rank at most one modulo rational torsion, then
\[
\boxed{\qquad \log|d|<552. \qquad}                                   \tag{1}
\]
This bound holds for both signs and with arbitrary ambient rank and scale \(u\). In particular, for every real \(\epsilon>0\), every grid with \(Z\ge\exp(552/\epsilon)\) satisfies \(|d|<Z^\epsilon\) or has all six packet ranks at least two. The threshold at \(\epsilon=1/10\) is \(Z\ge\exp(5520)\). The argument uses a single hyperplane section of a torsion translate. [Physical packets and previous elimination argument](WholeSquareHeronCyclicPacket.md)

## The fixed cubic and the proper hyperplane section

Normalize the raw marks by \(\delta^6=D\), obtaining points \((x,y)\) on \(y^2=x^3+16\). Use the projective linear change \(x=4w,\ y=8v+4\) on the affine chart to write the fixed cubic as
\[
                            F:\ v^2+v=w^3 .
\]
The normalized trace relation changes from \(\sum_{i<j}y_i y_j=-16\) to \(\sum_{i<j}v_i v_j+\sum_i v_i+1=0\). Its homogenization is a hyperplane \(\mathcal H\) of the Segre \(\mathbb P^{26}\) from the three plane cubic embeddings of \(F\), with seven coefficients equal to one. The curve change preserves \(x_i\ne0\) as \(w_i\ne0\).

For a rank-one packet \(P\), write its coordinates as \(([n_i]Q+T_i)_{i=1}^3\) on \(F\) after normalization, where the \(T_i\) are torsion. The generator lifts to a rational nontorsion point on the unnormalized twist modulo torsion. Let \(s=\sum_i n_i^2\ge1\). The image \(C\) of the displayed map in its parameter \(Q\) is an elliptic torsion translate of degree at most \(3s\), by pulling back the three cubic line bundles. The bound includes imprimitive multiplier vectors and constant projections. If \(C\) lay in \(\mathcal H\), a nonempty open subset of \(C\) through \(P\) would satisfy the affine trace equation with all abscissae nonzero. Its closure would give an elliptic translate in the trace surface through the designated open, contrary to the established pole theorem. Thus \(C\cap\mathcal H\) is a proper hyperplane section. Both signs use the same geometric input. Rank zero is impossible for a physical packet, since its sum up to sign is the finite-kernel dual isogeny image of a nontorsion transversal point. [Pole theorem](WholeSquareHeronFixedTwist.md#a-geometric-exclusion-of-elliptic-translates) · [Packet sum and nontorsion](WholeSquareHeronTransversalIsogeny.md)

Use the spherical Chow height \(h_{\rm Ch}\) and its point version \(h_2\), with sup norms at finite places and Euclidean norms at infinity. For this single hyperplane,
\[
                   h_2(P)\le h_{\rm Ch}(C)+\deg(C)\,\tfrac12\log7 .     \tag{2}
\]
To track the constant, specialize the first row \(U\) of the two-row Chow form of \(C\) at the integral hyperplane coefficient row \(\lambda\). This gives the Chow form of the point cycle \(C\cdot\mathcal H\), including multiplicities. The finite-place Gauss norms do not grow, since \(\lambda\) has unit sup norm. At infinity, for a generic unit second row \(V\), the Chow form as a polynomial of \(U\) factors into \(\deg(C)\) linear forms. For each form its log modulus at \(\lambda\) is bounded by the spherical mean over unit \(U\) plus \(\log\|\lambda\|_2+\frac12\sum_{j=1}^{26}1/j\). This follows by unitary invariance and integrating the logarithm of the first complex coordinate on the unit sphere. Integrate in \(V\). The harmonic term cancels the change in the spherical Chow correction from two rows to one. Each point height in the resulting cycle is nonnegative, giving (2) with \(\|\lambda\|_2=\sqrt7\). [Spherical Chow height and specialization, Bost–Gillet–Soulé, §3 and §5](https://doi.org/10.1090/S0894-0347-1994-1260106-X) · [Height conventions and Zhang's inequality, Checcoli–Veneziano–Viada, §2.2](https://arxiv.org/html/1605.04801#S2.SS2)

## Explicit comparisons on the fixed cubic

For \(\widehat h=\frac12\lim_{k\to\infty}4^{-k}h_w([2^k]R)\), the abscissa duplication map on \(F\) is
\[
                    [w:z]\longmapsto[w^4-2wz^3:4w^3z+z^4].
\]
The archimedean coefficient sum is at most \(5\), and the forms are integral. The resulting upper duplication inequality gives \(2\widehat h(R)\le h_w(R)+\frac13\log5\).

For the lower duplication inequality normalize both forms by \(\max(1,|w|)^4\). At finite places with \(|w|>1\) the first form has normalized modulus one. In the integral disc away from \(3\) the reductions have no common zero. At \(2\) the second is a unit. At every other prime a common zero would require \(w^3=2\) and \(4w^3+1=0\), since \(w=0\) cannot work. At \(3\), either \(v_3(4w^3+1)\le2\), or \(w\) is a unit and \(v_3(w^3-2)=2\) by subtracting \(9\). The normalized max is at least \(3^{-2}\) there.

At infinity with \(|w|\le1\), if \(|4w^3+1|<1/2\), then \(1/8<|w|^3<3/8\) and \(|w(w^3-2)|>13/16\). For \(|w|\ge1\), use \(t=1/w\) and the normalized forms \(1-2t^3,\ t(4+t^3)\). If the first has modulus less than \(1/2\), then \(|t|>1/2\) and the second has modulus greater than \(3/2\). Thus the normalized max is always at least \(1/2\). The origin is handled by \([w:z]=[1:0]\). Summing at the places gives \(h_w([2]R)\ge4h_w(R)-\log18\). Iteration for torsion yields \(h_w(R)\le\frac13\log18\).

For the point embedding, write \(M=\max(1,|w|)\). At finite places the point sup norm is exactly \(M^{3/2}\). At infinity \(t=|v|/M^{3/2}\) satisfies \(t^2-t\le1\) by the curve equation, so \(t^2\le21/8\). The squared Euclidean norm is at most \((37/8)M^3\). Its lower bound is \(M^3\). For \(|w|\ge1\), the triangle inequalities for \(v^2+v=w^3\) give \(|v|\le1+|w|^{3/2}\le1+|w|^2\), so \(|w|^3\le |v|^2+|v|\le |v|^2+1+|w|^2\). When \(|w|\le1\) the affine coordinate \(1\) suffices. Consequently
\[
 h_2(R)\ge3\widehat h(R)-\tfrac12\log5,\qquad
 h_2(R)\le\tfrac12\log(333/4)\quad\text{for torsion }R.              \tag{3}
\]

Images of torsion parameters are Zariski dense torsion points of \(C\). Their Segre point heights add from the three factors, so the essential minimum of \(C\) is at most \(\frac32\log(333/4)\). Zhang's upper inequality gives \(h_{\rm Ch}(C)\le3\log(333/4)\deg(C)\). Put \(\mu=\widehat h(Q)\). With \(\deg C\le3s\), the sum of the three lower comparisons in (3) and the upper bound (2) now give
\[
  3s\mu-\tfrac32\log5
  \ \le\ h_2(P)
  \ \le\ 3s\big(3\log(333/4)+\tfrac12\log7\big).
\]
Since \(s\ge1\), this yields \(\mu\le3\log(333/4)+\frac12\log35<15.047\). For the numerical comparison use \(\log(333/4)<4.423\) and \(\log35<3.556\), certified by the exponential series with \(e>1957/720\).

## Height of the generator bounds the class

Write \(\ell=\log|d|\). The rational generator before normalization has the same \(\mu\) as its image on \(F\). A sixth-power-free equation for its rational twist has coefficient \(b=16d/k^6\), \(k\in\{1,2\}\), and \(|b|\ge |d|/4\). For \(\ell\ge144\) Theorem 1.2 of Voutier–Yabuta gives
\[
                             \mu>\ell/36-0.27 .
\]
In its coefficient-\(1/36\) case the two subtracted terms are \(0.2247\) and \(0.2262\), so the assertion follows from \(0.2262+\log4/36<0.27\). In the other cases its coefficient is at least \(1/24\), and the subtracted constant including normalization is less than \(2\). Since \((1/24-1/36)\ell\ge2\), those estimates already give \(\mu>\ell/36\). Thus \(\ell<36(15.047+0.27)<552\) for \(\ell\ge144\), and (1) holds below \(144\) as well. [Voutier–Yabuta, Theorem 1.2, Acta Arithmetica 173 (2016)](https://arxiv.org/html/1305.6560v4)

The class read from the reciprocal-abscissa ratios \((1,b/a,c/a)\) is also exact, since their signed Heron value is \(D/a^6\). For a lowest-terms rational representative \(A/B\), \(B>0\), the signed sixth-free integer representative has absolute value at most \(|A|B^5\), so its logarithmic height is at most \(6h(A/B)\). A denominator valuation \(-j\) contributes residue at most \(5j\) modulo six. Inequality (1) uses the generator estimate directly. [Reciprocal ratios and signed class](WholeSquareHeronCyclicPacket.md#recovering-the-signed-class-and-the-root-cutoff)

By the fixed-twist theorem the finite class range in (1) makes the entire cyclic-packet sector qualitatively finite. The explicit root cutoff above uses the additional condition \(|d|\ge Z^\epsilon\). An explicit root bound on the bounded-class sector would need further control within each twist. Grids whose six packet ranks are all at least two outside this finite class range also remain to be controlled. [Fixed-twist finiteness and its height scope](WholeSquareHeronFixedTwist.md)

Lean verifies the affine change of model, the trace and duplication forms, local numerical comparisons, the sixth-power denominator residue, the generator-height implication and the numerical threshold. The assembly of algebraic heights, the Chow specialization, Zhang's theorem, Voutier–Yabuta and the geometric pole theorem are written inputs. [Lean](../lean/WholeSquareHeronCyclicHeight.lean) · [Pinned audit](../evidence/WholeSquareHeronCyclicHeight.kernel.log)
