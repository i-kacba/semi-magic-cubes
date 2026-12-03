# The reciprocal-content cubics on a fixed core

Use sorted indices \(0,1,2\) on both axes. On a primitive grid write \(g_{ij}=d_i e_j c_{ij}\), with the ordinary row and column root contents \(d_i,e_j\) and \(c_{ij}=\mathrm{crossGcd}(g,i,j)\). Fix \(M_{ij}=c_{ij}^3\). The nine labelled rectangle quotients of \(g\) equal those of \(c\), since the row and column factors cancel. Every ordered \(2\times2\) minor of \(M\) is strictly negative. The two independent first rows span the third, and both statements hold on the columns. [Exact ratios and rank certificate](../lean/WholeSquareFixedCoreFibre.lean) · [Physical factorization](../lean/WholeSquarePhysicalScale.lean)

## Coupling and branch positions

Put \(x_i=(d_0/d_i)^3\) and \(y_j=(e_0/e_j)^3\), so \(x_0=y_0=1\). The normalized cube array is \(M_{ij}/(x_i y_j)\). On the nonzero chart the full additive condition is precisely

\[
(M_{00}x_i-M_{i0})y_j=M_{0j}x_i-M_{ij}.
\]

Write \(M_{2j}=aM_{0j}+bM_{1j}\). The minors on the row pairs \((0,2)\) and \((1,2)\), relative to that on \((0,1)\), give \(a<0<b\). All coefficients are rational functions of \(M\), obtained from the nonzero minor of rows and columns \(0,1\). Write also \(M_{i2}=a'M_{i0}+b'M_{i1}\). The two normalized reciprocal contents come from the projective cubics

\[
R_2^3=aR_0^3+bR_1^3,\qquad S_2^3=a'S_0^3+b'S_1^3,
\]

with homogeneous coordinates \(R_i=1/d_i\), \(S_j=1/e_j\). The left kernel, for example, is proportional to \((a,b,-1)\), and the right kernel to \((a',b',-1)\). All coefficients are nonzero. Let \(t=x_1\). Then the whole coupling is

\[
x_2=a+bt,\qquad y_j=\frac{M_{0j}t-M_{1j}}{M_{00}t-M_{10}}.
\]

The denominator vanishes only outside the compatible chart, by the nonzero \((0,1)\)-minor. The equation for \(j=1\) fixes the parameter on the second cubic by a Möbius map. The equation for \(j=2\) follows from its column relation. Conversely these formulas imply every cleared rectangle equation, including the \((2,2)\) equation. Positive rational cube roots of the four normalized coordinates recover the nine positive rational roots by multiplying the row and column scales and the fixed cores. Clearing denominators and dividing by the content gives a unique primitive representative, which can be tested for the exact prescribed core. Lean proves that equal \(t\) on equal cores gives equal primitive grids. [Coupling, right kernel, and primitive injectivity](../lean/WholeSquareFixedCoreFibre.lean)

The first cubic is a degree-nine cover of the \(t\)-line, branched at \(0,-a/b,\infty\). Pulled back by the Möbius map, the second is a degree-nine cover branched at the two zeros \(M_{12}/M_{02},M_{11}/M_{01}\) and the shared pole \(M_{10}/M_{00}\). The minors and the positive third row give the strict ordering

\[
0<-a/b<M_{12}/M_{02}<M_{11}/M_{01}<M_{10}/M_{00}.
\]

The signs come from the sorted indexing, with the rectangle pairs \((0,1),(0,2),(1,2)\) labelled \(2,1,0\), respectively. The physical parameter lies between \(-a/b\) and \(M_{12}/M_{02}\). In fact \(x_2>0\) gives the lower bound. Increase from row 0 to row 1 gives \(M_{10}/t>M_{00}\), and positivity of \(y_2\) gives the upper bound. These are precisely the six marks of the known Möbius-pole fibre, expressed in the reciprocal-content coordinate. Four private simple branch points show independence of the four Kummer classes over the algebraic closure. At the two shared poles the inertia still has order three. The smooth complete fibre product has genus \(82\) by Riemann–Hurwitz. Faltings gives finiteness of primitive grids at fixed cores. [Fixed-profile fibre and genus](WholeSquareCanonicalPrimitive.md#the-complete-transversal-fibre) · [Previously identified axial elliptic quotients](WholeSquareDirectionSurface.md) · [Faltings](https://doi.org/10.1007/BF01388432)

## Effectivity and the exact core condition

Let \(L=\operatorname{lcm}_{ij}(\operatorname{num}q_{ij}\operatorname{den}q_{ij})\) for a fixed labelled profile. Every exact core entry divides \(L\). Thus a computable height bound supplied as a function of the nine cores gives a computable fixed-profile bound by taking its maximum over the finite box \([0,L]^9\). The reverse reduction computes \(q\) directly from \(c\). Lean verifies both transfers. Fixing the core inside one profile imposes precisely the core-depth tests at primes dividing \(L\), since the other depths vanish on every full grid. At those finitely many places the exact depths are locally constant wherever the nine cube values are finite and nonzero. This also applies after primitive normalization, by subtracting the minimum entry depth and then taking row and column minima. [Effective reductions and exact finite set of places](../lean/WholeSquareFixedCoreFibre.lean) · [Core divisibility](../lean/WholeSquareProfileContentInverse.lean)

On a populated fibre, one can preserve those depths by staying near a chosen local lift at each prime of \(L\) while choosing a pole arbitrarily close to a row mark and a column mark at two new good inert primes. At each new prime all nine cube equations have local roots and the core is a unit. The variable content factors occur on opposite axes at the two primes. This is a finite-place test, with usual Hensel and weak-approximation inputs. It leaves the global rational point of the same genus-82 curve as the height problem. Passing the test at finitely many places supplies no uniform prime support for the four radicals. [Both-axis local reconstruction](WholeSquareProfileContentInverse.md#both-axes-at-fixed-profile)

The two cubic projections alone supply no rank gate for a height method. The known effective S-integral results apply with a supplied finite support, and the known effective modular families require a map satisfying their stated geometric hypotheses. The fixed-profile audit rules out the direct harmonic base change for the ordinary Kummer chart and leaves other certified moduli maps open. The exact core filter gives no such map or support. A bound independent of the cores would bound all primitive grids, since every primitive grid has its own core. [Fixed-profile method audit](WholeSquareEffectiveDefectProfile.md) · [Bérczes–Evertse–Győry](https://arxiv.org/abs/1301.7168) · [Alpöge](https://arxiv.org/abs/2109.07917) · [Fan–von Känel](https://arxiv.org/abs/2501.17155)

Lean checks the coupling and branch inequalities, reconstruction uniqueness, and the arithmetic core/profile reductions. The function-field interpretation, ramification, Faltings and the local lifting argument use the written geometric and arithmetic inputs. [Pinned kernel audit](../evidence/WholeSquareFixedCoreFibre.kernel.log)
