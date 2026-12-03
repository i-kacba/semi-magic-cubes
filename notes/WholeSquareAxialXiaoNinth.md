# Exact center cubes on the unit-content control profile

The control in [the axial content comparison](WholeSquareAxialXiaoCredit.md#limits-of-the-comparison) has values
\[
  a^3+M(A_i+B_j),\qquad A=(0,9,25),\quad B=(0,1,3),\quad a,M>0.
\]
Its left neighbor of the center, center, and far corner have offsets 9, 10, and 28. Write \(x,y,z\) for their roots. Cubeness at offsets 9 and 10 is equivalent to
\[
  10x^3-9y^3=a^3,\qquad M=y^3-x^3.
\]
If \(M=t^3\), Fermat's theorem at exponent three excludes these two positive rational roots. For the integral anchor \(a=1\), Bennett's uniqueness theorem for \(|p x^3-q y^3|=1\) gives \(x=y=1\) from the known solution at \((p,q)=(10,9)\), so \(M=0\). This excludes all positive integer scales on that anchor, including scales outside the cubical family. [Bennett, Theorem 1.1](https://www.math.ubc.ca/~bennett/B-Crelle2.pdf)

## What the exact center leaves unbounded

For \(a=1\), put \(s=Dn\) and \(M=s(3+30s+100s^2)\), so \(1+10M=(1+10s)^3\) and \(M\ge Dn\). At distinct offsets \(i<j\), a common prime of \(a^3+Mi\) and \(a^3+Mj\) divides \(M(j-i)\). If \(28!\mid M\) and \(\gcd(a,M)=1\), the prime divides \(M\), a contradiction. Taking \(D\) divisible by \(28!\) gives pairwise coprime values. Requiring further prime powers in \(D\) makes all nine values cubes at any prescribed finite set of places by Hensel at 1. The ordinary and crossed cube contents are one, hence \(C_*=W=1\). The product of the nine positive real roots divided by their largest root grows without bound, since the seven nonzero offsets outside the far corner each give roots growing with \(M\).

Even with both offsets 9 and 10 exact, the same obstruction is available when \(a\) varies. The smooth diagonal cubic \(10x^3-9y^3=a^3\) has the rational origin \([1:1:1]\). The Jacobian formula \(Y^2=X^3-432(10\cdot(-9)\cdot(-1))^2\), followed by rescaling \(X,Y\) by \(6^2,6^3\), gives \(E:Y^2=X^3-75\). The tangent \(10x-9y-a=0\) at the origin also meets the curve at \([-8:-11:19]\). This point has infinite order. Indeed, good reduction gives \(\#E(\mathbf F_7)=9\) and \(\#E(\mathbf F_{11})=12\). At 7 the cubical values are \(0,1,-1\), with multiplicities \(1,3,3\). At 11 cubing is bijective. Prime-to-residue-characteristic injection bounds rational torsion by 3. The 3-division polynomial is \(3X(X^3-300)\), and neither \(X=0\) nor \(X^3=300\) gives a rational point. The rank and torsion are also recorded for `24300g1`. [Cremona tables](https://raw.githubusercontent.com/JohnCremona/ecdata/master/allcurves/allcurves.20000-29999)

The real elliptic curve is connected, and an infinite-order point generates a dense subgroup. At each of finitely many primes, choose an open subgroup on which \(x/a\) and \(y/a\) are as close to 1 as desired. These subgroups have finite index because the projective elliptic curve over each local field is compact. A common multiple of the infinite-order point generates a subgroup in all of them and remains dense over the reals. In the real chart, choose \(q=M/a^3=(y/a)^3-(x/a)^3\) in a compact interval with positive endpoints and nonempty interior. The real equations recover positive \(x/a,y/a\) throughout this interval, so it contains infinitely many of the selected points.

Clear denominators to a primitive integral triple \((a,x,y)\) with \(a>0\). A prime dividing \(a,M\) would divide \(x,y\), by the two marker equations. At each chosen prime the unit ratios \(x/a,y/a\) force \(a\) to be a unit, by primitivity. Making the ratios sufficiently close to 1 yields \(28!\mid M\), after including the primes up to 28, and makes all nine values local cubes at every prescribed prime. All the integer values are pairwise coprime. A bound on \(a\) would leave only finitely many triples since both real ratios are bounded. As \(a\) grows, the product of the nine real roots divided by the largest root grows at least as \(a^8\). Here too \(C_*=W=1\). The exact roots used in this argument are the anchor and the two markers.

## One finite list for the fixed profile

Normalize by \(a\) and set \(q=M/a^3\). Adding the exact far-corner cube to the exact center and neighbor gives the cover of the \(q\)-line obtained by adjoining cube roots of \(1+9q,1+10q,1+28q\). Over \(\overline{\mathbf Q}(q)\) the three classes are independent modulo cubes, by valuation at their distinct simple zeros. The smooth projective model is geometrically connected of degree 27 over the line. The three zeros and infinity each have inertia 3. At infinity every function has pole order one, and their quotients are local cubes over the algebraically closed residue field. Thus Riemann–Hurwitz gives \(2g-2=-54+4\cdot18=18\). Faltings's theorem gives a finite list of rational \(q\) from all three exact markers, common to every primitive grid with these offsets. Each \(q\) gives at most one positive normalized grid, and the normalization is injective on primitive grids. This is a qualitative finiteness result. The full cover has degree \(3^8\), nine branch points of inertia 3 and genus 13123.

The four exact roots also give a smaller curve for a rational-point calculation. In the existing four-offset quotient, pair the anchor and its offset-9 marker against the offset-10 and offset-28 markers. For \(u=a^3/M\) and \(t=ax/(yz)\), this gives
\[
 0<t<1,\qquad S^2=324t^6+436t^3+81,\qquad
 u=\frac{S-9+38t^3}{2(1-t^3)}.
\]
Indeed \(u(u+9)=t^3(u+10)(u+28)\), and the displayed ordinate is the corresponding signed square root of the discriminant. Conversely, retain the points with \(0<t<1\), \(u>0\), and all three values \(1+9/u,1+10/u,1+28/u\) rational cubes. They recover exactly the three-marker scales \(q=1/u\) with \(q>0\). The remaining cell tests recover the full profile. [Four-offset quotient](../lean/FourOffsetCurve.lean#L260)

## Certified finite menus for sorted grids

For a sorted positive grid write \(a=g_{00}\), \(y=g_{11}\), \(Z=g_{22}\), and take the reduced fraction
\[
  \frac{p}{q}=\frac{y^3-a^3}{Z^3-a^3}\in(0,1).
\]
The exact equation for the key \((a,p/q)\) is
\[
  qy^3-pZ^3=N,\qquad N=(q-p)a^3>0.
\]
The former uniform premise quantified positive \(a,Z\) and signed \(y\). At \(Z=a\), totalized division gives ratio zero. If \(0<Z<a\), the ratio condition forces \(Z<y<a\), by strict increase of cubing, and the bound \(Z\le a\) is immediate. If \(Z>a\), it forces \(a<y<Z\). The certificate interface uses the last case, which holds on the sorted diagonal.

For \(p=m^3,q=n^3\), the exact equation factors as
\[
  N=(ny-mZ)((ny)^2+ny\,mZ+(mZ)^2)\ge (mZ)^2.
\]
For the ratio \(1/2\), three distinct positive cubes would be in arithmetic progression, excluded by the checked descent. [Cube progressions](../lean/CubeProgressions.lean)

For general \(0<p<q\), put \(\alpha^3=p/q\). Write \(R=y/Z\). The equation gives \(R>\alpha>0\), and \(q\alpha^2\ge q\alpha^3=p\ge1\) since \(\alpha<1\). Consequently
\[
  0<R-\alpha=\frac{N}{qZ^3(R^2+R\alpha+\alpha^2)}\le\frac{N}{Z^3}.
\]
This is also the second-kind estimate \(0<y-\alpha Z\le N/Z^2\). The elementary lower estimate from a nonzero integer binomial residual has the same exponent. For two distinct solutions with \(Z_2\ge Z_1\), rational separation and the one-sided error give \(1/(Z_1 Z_2)\le N/Z_1^3\), hence \(Z_2\ge Z_1^2/N\). This separates large solutions and leaves their maximum open.

When \(Z>2N\), the error is strictly smaller than \(1/(2Z^2)\), and the reduced denominator is at most \(Z\). Mathlib's Legendre theorem therefore makes \(R\) a convergent. Write \(R=u/v\) in lowest terms, \(Z=kv\) and \(y=ku\). Then
\[
   N=k^3 B(u,v),\qquad B(u,v)=qu^3-pv^3>0.
\]
In particular \(B(u,v)\mid N\) and \(1\le k\le N\).

A certificate for one key supplies a finite set of rational fractions and a Lean proof that every convergent with positive residual dividing \(N\) belongs to that set. If \(D\) is the largest denominator in the set, or zero for the empty set, the checker computes \(\max(2N,ND)\). A continued-fraction prefix by itself leaves later indices unaccounted for. For example, a completed Thue computation can supply the needed proof by certifying the residual tests for each positive divisor of the right-hand side, or an arithmetic argument can exclude the tail directly. The certificate interface verifies the consequence of a completeness proof with the Lean kernel. For the irreducible key \((a,p/q)=(1,1/2)\) an actual complete set is \(\{1\}\). A positive divisor of \(N=1\) is one, so \(2u^3-v^3=1\) forces \(u=v=1\) by the checked cube progression classification and \(v>0\). The computed cutoff is 2.

The menu cutoff is the maximum of the individual cutoffs and zero. Lean proves every cell of every covered sorted grid belongs to the resulting finite integer interval. A certified menu therefore produces a searchable integer box even when the family is given through a separate membership test. A supplied grid height cap gives a covering list of ordinary keys by inspecting the box. Per-key certificates concern all sorted triples with those keys. Classical effective Thue theory gives a bound for a fixed irreducible form, with monic equation \((qy)^3-pq^2Z^3=q^2 N\). The pinned library has Legendre's theorem and no available formal Thue solver was found. The remaining input for a general key is its checked completeness proof.

## What changes when the anchor is omitted

In the two-marker elliptic construction above, set the new row offsets to \((0,8,9)\), the column offsets to \((0,28,31)\), and the new scale to \(M/4\). Then offsets 0, 36 and 40 give the exact smallest root \(a\), center \(x\) and far corner \(y\) from that construction. Choose the same local elliptic subgroups with \(4\cdot40!\mid M\). The nine offsets are distinct and in \([0,40]\), so the coprimality argument applies with \(40!\) and the model still has \(C_*=W=1\). All three distinguished roots are now exact, \(Z\) is unbounded, and the center ratio is \(9/10\).

Here every ratio of two value differences at fixed cells depends only on the offsets. Its reduced numerator and denominator have absolute value at most 40. Thus even a choice among nine cards of that form leaves all candidate ratios in fixed finite lists in this partial model, with the largest exact root growing. Since \(M/a^3\) stays in a fixed positive interval, \(Z/a=(1+10M/a^3)^{1/3}\) stays bounded above and below by positive constants. All nine model roots are comparable with \(Z\), so no pivot anchor is \(o(Z)\). A finite ratio menu already holds in this model while the common scale is unbounded. The remaining six cells have local cube roots at any prescribed finite set of places. To transfer an anchor-free ratio menu to all full grids would require a further global constraint from their simultaneous rational cubeness.

[Lean](../lean/WholeSquareAxialXiaoNinth.lean) checks the finite menu reduction, the Legendre cutoff, the cubical cutoff, the half-key exclusion with moving anchor, and the complete fixed-anchor half-key certificate. The elliptic argument, genus calculation, application of Faltings and general effective Thue theory are used in the written argument. Bennett uniqueness and finiteness of the three-marker set remain explicit premises in the fixed-profile results. [Pinned kernel audit](../evidence/WholeSquareAxialXiaoNinth.kernel.log)
