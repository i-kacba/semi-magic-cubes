# Six shifted bands and the rational locus of the cubic class 3

For rational \(r,s,x,y,z\), the complete solution of
\[
  r^3+2=3x^3,\qquad s^3+2=3y^3,\qquad (rs)^3+2=3z^3
\]
is
\[
       (r,s,x,y,z)=(1,t,1,u,u)\quad\text{or}\quad(t,1,u,1,u),
       \qquad t^3+2=3u^3 .
\]
An explicit integer-index parametrization of this remaining elliptic curve is given below. In particular **every one of the six bands of a positive distinct full grid has at least two independent shifted cubic classes**. There is also an obstruction to bounding their support. Given a finite prime set \(S\) and an integer \(k\), there are positive distinct additive arrays with eight rational cube entries and with at least \(k\) primes outside \(S\) in the combined support of **each** band. The six supports can be pairwise different. The ninth entry can be required to be a local cube at every place in an arbitrary prescribed finite set, and to fail to be a rational cube. Whether the exact ninth cube forces a common bound for some band remains open. [Earlier support criterion](WholeSquareParityRectangleShift.md) · [Lean](../lean/WholeSquareSixShiftBands.lean) · [Kernel replay](../evidence/WholeSquareSixShiftBands.kernel.log) · [Exact PARI replay](../evidence/WholeSquareSixShiftBands.gp)

## Four rectangles meet all six bands

Use the following array of cube values, with \(t,t+999,h,h+728\) cubes:
\[
 \begin{pmatrix}1&729&t\\1000&1728&t+999\\ h&h+728&t+h-1\end{pmatrix}.
\]
The two arms vary independently on \(V^3-U^3=C\), for \(C=999,728\) respectively. With \(a\) one of the two fixed starts on the same arm, the sorted shifted cubed ratio is
\[
        f_a(t)=2+\frac{a(t+C)}{(a+C)t}
              =\frac{(3a+2C)t+aC}{(a+C)t}.
\]
Use \(a=1,729\) for the \(999\)-arm and \(a=1,1000\) for the \(728\)-arm (using \(h\) in the latter). Each of the four rectangles consists entirely of rational cubes. In the table indexed by row pairs and column pairs, in the order \(01,02,12\), their positions are \((01,02),(01,12),(02,01),(12,01)\). Every row and column of this table contains at least one of these positions. Thus their genuine shifted root ratios suffice to give lower bounds for the combined supports of all six bands, including the bands through the missing corner.

The map \(t=U^3\) from the geometric gap cubic to the projective line has degree nine. Its branch values are \(0,-C,\infty\), as is also seen by adjoining the two independent radicals \(U^3=t,V^3=t+C\). The single zero \(t=-aC/(3a+2C)\) of \(f_a\) lies strictly between \(-C\) and 0, and has nine simple preimages. The pole orders above \(t=0\) are three. Hence each projective normalization \(d w^3=f_a\), \(d\ne0\), is geometrically connected of genus 10. For any finite prime set \(S\), the classes with cubic support contained in \(S\) have finitely many cubefree representatives. Faltings gives only finitely many points of the arm at which any one of its two shifts has support contained in \(S\). [Faltings](https://doi.org/10.1007/BF01388432)

Each arm has positive rank. The map \(X=12C/(V-U),Y=36C(V+U)/(V-U)\) gives \(Y^2=X^3-432C^2\). Starting at \(U=1,V=9\) or \(10\), the doubled abscissae are \(19929/25\) and \(121212/121\), respectively. Nagell–Lutz gives infinite order in both cases. The nonsingular real cubic is connected, since its Weierstrass polynomial has a single real zero. Every nonzero multiple of either infinite-order generator therefore has dense multiples in the real group. One may impose any open interval of sufficiently large positive starts, and any finitely many \(p\)-adic neighborhoods of a previously chosen rational point. Indeed shrinking the latter to translates of open subgroups still leaves the translate of the multiples of some \(N G\), since the local elliptic groups are compact. [Elliptic curve groups and torsion](https://doi.org/10.1007/978-0-387-09494-6)

Start both arms \(p\)-adically near their \(U=1\) points at any prescribed finite set of primes. Then \(t+h-1\) is near 1 there and is a local cube, also at 3 since the local cubes form an open subgroup. On each arm keep any specified existing nonzero valuation digits of both shifts by retaining sufficiently small neighborhoods. Enlarge \(S\) by both current supports. Away from the finite union of the two Faltings exceptional sets, each shift now acquires a prime outside the enlarged set. Iteration gives at least \(k\) retained primes outside the original \(S\) for each of the four shifts. The real open starts may be chosen so that all nine positive entries are pairwise distinct and correctly ordered, for example by taking \(t>2000\) and subsequently \(h>t+2000\). For fixed such \(t\), the ninth-cube cover of the second arm has nine simple zeros above \(h=1-t\), away from \(0,-728,\infty\). It again has genus 10, so one can avoid its finite rational image in choosing the last arm point. A common cube scale clears denominators. This gives an eight-cell obstruction even to bounding the **number** of primes on the best band. It leaves the global ninth-root equation \(w^3=t+h-1\) as an essential additional condition.

The supports of the six bands can in fact be made **pairwise different**. Put \(\tau_a=-aC/(3a+2C)\). Outside the primes of the nonzero constants \(2aC(a+C)(3a+2C)\), a prime in the cubic support of \(f_a(t)\) must have \(t\equiv\tau_a\bmod p\). Indeed if \(v_p(t)>0\) the shift has valuation \(-v_p(t)\equiv0\bmod3\) because \(t\) is a cube, and if \(v_p(t)<0\) the shift is a unit. The ordinary numerators for two starts have resultant \(2C^2(b-a)\) up to sign. More precisely, evaluate the entire nine-position table at each of
\[
  (t,h)=(\tau_1,1),(\tau_{729},1)\quad(C=999),\qquad
  (t,h)=(1,\tau_1),(1,\tau_{1000})\quad(C=728).
\]
In each table all cells are nonzero and the indicated shift is the sole zero. These four evaluations are checked over \(\mathbb Q\). For the second-arm specializations with variable \(t\), the nonzero evaluations at \(t=1\) guarantee the same nonvanishings outside finitely many rational \(t\).

Exclude the finitely many primes of the four nonzero specialization data and the constants above. Choose the first arm outside the finite set of exceptional \(t\), with \(k\) fresh primes on each of its two shifts. Take the second arm \(p\)-adically near \(h=1\) at all these primes. Each such prime then divides exactly its chosen shift modulo cubes among the nine. For this fixed \(t\), enlarge the excluded prime set again to include the prime divisors of the nonzero cells and nontarget shifts at both \((t,\tau_a)\) for \(C=728\), including their denominators. Now choose \(k\) fresh primes on each second-arm shift, preserving the previous neighborhoods. Each of these primes is likewise private among all nine positions. The four target positions meet the six bands in six distinct subsets of the four positions. For \(k\ge1\) a private prime distinguishes every pair of band supports. All these conditions coexist with the prescribed local ninth cubes and the failure of the global ninth cube above. [Four specialization tables and incidence check](../lean/WholeSquareSixShiftBands.lean)

## Parametrization of one shift

Write \(E:Y^2=X^3+9\), \(B=(3,6)\), \(T=(0,3)\), and let \(O\) be the identity. To a rational shift attach \(P=(3rx,3(r^3+1))\). The value \(r=0\) would make \(x^3=2/3\), impossible at 2. At an ordinary point put \(F(P)=(Y-3)/3\), so \(r^3=F(P)\). We show that the full set of single shifts is parametrized once each by
\[
 n\in\mathbb Z,\quad n\equiv1\pmod3,\quad (X_n,Y_n)=nB,\quad
 t=\sqrt[3]{(Y_n-3)/3},\quad u=X_n/(3t).
\]
The radical is rational. The curve identity gives \(u^3=(t^3+2)/3\).

For completeness, use the standard rational 3-isogeny from \(E\) with kernel \(\langle T\rangle\) to \(E':Y^2=X^3-243\), and its dual. The flex descent on \(E\) sends \(P\) to \([Y-3]\), \(T\) to \([1/6]\) and \(O\) to \(1\). Its kernel is the rational image of the dual isogeny. At \(P=(A/D^2,V/D^3)\) in lowest terms the factors \(V\pm3D^3\) have product \(A^3\) and no common prime outside 6. Thus the image is contained in the span of \([2],[3]\); the classes of \(B,T\) generate it. On \(E'\) use the conjugate flex descent in \(\mathbb Z[\zeta_3]\). For an affine rational point the factors \(V\pm9\sqrt{-3}D^3\) have product \(A^3\). A common prime ideal must lie above 2 or 3. Both primes have a unique ideal above them, fixed by conjugation, so there too the two valuations agree and are multiples of three. The Eisenstein ring is a PID, hence each factor is a cube times a unit. Also \(3\nmid V\). If \(3\mid D\) this follows by coprimality. Otherwise \(3\mid V\) would imply \(3\mid A\), and \(A^3-243D^6\) would have valuation 3 or 5, both odd. Modulo 3 the factor is a nonzero rational residue. In \(\mathbb F_3[\epsilon]/(\epsilon^2)\), with \(\zeta_3=1+\epsilon\), the cube of a unit is a nonzero rational residue. This excludes both nontrivial unit classes. The dual-side descent therefore has trivial image. A lift over the quadratic field descends over \(\mathbb Q\), since the isogeny kernel has order three and the quadratic Galois group has order two. Thus \(E'(\mathbb Q)=\phi E(\mathbb Q)\) and \(|E(\mathbb Q)/3E(\mathbb Q)|=9\). The good reductions at 5 and 7 have 6 and 9 points, respectively, and their torsion bound together with \(T\) gives exactly \(\langle T\rangle\). Mordell–Weil now gives rank one. Independently the exact PARI rank bounds are \([1,1]\). [Explicit 3-isogeny descent, Cohen–Pazuki](https://doi.org/10.4064/aa140-4-6) · [PARI elliptic curves](https://pari.math.u-bordeaux.fr/dochtml/html/Elliptic_curves.html)

Here is a short saturation proof. All logarithms below have base two. Write \(M(X)=\max(|a|,b)\) for \(X=a/b\) in lowest terms. On doubling, the unreduced pair is
\[
       A_2=a^4-72ab^3,\qquad B_2=4b(a^3+9b^3).
\]
Its gcd divides 36. A prime of \(b\) misses \(A_2\). Away from 2 and 3 a common prime would have to divide \(a^3-72b^3\) and \(a^3+9b^3\), hence \(81b^3\). At 2, if \(a\) is even and \(b\) odd the second form has valuation two, while \(a\) odd makes the first odd. At 3, if \(3\mid a\) and \(3\nmid b\) the second form has valuation two, while \(a\) a unit makes the first a unit. The maximum absolute value of these forms lies between \((2/5)M^4\) and \(73M^4\). For the lower bound scale by \(b^4\). At \(X\le-1\) the first form is at least \(X^4\); on \([-1,1]\) the second is at least 32. For \(1\le X\le5\), \(4(X^3+9)\ge(4/5)X^4\). For \(X\ge5\), \(X^4-72X\ge(2/5)X^4\). Consequently telescoping under doubling gives, with \(H\) the canonical height normalized by \(\tfrac12\log M\),
\[
     \left|H(P)-\tfrac12\log M(X(P))\right|
       \le \frac{\log90}{6}<\frac76 .
\]
There is no rational nonidentity 2-torsion. The abscissa of \(4B\) is \(497145/238144\), so \(18<\log M(X(4B))<19\). Using \(H(4B)=16H(B)\) gives \(1/3<H(B)<2/3\). If \(B=mG+jT\) for a generator and \(|m|\ge2\), then \(\log M(X(G))/2<7/6+1/6=4/3\), so \(M\le6\). The possibilities \(X=A/D^2,\ |A|\le6,\ D=1,2,\ |V|\le29,\ V^2=A^3+9D^6\) reduce in lowest terms to \(D=1,\ A=-2,0,3,6\). They give only \(0\) in the free quotient or \(\pm B\), as \(B+T=(-2,-1)\) and \(B-T=(6,-15)\). This proves \(E(\mathbb Q)=\mathbb Z B\oplus\langle T\rangle\). The equality \([Y-3]=[3]\) now enforces \(n\equiv1\bmod3\) and zero torsion translate by the independent 2- and 3-digits of \([3]^n[1/6]^j\). Conversely all these indices give the stated single shifts. [Canonical height and formal group](https://doi.org/10.1007/978-0-387-09494-6)

## Isolating a large index

Put \(h=H(B)\). For an admissible signed index \(n\) write \(N=|n|\). Choose \(j\in\{0,1\}\) so that \(|X(nB-jT)|\le10\). Indeed \(X\ge-\sqrt[3]9\), and if \(X>10\), then \(X(P-T)=6(Y+3)/X^2\) has absolute value below ten by the curve equation. Let \(D(Q)>0\) be the square root of the reduced denominator of the abscissa. Translation by \(T\) preserves the canonical height. Thus
\[
     \log D(nB-jT)\ge N^2h-19/6,\qquad
     \log D(mB-iT)\le m^2h+7/6
\]
for every nonzero \(m\) and every \(i\). In the lower bound we used \(\tfrac12\log10<2\).

For each prime \(p\), write \(E_1(\mathbb Q_p)\) for the formal group at \(O\) of this integral model and \(e_p\) for the order of \(3B\) in \(E(\mathbb Q_p)/E_1(\mathbb Q_p)\). The model is minimal (the discriminant valuations at 2 and 3 are below 12). A prime dividing \(D(nB-jT)\) has \(n\bar B=j\bar T\) in that quotient, whence \(e_p\mid N\). For \(p=2\) the abscissa of \(2B\) has denominator 16, so \(e_2\mid2\). The abscissa of \(3B\) has denominator 441, so \(e_3=1\). At every other prime, \(F\) reduces to a function with divisor \(3(T)-3(O)\), since \((Y-3)(Y+3)=X^3\) and \(2,3\) are units. Thus a prime of \(D(nB-jT)\) with \(e_p=N\ge16\) has \(v_p(F(nB))\ne0\); every smaller admissible \(m\) has \(v_p(F(mB))=0\). A pole or zero for \(m\) would imply \(m\bar B=O\) or \(T\), hence \(e_p\mid m\).

Such a prime exists whenever \(N\ge16\). If all contributing primes had \(e_p<N\), assign each one a prime \(\ell\mid N/e_p\). Here \(\ell\ne3\). Put \(m=n/\ell\) and choose \(j_\ell\) modulo three with \(\ell j_\ell=j\bmod3\). In the local quotient \(3m\bar B=0\) and \(\ell m\bar B=j\bar T\); multiplication by \(\ell\) is invertible on 3-torsion. Therefore \(mB-j_\ell T\in E_1\) and \(\ell\,(mB-j_\ell T)=nB-jT\). The parameter \(-X/Y\) in the formal group has valuation \(v_p D\). Its multiplication series starts with \(\ell z\) and has no quadratic term, because negation sends \(z\) to \(-z\) on this short model. All the remaining integral terms have valuation at least \(3v_p(z)>v_p(z)+v_p(\ell)\), also for \(p=2\). Summing the resulting exact valuations gives
\[
  D(nB-jT)\ \bigm|\ \operatorname{rad}(N)
        \prod_{\ell\mid N,\ \ell\ {\rm prime}}D((n/\ell)B-j_\ell T).
\]
There is just one translate per \(\ell\). Since \(\sum_{\ell\mid N}\ell^{-2}\le1/4+\sum_{d\ge3}1/(d(d-1))=3/4\), the height bounds give
\[
  N^2h-19/6\le \log N+\tfrac34N^2h+\tfrac76\omega(N).
\]
For \(N\ge16\), \(\omega(N)\le\log N\le N/2\), whereas \(h>1/3\) would give \(N^2<38+13N\), impossible. This proves the claimed isolating-prime property without an ineffective primitive-divisor bound.

Choose an index of maximal absolute value in \(F(aB)F(bB)=F(cB)\). A given absolute value has only one admissible sign, since all three indices are \(1\bmod3\). If \(a=c\) or \(b=c\), the other reading is 1. Otherwise an isolating prime for the maximal index contributes a nonzero valuation on just one side, with possible multiplicity two if \(a=b\). Consequently every nonboundary triple has maximal absolute index at most 15.

The ten remaining signed indices and the reductions of their cube readings \(F\) are
\[
\begin{array}{c|rrrrrrrrrr}
 n&-14&-11&-8&-5&-2&1&4&7&10&13\\
 F(nB)\bmod173&145&147&20&110&44&1&90&130&150&148 .
\end{array}
\]
All denominators are units. No product of two entries different from 1 belongs to this row modulo 173. The kernel checks the homogeneous chord recurrence over the integers and its reductions, all ten denominators and all residue products. PARI independently compares all \(10^3\) triples over \(\mathbb Q\). The only surviving families have \(r=1\) or \(s=1\), and all their points do satisfy the three equations.

Finally the actual sorted ratios on any band of a full grid are \(r,s,rs\) with \(0<r,s<1\). The rational classification excludes the common class \([3]\). The earlier cyclic-band result then excludes equal supports and every span of dimension at most one, on both axes. For full primitive grids the earlier finite-menu argument gives a precise equivalence. There is a common bound for the largest prime on some band of every grid if and only if there are finitely many grids. A bounded largest prime puts all three cubefree representatives on that band in a finite list, and a finite family supplies only finitely many primes. A bound for the number of primes alone would still allow their values to vary. The eight-cell construction escapes both kinds of bound simultaneously. [Earlier cyclic-band deduction](WholeSquareParityRectangleShift.md#an-actual-class-menu-on-a-band-with-one-cubic-generator)

## Scope of the checks

The eight-cell construction uses the arm-growth input established in the written argument. For the rational classification, the kernel checks a concrete instance of `OrbitArithmetic` using the 3-isogeny descent, the height comparison and prime multiplication in the local parameter at infinity. It proves the large-index cutoff and excludes the bounded nonboundary triples. On a full grid, `full_grid` supplies two independent classes on each of the six bands together with the divisibility constraints on all nine shared rectangle classes. The PARI replay independently checks the curve, its rank and torsion, and all bounded triples over the rationals. [Arithmetic and current kernel audit](WholeSquareSixShiftArithmetic.md) · [Full-grid theorem](../lean/WholeSquareSixShiftClassification.lean) · [PARI output](../evidence/WholeSquareSixShiftBands.pari.log)

The Lean 4.33.1 source has SHA-256 `0ebb66e81392304a42dd77aafbd71a5e004d1c1994fe3297b12ccceb05aaf4fe`. The kernel log records all 44 declarations and both dependency revisions. Replay the independent rational check in the original environment with `nice -n 10 bin/slot env/bin/gp -fq src/WholeSquareSixShiftBands.gp </dev/null`.
