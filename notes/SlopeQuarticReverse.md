# Reverse slope fibers and bounded slope denominators

Let \(q_i=(g_{i1}-g_{i0})/(g_{i2}-g_{i0})\) be the ordinary root slopes on a sorted axis and let \(k=K/H\) be its common ratio of outer and first cube gaps. In a positive full grid the \(q_i\) are distinct, since a positive row is unique at fixed \(H,K,q_i\). A fixed bound on the reduced denominators of all three \(q_i\) on one axis gives unconditional finiteness of primitive grids. In fact a fixed bound on **any two** ordinary slopes on one axis suffices by keeping the common cube class. The axis and two rows or columns may vary between grids. Both conclusions use Faltings and are ineffective. [Positive lift uniqueness](../lean/RowSlopePositive.lean) · [Full-grid finite-menu deductions](../lean/SlopeQuarticReverseFiniteness.lean) · [Two-slope reduction](../lean/SlopeQuarticReversePair.lean)

## The quadratic branch places

For a fixed \(0<q<1\), put \(N(q)=q^2-q+1\), \(A(q)=2-3q+2q^2\), and use
\[
D_q(k)=12kq(1-q)^2-3(1-kq^2)^2.
\]
The two branch places are
\[
k_\pm(q)=\frac{A(q)\pm2(1-q)\sqrt{N(q)}}{q^3}.
\]
The product of these two roots is \(q^{-4}\). There is no branch at infinity. Since \(D_q(1)<0\) while \(D_q(1/q)>0\) and \(D_q(1/q^3)>0\), its negative leading coefficient gives
\[
1<k_-(q)<1/q<1/q^3<k_+(q).
\]
The inequality \(1/q<k<1/q^3\) is necessary for the positive row. The displayed branch places are both rational exactly when \(N(q)\) is a square. All such slopes are parametrized by
\[
q=\frac{1-2a}{1-a^2},\qquad \sqrt{N(q)}=1-aq,\qquad 0<a<1/2.
\]
Indeed \(a=(1-\sqrt{N(q)})/q\), with \(1-q<\sqrt{N(q)}<1\) and \(a=(1-q)/(1+\sqrt{N(q)})<1/2\). The corresponding branch places simplify to \((1-a)^3(1+a)/(1-2a)\) and \((1-a)(1+a)^3/(1-2a)^3\). [Discriminant and conic identity](../lean/SlopeQuarticReverseBranches.lean)

For fixed \(k>1\), the identity
\[
D_q(k)=3\big((k-1)-k(1-q)^4-k(k-1)q^4\big)
\]
makes it strictly concave as a function of \(q\). At \(q=1/k\) it is strictly positive. A root on the lower \(k\)-branch is to the left of \(1/k\) in the \(q\)-coordinate, while one on the upper branch is to its right. Strict concavity permits at most one zero on either side of this positive anchor. Consequently a common branch root for \(q<r\) can only be \(k_-(q)=k_+(r)\). Such a collision requires \(1/q>1/r^3\), so the slopes cannot occur at a single positive \(k\). This handles every square case as well. If a collision is tested with arbitrary distinct rational slopes, its only candidate is the rational value
\[
k=\frac{2(qA(q)-rA(r))}{q^4-r^4}.
\]
The equality \(D_q(k)=0\) at that candidate is an exact test, since subtracting the two quadratic equations gives the formula and the candidate then makes the difference zero. Each of the two norms must be a rational square. There is no assertion that every algebraically compatible collision candidate occurs. [Strict concavity and collision certificates](../lean/SlopeQuarticReverseBranches.lean)

Among three distinct slopes there is no triple overlap. Every lower branch and every upper branch occurs at most once as such. Outside the positive common-window locus there can be at most two pair overlaps, and two would join consecutive slopes in increasing order. The three quadratic characters remain independent even in these cases. As edges joining their branch places they form disjoint paths. Every nonempty subset of such edges has an endpoint of odd incidence. The smooth degree-eight multiquadratic cover has genus \(5,3,1\) for zero, one or two overlaps respectively, since each distinct branch place has inertia two. A squarefree product model in the common window has degree six, so
\[
W^2=D_{q_0}(k)D_{q_1}(k)D_{q_2}(k)
\]
already gives a genus-two quotient. For fixed slopes this curve has finitely many rational \(k\) by Faltings. At fixed \(k\) the positive ordinates are unique. Their first gaps determine the relative widths by the unique positive cube roots of the gap ratios. Projective normalization is injective on primitive integral grids. No fixed row or prescribed \(H\) is needed. [Product square and normalization](../lean/SlopeQuarticReverseFiniteness.lean) · [Riemann–Hurwitz](https://stacks.math.columbia.edu/tag/0C1B) · [Faltings](https://doi.org/10.1007/BF01388432)

## The cube lift on two slopes

The compatibility condition for \(q<r\) is \(r^3<q\), so the common interval is \(1/q<k<1/r^3\). Let \(E\) be the normalization of the biquadratic curve \(y_q^2=D_q(k),\,y_r^2=D_r(k)\). The four branch places are distinct by the preceding argument. Riemann–Hurwitz makes \(E\) geometrically connected of genus one. Write
\[
U_q(k)=1+2(k-1)q-kq^2,\qquad
F_q(k,y_q)=\frac{q(1-q)(U_q+y_q)}{2(kq-1)^2}.
\]
The old first-gap formula identifies \(F_q\) with the cube gap of a row normalized to width one. The identity
\[
(U_q+y_q)(U_q-y_q)=4(kq-1)^2N(q)
\]
shows that the only finite zero or pole on the conic \(y_q^2=D_q\) can be above \(k=1/q\). There \(U_q=3(1-q)\) and \(y_q=\pm3(1-q)\). There is a double pole at the plus lift. At the minus lift the numerator has an exact double zero, so the gap extends as a unit. At each of the two points at infinity of the conic, \(F_q\) has a simple zero. The leading coefficients of \(U_q\) and \(y_q\) cannot cancel, since the former is \(2q-q^2\) and the latter squares to \(-3q^4\). These identities apply when \(N(q)\) is a square as well. [Gap identity](../lean/SlopeQuarticFibers.lean) · [Pole and infinity certificates](../lean/SlopeQuarticReversePair.lean)

The actual common-scale condition for two rows is
\[
z^3=F_q/F_r
\]
with \(z\) the positive ratio of their widths. Thus a full grid gives a rational point on the cyclic cubic cover of \(E\) defined by this equation, with its positive branch and interval restrictions. At infinity both gaps have a simple zero and \(E\) is unramified there, so their ratio has order zero. The finite ramification is exactly as follows.

- At \(k=1/q\) the other quadratic is unramified, since this value is in the positive \(r\)-window. The two points over the plus lift of \(q\) have order \(-2\) for \(F_q/F_r\).
- At \(k=1/r\) the plus lift of \(r\) gives two points of order \(2\) if \(D_q(1/r)\ne0\), or one point of order \(4\) if \(D_q(1/r)=0\). The last equality occurs exactly when \(k_-(q)=1/r\), and it requires \(N(q)\) to be square. For example \(q=19/280,\ r=6859/28000\) has \(r^3<q\) and \(D_q(1/r)=0\). This is a geometric exception for the pair of slope parameters.

At least two valuations are prime to three, so the cover is geometrically connected. The exact genus is five in the first case at \(1/r\) and four in the second. Faltings therefore bounds the set of rational \(k\) for each pair in both cases. This uses the common cube class, which rules out treating the genus-one biquadratic curve alone as a finiteness theorem. For all three slopes the cube lifts are \(z_i^3=F_{q_0}/F_{q_i}\) for \(i=1,2\). On the positive chart they are necessary and sufficient for one common width scale. Cases with different square signs outside that chart do not add positive rows. The third slope can remain unspecified in the finiteness argument. [Pair extraction and positivity](../lean/SlopeQuarticReversePair.lean) · [Tame ramification formula](https://stacks.math.columbia.edu/tag/0EXT)

After fixing \(k\) and the slope of any specified positive row, its three roots up to a common scalar are fixed. Normalize by its first root and write its roots as \(1,b,c\). Each other row is a shift of \(1,b^3,c^3\); the shifts are among the rational points of a fixed genus-two cyclic cubic and are finite by Faltings. This applies when the marked row is in the middle or at the far end, since the shift coordinate allows negative values. Bounded reduced denominators give a finite set of slopes because \(0<q<1\). There are three pairs of indices per axis and two axes. This proves the asserted finiteness of primitive grids, with no bound on the third slope. [Fixed arbitrary row via the transposed column key](../lean/WholeSquareTwistCouplingBounds.lean) · [Pair finiteness reduction](../lean/SlopeQuarticReversePair.lean)

## Consequence for an effective bound

For \(q_i=m_i/n_i\) in lowest terms, \(n_i=(g_{i2}-g_{i0})/\gcd(g_{i1}-g_{i0},g_{i2}-g_{i0})\). Thus the remaining all-family question can be stated as a uniform lower bound for the step gcd relative to the width on two of the three parallel lines of some axis. Equivalently, take the median of the three slope denominators on each axis and then the smaller of the two medians. A global bound for this number is equivalent to finiteness of primitive grids, since a finite family trivially bounds every denominator. The real window gives \(k<B^3\) if one relevant slope has \(n_i\le B\). It does not bound the reduced denominator of \(k\).

The known nonsplit valuation theorem supplies part of the denominator bound. The nonsplit part of \(\operatorname{den}(k)=\operatorname{num}(1/k)\) divides the gcd of the cubes of any two corresponding slope numerators. In particular it is at most \(B^3\) for two slopes of height at most \(B\). The unbounded part in this argument is supported at primes \(p\equiv1\bmod3\). [Nonsplit valuation theorem](../lean/SlopeNonsplitDenominators.lean) · [Two-numerator divisor](../lean/SlopeQuarticReverseSplitPole.lean)

There is a local obstruction to bounding that split part by the two or three reverse equations alone. Fix a positive compatible list of rational slopes, a primitive cube root of unity \(\zeta\), and put \(P_q(u)=(u+q)^3-u^3\). For \(\ell=1/k\) every row parameter satisfies \(P_q(u)=\ell P_1(u)\). At \(\ell=0\) the point \(u=q/(\zeta-1)\) is a simple root, and
\[
P_1\big(q/(\zeta-1)\big)=(1-q)(1+\zeta^2q)\ne0.
\]
There are infinitely many rational primes splitting completely in the number field obtained by adjoining \(\zeta\) and a cube root of each of these nonzero constants. At such a prime outside the finitely many bad reductions, Hensel lifts all the simple roots at every \(\ell\) of positive \(p\)-adic valuation. The numbers \(P_q(u)/\ell=P_1(u)\) are units whose residues are cubes. Their ratios are cubes in \(\mathbf Q_p\), so the rows have a common cube scale there to all orders. Any \(v_p(\ell)>0\) can be combined with a rational \(\ell\) in the real compatible interval by weak approximation. This is a local statement about the reverse equations and common scales. It does not bound the denominator at the rational points of the fixed positive-genus curves. [Pole identities](../lean/SlopeQuarticReverseSplitPole.lean)

There is an elementary numerical bound once the reduced height of \(k\) and **all three** slope denominators are available. Let \(k=K_0/L_0\) in lowest terms and \(M=\max(K_0,L_0)\), and let \(u\) be a row's starting root divided by its width. Then \(u>0\) satisfies
\[
3n^2(K_0 m-L_0 n)u^2+3n(K_0 m^2-L_0 n^2)u=L_0n^3-K_0m^3.
\]
The leading coefficient and right side are positive in the physical window. For \(u=a/b\) in lowest terms the rational root theorem gives \(a\le M n^3,\ b\le3M n^3\). The integer row proportional to \((na,na+mb,n(a+b))\) consequently has primitive height at most \(4M n^4\). The product of the three primitive parallel-row heights bounds the largest grid root by the existing content theorem, so \(Z\le64M^3B^{12}\) on this subclass. This explicit conversion does not make the finite rational-point menus from Faltings effective. [Clearing the quadratic](../lean/SlopeQuarticReversePair.lean) · [Primitive row content bound](../lean/WholeSquareOneLineGlobalHeight.lean)

Lean checks the branch algebra, the real no-collision result, the finite-menu deductions with explicit rational-point hypotheses, the square and common-scale tests, and the initial identities at the split pole. The genus calculations, both uses of Faltings, and the use of Chebotarev, Hensel and weak approximation at the split pole are external. [Pinned source hashes and kernel output](../evidence/SlopeQuarticReverse.kernel.log)
