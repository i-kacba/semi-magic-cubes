# Dilation of the missing-corner phase

Fix the southeast hole in sorted additive tables. On the primitive
eight-mark shell \(H\le h_8<2H\), write \(S_H\) for the actual positive,
distinct candidates, \(M_H=|S_H|\), \(m_s\) for the missing value, and
\(\alpha_s=m_s^{1/3}\). Here \(H\le \alpha_s<3H\). The existing
eight-root estimate gives \(M_H\ll_\eta H^{4/3+\eta}\). Throughout, the
sums range over primitive candidates and retain their multiplicities.
A dilation \(k\) has value \(k^3m_s\) and phase \(k\alpha_s\). It is a
cube exactly when \(m_s\) is a cube, since a rational cube root of an
integer is an integer. A common dilation range \(1\le k\le L\) requires
a labelled height cap at least \(2HL\), if a cap is imposed. If all
dilations below a cap \(B\) are used, each length is
\(\lfloor B/h_8(s)\rfloor\). The following fixed-\(L\) bounds do not
multiply the count of primitive objects by that length.
[Primitive normalization](WholeSquareRarityScaleCount.md) · [Candidate count and phase](WholeSquareRarityFreeAnchors.md)

## Two different moments

Use \(e(x)=\exp(2\pi i x)\), with \(J,L\ge1\) integers. Averaging the
already squared, normalized row scores gives
\[
  U_{J,L}(\alpha)=\frac{1}{LJ^2}
       \sum_{k=1}^L \left|\sum_{j=1}^J e(jk\alpha)\right|^2.
\]
It credits an integral phase by one. Every individual row has \(J\)
diagonal terms, so its aggregate normalized diagonal is exactly \(1/J\),
independent of \(L\). This stays true with a different positive \(L\)
for each candidate. At \(J\asymp H\), it cannot produce a power saving
from the diagonal on a population of size \(H^{4/3+\eta}\). Even the
fixed Euler family with linear cumulative primitive growth gives
\(\gg H\) candidates on arbitrarily large dyadic shells, so the diagonal
on those shells need not tend to zero. This last assertion follows by
summing a hypothetical \(o(2^j)\) shell estimate.

Coherent summation before squaring gives instead
\[
  V_{J,L}(\alpha)=\left|\frac{1}{N}\sum_{j=1}^J\sum_{k=1}^L
                                e(jk\alpha)\right|^2,\qquad N=JL .
\]
Let \(c_b=\#\{(j,k):jk=b\}\) in the indicated ranges. This is a
frequency polynomial with amplitudes \(c_b/N\) and frequencies at most
\(N\). Its exact diagonal is \(D_{J,L}/N^2\), where
\[
 \begin{split}
 D_{J,L}&=\sum_{b\le N} c_b^2\\
 &= JL+2\sum_{r=2}^{\min(J,L)}
      \varphi(r)\lfloor J/r\rfloor\lfloor L/r\rfloor .
 \end{split}
\]
Indeed \(jk=j'k'\) gives \(j=gu,\ j'=gv,\ k=tv,\ k'=tu\) with
\(\gcd(u,v)=1\). This parametrization is unique. For \(r=\max(u,v)>1\)
there are \(2\varphi(r)\) ordered choices, and the two scale lengths
are \(\lfloor J/r\rfloor,\lfloor L/r\rfloor\). The equal choice
\(u=v=1\) contributes \(JL\). In particular
\[
 D_{J,L}=\frac{12}{\pi^2}JL\log(\min(J,L))+O(JL).
\]
To see the uniform error, replace both floors by their arguments at
total cost \(O((J+L)\min(J,L)+\min(J,L)^2)=O(JL)\).
The identity \(\varphi(r)/r=\sum_{d\mid r}\mu(d)/d\), followed by the
harmonic sum and absolute convergence of \(\sum d^{-2}\log(2d)\),
gives \(\sum_{r\le R}\varphi(r)/r^2=(6/\pi^2)\log R+O(1)\).

The larger span \(N\) can remove the diagonal if \(N\) exceeds the
candidate exponent \(H^{4/3}\) by a power. It is also the span already
available to a single consecutive-frequency test. Among nonnegative
trigonometric polynomials of degree at most \(N\) and value one at zero,
the mean is at least \(1/(N+1)\): average over \(0,1/(N+1),\ldots,N/(N+1)\).
The discrete mean equals the constant coefficient and includes the
unit value at zero. The consecutive-frequency Fejér test of length
\(N+1\) attains this bound. Product frequencies lose a logarithm
in their normalized diagonal when both sides grow.

For \(T_H(t)=\sum_{s\in S_H}e(t\alpha_s)\), put
\[
 \mathcal C_{H,J,L}=
     \left[\operatorname{Re}\sum_{b\ne b'}c_b c_{b'}T_H(b-b')\right]_+ .
\]
The number \(P_H\) of primitive completions in this shell then satisfies
\[
 P_H\le \frac{M_HD_{J,L}+\mathcal C_{H,J,L}}{N^2}.
\]
At \(J=L=\lceil H^{3/4}\rceil\) the diagonal is
\(O_\eta(H^{-1/6+\eta}\log H)\). Thus a uniform
\(\mathcal C_{H,J,L}=o(N^2)\) suffices for eventual emptiness, or more
precisely \(\mathcal C_{H,J,L}<N^2-M_HD_{J,L}\) in every sufficiently
large shell. The logarithm in \(D_{J,L}\) describes coincident
frequencies. Cancellation against the distribution of true primitive
phases is a further input.
[Consecutive-frequency estimate](WholeSquareRarityFreeAnchors.md) · [Additive and split-prime sieve comparisons](WholeSquareRarityCount.md)

## Collisions between labelled orbits

Write \(m_s=\kappa t^3\) with cube-free \(\kappa\), and set
\(W_H(\kappa,t)=|\{s:m_s=\kappa t^3\}|\). For noncube values a phase
collision modulo one is equivalent to equality of the two dilated
cube values. For a direct proof, if real \(x,y\) satisfy \(x^3=m\),
\(y^3=n\) in \(\mathbb Q\) and \(x-y=d\in\mathbb Q^\times\), put
\(c=(m-n-d^3)/(3d)\). Then \(y^2+dy=c\) and
\[
 (c+d^2)y=n+dc .
\]
If the coefficient vanished, \(y^2+dy+d^2=0\) would contradict its
negative discriminant. Thus \(y\) would be rational. Apply this with
\(x=k\alpha_s,\ y=k'\alpha_{s'}\).

Consequently the ordered exact collision energy of the noncube
labelled dilations has the exact formula
\[
 E_H(L)=\sum_{\kappa>1}\sum_{t,t'} W_H(\kappa,t)W_H(\kappa,t')
    \left\lfloor\frac{L\gcd(t,t')}{\max(t,t')}\right\rfloor .
\]
The factor counts pairs \(k,k'\le L\) with \(kt=k't'\). Keeping only
\(t=t'\) gives \(L\sum_{\kappa>1,t}W_H(\kappa,t)^2\); coincident
primitive values keep their multiplicity under dilation. Also, for
every \(\eta>0\),
\[
 E_H(L)\ll_\eta LH^\eta\sum_{\kappa>1,t}W_H(\kappa,t)^2 ,
\]
uniformly even in \(L\). Indeed \(t,t'<3H\), and the row sum of
\(\gcd(t,t')/\max(t,t')\) is \(O(\tau(t)(1+\log(3H)))\). For \(t'\le t\),
use \(\gcd(t,t')=\sum_{d\mid t,\,d\mid t'}\varphi(d)\) and count multiples
of \(d\) up to \(t\), divided by \(t\). For \(t'\ge t\), use the same
identity and the harmonic sum over multiples, divided by \(t'\).
The symmetric row bound and \(2ab\le a^2+b^2\) give the asserted estimate.
Integral phases all coincide with zero and are excluded from this
energy. Approximate collisions and rational resonances still matter.

## A rational resonance in a controlled integer model

At a reduced rational phase \(a/q\) with \(q\mid J\), the inner row sum
is \(J\) for \(q\mid k\) and zero otherwise. Hence
\[
 U_{J,L}(a/q)=\lfloor L/q\rfloor/L,\qquad
 V_{J,L}(a/q)=(\lfloor L/q\rfloor/L)^2 .
\]
This effect persists for irrational phases of actual integer *values*.
For \(H\le n<2H\) take as a controlled model
\(m_n=\lfloor(n+1/2)^3\rfloor\).
Each lies strictly between consecutive cubes and
\(\left|m_n^{1/3}-(n+1/2)\right|\le 1/(3H^2)\), by cube factorization.
For even \(J,L\) with \(JL=o(H^2)\), their coherent amplitudes differ
from \(1/2\) by \(o(1)\) uniformly, using
\(|e(x)-e(y)|\le2\pi|x-y|\). The same perturbation in each row gives
\(U_{J,L}(m_n^{1/3})=1/2+o(1)\). Their phases remain bounded away from
integers. A consecutive-frequency normalized score of length \(N=JL\)
is \(O(N^{-2})\) there, by the geometric-sum formula. This model has
\(M_H=H\), distinct phases and no cube value, yet the coherent score
sum is \(\gg H\) and, when \(N\) tends to infinity,
\(\mathcal C_{H,J,L}\gg HN^2\). It shows why bounds on cardinality and
exact multiplicities cannot control the coherent discrepancy. The
model supplies integer values in the relevant range. The arithmetic
question is whether and how often the same resonances occur on
actual eight-mark scaffolds.

## An unconditional minor-arc bound and the remaining real test

There is a direct estimate on the actual phases that separates the
small rational denominators. For any phase \(\alpha\) take a reduced
approximant \(p/q\) with \(1\le q\le 2J\) and
\(\theta=\alpha-p/q\), \(|\theta|\le 1/(2qJ)\), by Dirichlet's theorem.
Set
\[
 F(T)=\int_0^1\min\{1,(2Tu)^{-1}\}\,du
     =\begin{cases}
       1,&0\le T\le 1/2,\\
       (1+\log(2T))/(2T),& T>1/2 .
       \end{cases}
\]
For \(T=0\) the integrand is understood to be one. Uniformly in
\(J,L\) and this approximation,
\[
 \sqrt{V_{J,L}(\alpha)}
      \le \frac{F(JL|\theta|)}{q} + \frac{6(1+\log(2J))}{L}. \tag{1}
\]
To prove this, sum first in \(k\), using
\(\left|\sum_{k=1}^L e(kt)\right|\le
  \min(L,1/(2\|t\|))\).
For \(q\nmid j\), if \(r_j\ge1\) is the distance of \(jp\bmod q\)
from zero in integer units, then \(\|j\alpha\|\ge(r_j-1/2)/q\).
Each residue occurs at most \(J/q+1\) times. Summing \(q/r_j\) gives
at most \(2(J+q)(1+\log q)\), which after division by \(JL\) is
bounded by the error in (1). For \(j=q\ell\), \(\|j\alpha\|=|q\ell\theta|\).
The right Riemann sum for the decreasing integrand defining \(F\),
with mesh \(q/J\) and last point at most one, bounds the normalized
contribution by \(F(JL|\theta|)/q\). If \(q>J\) this part is empty.

Use \(J=L=\lceil H^{3/4}\rceil\) and choose an admissible approximant
for each actual primitive scaffold. One may minimize the first term
of (1) among the admissible choices. For \(R=H^{7/10}\) define
\[
 \mathcal A_H=\sum_{\substack{s\in S_H\\ q_s\le R}}
       \frac{F(J^2|\alpha_s-p_s/q_s|)^2}{q_s^2}.
\]
Minkowski's inequality in this finite sum gives the concrete upper
bound
\[
 P_H\le\left(
       \sqrt{\mathcal A_H}+\frac{\sqrt{M_H}}{R}
          +\frac{6\sqrt{M_H}(1+\log(2J))}{J}\right)^2. \tag{2}
\]
The contribution of \(q_s>R\) to the coherent score sum alone is
\(O_\eta(H^{-1/15+\eta}+H^{-1/6+\eta}\log^2 H)\).
This is unconditional and uniform across the entire population of
varying rectangles. More generally, for \(J=L=\lceil H^\gamma\rceil\)
and \(R=H^\rho\), \(2/3<\rho\le\gamma<1\), the two terms are
\(O_\eta(H^{4/3-2\rho+\eta}+H^{4/3-2\gamma+\eta}\log^2 H)\).
In either six-small cusp a cap \(T\) on the six
roots gives \(M_{H,T}\ll_\eta T^{4/3+\eta}\). The same argument there
permits replacing \(R\) by \(T^{2/3}H^\delta\) for any fixed
\(0<\delta<1/12\), with a remainder tending uniformly to zero.

A uniform \(\limsup_{H\to\infty}\mathcal A_H<1\) for dyadic primitive
shells would therefore give a height cutoff. This is a weighted,
integer-testable rational-approximation condition. For positive
integers \(p,q\) with \(1\le q\le 2J\) and \(\gcd(p,q)=1\), admissibility
is exactly
\[
 (2Jp-1)^3\le (2Jq)^3m_s\le (2Jp+1)^3 .
\]
For an admissible
approximant with \(p_s/q_s\asymp H\), the argument of \(F\) equals
\[
 \frac{J^2\,|q_s^3m_s-p_s^3|}
      {q_s^3\bigl(\alpha_s^2+\alpha_s(p_s/q_s)+(p_s/q_s)^2\bigr)} .
\]
The factor in parentheses is uniformly comparable to \(H^2\).
In particular it is at most \(48H^2\) for \(H\ge2\), so using
\(F(J^2|q_s^3m_s-p_s^3|/(48q_s^3H^2))\) gives a sufficient
majorant computed from the integer error.
A cube contributes exactly one with \(q_s=1,\theta_s=0\). Noncubes
can contribute a sizeable weight at nonzero errors around *any*
small denominator. Estimating \(\mathcal A_H\) on the actual
primitive incidence set is the remaining step. The signed additive
integral uses a continuous Fourier variable conjugate to the integer
value error \(m_s-n^3\). Its unconditional major-arc bound concerns
the measure of arcs in that variable. Its open cancellation is on
the complementary arcs of that integral. The arcs in (1) refer to the
discrete population of phases \(\alpha_s\), where the large denominators
are controlled and the small denominators remain. The split-prime
character sieve has a separate correlation on cube-free classes.
[Signed additive integral](WholeSquareRarityPrincipalClass.md#a-separate-additive-distribution-problem) · [Split-prime moment](WholeSquareRarityCount.md) · [Fixed-family dilation counts](WholeSquareRarityScaleCount.md)

## Prime dilations remove the nonintegral rational resonances

A different choice of dilations improves the last reduction. Let \(L\ge J\),
take \(\mathcal P=\{\ell\text{ prime}:L<\ell\le2L\}\), and write
\(K=|\mathcal P|\). Use
\[
 A_{\mathcal P}(\alpha)=\frac{1}{JK}
     \sum_{\ell\in\mathcal P}\sum_{j=1}^J e(j\ell\alpha).
\]
Every product frequency is distinct. If \(j\ell=j'\ell'\), then
\(\ell\mid j'\ell'\), and \(0<j'\le J<\ell\) forces \(\ell=\ell'\) and
\(j=j'\). The exact normalized diagonal of the squared amplitude is
\(1/(JK)\). The primes here select dilations and enter no local cube test.
The discarded density of dilation indices costs a logarithm in \(K\)
relative to \(L\).

Now take a reduced approximant \(p/q\) with \(q\le4L\) and
\(|\theta|=|\alpha-p/q|\le1/(4qL)\). If \(q\ge2\), the only prime
dilation divisible by \(q\) can be \(\ell=q\). It contributes at most
\(1/K\) to the normalized amplitude. For any other dilation, the
distance \(r_\ell\) of \(\ell p\bmod q\) from zero is positive, and
\(\|\ell\alpha\|\ge(r_\ell-1/2)/q\). Sum first over \(j\). The same
geometric bound gives \(q/r_\ell\). Each residue occurs at most
\(L/q+1\) times among the integers in \((L,2L]\), an upper bound also
valid on primes without any equidistribution in residue classes.
The unnormalized nonzero-residue sum is at most
\(2(L+q)(1+\log q)\). Hence
\[
 |A_{\mathcal P}(\alpha)|
 \le \frac{1}{K}+\frac{10L(1+\log(4L))}{JK}
 \ll \frac{\log(2L)}{L}+\frac{\log^2(2L)}{J}
 \qquad(q\ge2).
\]
For \(q=1\), \(\theta=\alpha-p\) with \(|\theta|\le1/(4L)\);
then \(\|\ell\alpha\|=\ell|\theta|\) for every chosen prime. The bound is
\(\left|A_{\mathcal P}(\alpha)\right|\le\min(1,(2JL|\theta|)^{-1})\),
taking the value one at zero. True closures have amplitude one.

In particular \(J=L=\lceil H^{3/4}\rceil\) gives the stronger uniform
reduction
\[
 P_H\le \mathcal B_H+O_\eta(H^{-1/6+\eta}\log^4 H),\qquad
 \mathcal B_H=\sum_{\substack{s\in S_H\\ q_s=1}}
      \min\{1,(2JL|\alpha_s-p_s|)^{-2}\}. \tag{3}
\]
If a candidate admits a choice with \(q_s\ge2\), it may be assigned
that choice. All nonintegral rational arcs have been bounded together
in the error term, including \(q=2\). The remaining input is
\(\limsup_H\mathcal B_H<1\) on dyadic shells, or a stronger power bound
for this weighted count. A variant with \(J=L\asymp H^\gamma\) for
\(2/3<\gamma<1\) gives tail \(O_\eta(H^{4/3-2\gamma+\eta}\log^4 H)\).

The \(q=1\) candidates satisfy
\(|m_s-p_s^3|\le12H^2/L\) for \(H\ge2\), by the same \(48H^2\)
bound on the cube secant factor. Thus (3) follows with
\(\mathcal B_H\) replaced by the larger explicitly value-based sum
\[
 \sum_{\substack{s\in S_H,\ n\in\mathbb Z_{>0}\\
                |m_s-n^3|\le12H^2/L}}
       \min\left\{1,\left(\frac{24H^2}{JL|m_s-n^3|}\right)^2\right\},
\]
where the summand at zero is one. Equivalently one can count integer
errors in dyadic bands at and above \(H^2/(JL)\), with weights that
decay as \(4^{-j}\) in band \(j\).
This makes (3) a weighted count of raw integer errors. At the displayed
scale it includes errors of order \(H^{1/2}\) with weight bounded
below. Taking the frequency span above \(H^2\) can concentrate
more narrowly, but the near-integer count at subunit integer error
becomes the exact closure count. At \(JL=o(H^2)\), phases of integer
values \(n^3+1\) still align with the true phases for this amplifier,
even with distinct product frequencies. The actual primitive
catalogue needs an independent estimate on (3).

## Verification

Lean checks dilation of the value, the rational phase-collision
implication, the reduced product parametrization, injectivity for
prime products and the single divisible prime, the exact coherent
diagonal and count transfer, the normalized row diagonal, exact
half-integer amplitude and rounding bounds, the rational error
factor and integer approximant test, and the finite transfer of any
pointwise arc majorant.
The totient and orbit-energy sums, perturbation estimates and
geometric-sum bounds in (1) and (3) are written deductions. The
prime count uses the prime number theorem. The geometric stratum
bounds use the earlier eight-root counts.
[Lean](../lean/WholeSquareRarityDilation.lean) · [Pinned audit](../evidence/WholeSquareRarityDilation.kernel.log)
