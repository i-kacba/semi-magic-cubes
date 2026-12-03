# An explicit bound at the critical gap scale

For a fixed positive integer $C$, define

$$
\begin{aligned}
M(C)&=540C, & L(C)&=100M(C)^6, & T(C)&=3CL(C),\\
N(T)&=12^{17172}T^{36450}, &
F(C)&=\max\{C,L(C)^2,M(C)^{21},3^{N(T(C))}\}.
\end{aligned}
$$

Every sorted grid of positive distinct integer roots with an axial gap
$H$ satisfying $H^3\le C Z^4$ has $Z\le F(C)$. The axial gap can be any
of the six. The Lean theorem takes BEGCubic, the explicit rational-field
specialization below, as its only external premise. [Height theorem](../lean/WholeSquareWideArithmeticExplicit.lean)

## Specialization of the integral-point bound

In a chosen pair of columns let $(x_i,x_i+h_i)$ be the three pairs
with a common positive cube difference $H$. Positivity of every mixed
root difference makes the steps strictly decrease down the rows. Order
the three steps as $1\le a<b<c\le T$. Repetition is excluded by this
strict inequality, and $T=0,1,2$ leaves no triples.

Set $X=4H$, $Y=\prod_i(2x_i+h_i)$, and $b_*=27abc$. The three identities
$4H-h_i^3=3h_i(2x_i+h_i)^2$ give

$$
 f(X)=b_*Y^2,\qquad
 f(X)=(X-a^3)(X-b^3)(X-c^3).
$$

The polynomial is monic of degree three and has three distinct rational
roots. Its discriminant is $(a^3-b^3)^2(a^3-c^3)^2(b^3-c^3)^2\ne0$.
Lean checks degree and separability by pairwise coprimality of the
linear factors. The coefficient magnitudes are bounded respectively
by $1,3T^3,3T^6,T^9$ and $0<b_*\le27T^3$. All five magnitudes are
at most $T^9$ for $T\ge3$. Both coordinates are integers, with
$X>0$ and $Y>0$. [Polynomial and coefficient checks](../lean/WholeSquareParallelExplicit.lean)

Bérczes–Evertse–Győry, *Effective results for hyper- and superelliptic
equations over number fields*, arXiv:1301.7168v1, p. 4, Theorem 2.2
and (2.6), gives

$$
 h(X),h(Y)\le (4ns)^{212n^4s}|D_K|^{8n^3}Q_S^{20n^3}
              \exp(50n^4d\,\widehat h).
$$

Here $K=\mathbb Q$, $S$ contains only the real place, $\mathcal O_S=\mathbb Z$,
$n=3$, $d=s=1$, $|D_K|=1$, and $Q_S=P_S=1$ by the stated no-finite-place
convention. The theorem allows the nonzero integer $b_*$, including its
prime divisors outside $S$. The joint height $\widehat h$ is the log of
the maximum of 1, the coefficient magnitudes and $|b_*|$. At every
finite place all these integers have absolute value at most 1.
For a joint coefficient bound $M_0\ge1$, the specialization is
$\log X\le 12^{17172}M_0^{4050}$ for positive integral $X$.
Taking $M_0=T^9$ gives $\log(4H)\le N(T)$. Lean proves the
number field degree and discriminant values, the coefficient bound,
and the conversion $\exp(N(T))\le 3^{N(T)}$. The axial spacing
inequality $Z^4<H^3$ gives $Z<H<4H$, so the same integer bound
applies to $Z$. [Source, p. 4](https://arxiv.org/pdf/1301.7168v1#page=4) · [Lean specialization](../lean/WholeSquareParallelExplicit.lean)

## Substitution in the critical branch

For the first horizontal gap use $a=g_{21}-g_{20}$,
$k=Z-g_{02}$ and $b=Z-g_{12}\le k$. The mixed span product gives
$a^3 k^2<C$. In particular $a\le C$ and $a^2b\le C$.
The incident-arm theorem uses $m=540a^2b$ and $\ell=100m^6$.
It either gives $Z\le\max(\ell^2,m^{21})$ or bounds all three steps
of one column pair by $3a\ell$. The bounds $m\le M(C)$,
$\ell\le L(C)$ and $3a\ell\le T(C)$ give the displayed formula.
The first vertical gap follows by transposition. An axial gap
ending at index 2 satisfies $Z^2<H$, so its critical bound gives
$Z^2<C$ directly. [Incident-arm theorem](../lean/WholeSquareFarArmStepsLeading.lean) · [All six gap positions](../lean/WholeSquareWideArithmeticExplicit.lean)
