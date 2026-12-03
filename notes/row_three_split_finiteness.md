# Fixed-gap rows with at most three split denominator primes

**For fixed integers $0<H<K$, at most $24K$ positive rational cube values $s$ have both $s+H$ and $s+K$ rational cubes and at most three distinct primes congruent to 1 modulo 3 dividing the denominator of $s$.** Prime sizes and exponents are unrestricted. `RowThreeSplitFiniteness.finite_starts` gives finiteness and the cardinality bound for this subset of `ThreeRationalTranslates.starts`.

## The projective lines

Write the ordered roots as $(a,b,c)/w$ in common reduced-denominator coordinates. Adding an integer preserves a rational denominator. Taking a cube cubes it. Thus the start denominator is $w^3$, with the same prime divisors as $w$. The integer equations give $(K-H)a^3-Kb^3+Hc^3=0$. The separate theorem `RowThreeSplitLines.finite_lines` puts every restricted row on at least one of the four line families

$$nL_i+3H(c-a)=3K(b-a),\qquad 1\le n\le6K,$$

where the forms in order are $b-a,c-b,c-a,a+b+c$.

Each line has the form $Gc=Aa+Bb$ with $G>0$. On the chart $a\ne0$, the ratio $t=b/a$ solves

$$(K-H)G^3+H(A+Bt)^3-K(Gt)^3=0.$$

If $A=0$ the constant coefficient is nonzero. If $B=0$ the cubic coefficient is nonzero. Otherwise the linear coefficient $3HA^2B$ is nonzero. The chart $a=0$ contributes one projective point precisely when $HB^3=KG^3$, when the affine polynomial has degree at most two. The projective code records $b/a$ or the point at infinity. Equal codes characterize proportional nonzero triples on the line. Thus there are at most three rational projective points per line, including triples with zero coordinates. See `projectiveCode_eq_iff`, `intersection_iff` and `projective_line_bound`.

## Positive ordered rows

Set $x=a/(b-a)>0$ and $u=(c-a)/(b-a)>1$. Put $D(x)=(x+1)^3-x^3>0$ and $N(x,u)=(x+u)^3-x^3$. The cubic says $N/D=K/H$. For fixed $x$ the ratio increases strictly with $u$. For $y>x$ one has

$$N(x,u)D(y)-N(y,u)D(x)=u(u-1)(y-x)[9xy+3(u+1)(x+y)+3u]>0.$$

Two points on one level with increasing $x$ must therefore have strictly increasing $u$. Each of the four normalized forms $L_i/(b-a)$, namely $1,u-1,u,3x+1+u$, is nondecreasing along such a pair. The term $3Hu$ is strictly increasing, contradicting the shared line value $3K$. Thus each label determines at most one positive ordered projective point. A realized point determines the start by $s=Hx^3/D(x)=H/((b/a)^3-1)$. Distinct positive ordered ratios give distinct starts.

## Effective enumeration

For $t=a/b$ each line gives the reversed cubic with integer coefficients, in ascending degree,

$$HB^3-KG^3,\quad 3HAB^2,\quad 3HA^2B,\quad (K-H)G^3+HA^3.$$

Let $M$ be the maximum of their absolute values. The polynomial is nonzero even when an extreme coefficient vanishes. The rational root theorem makes the reduced denominator $d$ of $t$ divide the actual leading coefficient, so $d\le M$. Since $0<t<1$, writing $t=m/d$ gives $0<m<d$. The realized starting value is

$$s=\frac{Hm^3}{d^3-m^3}.$$

For every restricted start, `effective_starts` supplies such a pair and a label with $1\le n\le6K$. This is an explicit finite enumeration in $H,K$. The three rational cube tests and the split-prime count select the restricted starts from the candidates. The reduced start denominator is at most $M^3$ and its reduced numerator is at most $HM^3$, as proved by `start_height`. The absolute values of $A,B,G$ are at most $9K$ for $n\le6K$. In particular $M\le3K(9K)^3=2187K^4$ by `slopeHeight_le`. Uniformly, each admissible common root denominator satisfies $w\le2187K^4$, and the numerator $a$ of the least root satisfies $a^3\le H(2187K^4)^3$.

## The two known rows at scale 133

At $H=152551$ and $K=8727992$, the two known ordered rational root triples are $(24,55,206)$ and $(115,178,619)/3$. Both labels in `RowThreeSplitMasks.known` occur in each family.

| Form | Label for $(115,178,619)/3$ | Label for $(24,55,206)$ |
| --- | ---: | ---: |
| $b-a$ | 22522752 | 23497110 |
| $c-b$ | 3217536 | 4823910 |
| $c-a$ | 2815344 | 4002255 |
| $a+b+c$ | 1555848 | 2555826 |

`known_start` uses positive uniqueness at these labels and gives the scaled starts $1520875/27$ and $13824$. `base_of_known` uses the integer row equations and the reduced numerator and denominator of the unscaled base $T$. Its conclusion is $T=13824/133$ or $T=1520875/3591$. Excluding further labels for this shape requires the separate residue and sieve certificates. The fixed-gap results alone leave the official semi-magic conjecture open.
