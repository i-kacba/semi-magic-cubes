# Exact denominators of the four row labels

Let $0<a<b<c$ be integers, $w>0$, $\gcd(a,w)=1$, and $b^3=a^3+Hw^3$, $c^3=a^3+Kw^3$. Write

$$L=(b-a,c-b,c-a,a+b+c),\qquad N_i=\frac{3\prod_{j\ne i} L_j}{w^3}.$$

For every $i$, retain the full powers $p^{v_p(w)}$ of the split primes $p\equiv1\pmod3$ dividing only $L_i$, and call their product $P_i$. Then

$$\operatorname{den}(N_i)=P_i^3,\qquad \gcd(P_i,P_j)=1\ (i\ne j),\qquad \prod_i P_i\mid w.$$

The theorem allows all prime supports and exponents. The reduced denominator divides $w^3$. The criterion for retaining a split prime in each $P_i$ uses only root residues modulo $p$.

| Omitted form | Residues of the roots modulo $p$ |
| --- | --- |
| $b-a$ | $a=b\ne c$ |
| $c-b$ | $b=c\ne a$ |
| $c-a$ | $a=c\ne b$ |
| $a+b+c$ | $a,b,c$ pairwise distinct |

When all three residues agree, all three differences retain a full-power mark and every $P_i$ omits $p$. Thus if all four labels are nonintegral, four distinct split primes divide $w$, one with each displayed residue pattern. Other split prime divisors may occur.

## Local calculation

For $p\mid w$ all three roots are units and have the same cube modulo $p^{3v_p(w)}$. For $p\ne3$, if $p\mid u-v$, the second factor $u^2+uv+v^2$ of the cube difference is a unit at $p$. Hence the full power $p^{3v_p(w)}$ divides $u-v$. At a split prime the earlier three-root theorem supplies at least one full-power mark among the four forms. If a pair agrees and the root sum vanishes, the third root is $-2$ times the common residue. Equality of cubes would give $9u^3=0$ in the residue field, impossible for a unit and $p\ne3$. These facts give the four rows in the table and lift every marked form to the full cubed prime power.

At inert primes, the earlier nonsplit difference lemma clears the prime power using any surviving root difference. At 3 it gives $3^{3e}\mid 3L_j$ for each of the three differences, with $e=v_3(w)$. For $e>0$ this gives $3\mid L_j$ as well. At least two differences survive every omission, so $3^{3e}$ already divides the unscaled product of the three surviving forms. This holds for arbitrary $e$.


## Integral labels and height

The determinant identity gives $0<N_i\le6K$ and $N_i L_i+3H(c-a)=3K(b-a)$. When $P_i=1$ the corresponding $N_i$ is an integer. It supplies exactly the bounded line used in the fixed-gap argument, with arbitrary prime divisors of $w$. The positive ordered branch has at most one start for each $(i,N_i)$. Thus the union of the four integral-label cases contains at most $24K$ starts. It admits a direct finite search with $w<2187K^4$ and $0<a<b\le H(2187K^4)$.

For the height calculation, put $g=\gcd(a,b)$ and write $a/b=m/d$ in lowest terms. Then $a=gm$, $b=gd$ and
$$g^3(d^3-m^3)=Hw^3.$$
As $g$ and $w$ are coprime, $g^3\mid H$ and $w^3\mid d^3-m^3$. Positivity gives $w<d$.

The height argument also applies separately to **every fractional label**. Let $D=\operatorname{den}(N_i)=P_i^3$ and write $N_i=n/D$. Clearing $D$ gives the ordinary integer line with coefficients at gaps $DH,DK$ and $n\le6DK$. In the projective cubic in $a/b$, multiplying the gap pair by $D$ multiplies every coefficient by $D$. The rational-root bound on the unscaled cubic therefore gives $Dd\le2187(DK)^4$. Consequently
$$w<2187K^4P_i^9\quad\text{for every }i.$$
For fixed gaps an unbounded sequence of root denominators must make all four exclusive products unbounded. The estimates leave the case where all four products grow unresolved.

The kernel theorems are `Row.label_den`, `Row.prime_dvd_label_den_iff`, `Row.four_primes`, `Row.three_clears_other`, `Row.integral_line`, `Row.integral_height`, `Row.finite_integral_starts`, and `Row.relative_height` in the namespace `OMA.SemiMagicCubes.RowLabelDenominators`.
