# Line extraction at the maximum

Let $Z=g_{22}$. Write $A=\gcd(Z,g_{20},g_{21})$ and $B=\gcd(Z,g_{02},g_{12})$. If $d$ divides $Z$ and every root in any row, then $d^3$ divides every horizontal cube difference. On the bottom row this forces $d^3\mid g_{2j}^3$, hence $d\mid g_{2j}$. Thus the lcm of all three row contents relative to $Z$ is $A$. The transpose gives $B$. Any prime common to $A$ and $B$ would divide every root by the four rectangles through $Z$, contradicting primitivity. In particular $AB\mid Z$. [Lean](../lean/WholeSquareDenominatorCofactorContent.lean)

For reduced denominators $q_{ij}=\operatorname{den}(g_{ij}/Z)$, the two far arms have lcms $Z/A$ and $Z/B$. Their gcd is exactly $C=Z/(AB)$. Thus removing all line contents identifies the common denominator contribution of the arms. An upper bound for that common contribution is still required. [Lean](../lean/WholeSquareDenominatorCofactorContent.lean)

Put $F_{ij}=(Z-g_{ij})(Z^2+Zg_{ij}+g_{ij}^2)$. The identities $F_{ij}=F_{i2}+F_{2j}$ for $i,j<2$ are the four corner cube equations in factored coordinates. The gcd of $Z^3$ and $F_{ij}$ is $\gcd(Z,g_{ij})^3$. For row content $a_i$ and column content $b_j$ relative to $Z$, let $T_{ij}=F_{ij}/(a_i b_j)^3$. This is the factored complement at the integers $Z/(a_i b_j)$ and $g_{ij}/(a_i b_j)$. The exact extracted equation is

$$
T_{ij}=(B/b_j)^3 T_{i2}+(A/a_i)^3 T_{2j}.
$$

The ratios on the right divide the previously extracted contents. The individual factored gcds satisfy

$$
\gcd(Z,Z-g_{ij})=\gcd(Z,g_{ij}),\qquad
\gcd(Z^2,Z^2+Zg_{ij}+g_{ij}^2)=\gcd(Z,g_{ij})^2.
$$

For the quadratic factor, write $Z=du$, $g_{ij}=dv$, with $\gcd(u,v)=1$. Then $u^2+uv+v^2\equiv v^2\bmod u$. If $p\mid Z$ and the other eight roots are $p$-units, every cofactor factor at the eight cells is a unit. Over the Eisenstein field, each of the 24 linear factors reduces to $-\zeta g_{ij}$ at every prime over $p$, with $\zeta^3=1$. The full depth at $p$ survives in $C$. The checked models at $5$ and $31$ meet these conditions at arbitrary depth with exact local roots and the same ordered positive integer cube values. Simultaneous integrality of those roots is an additional global requirement. [GCD and identities](../lean/WholeSquareDenominatorCofactorContent.lean) · [Local models](../lean/WholeSquareDenominatorLocalControl.lean)

## Extracting factors directly from the denominators

Suppose $q_{ij}=r_i s_j b_{ij}$ is any legal simultaneous row and column extraction, and $M$ is the lcm of the $b_{ij}$. Since $q_{22}=1$, we have $r_2=s_2=1$. Then $q_{i2}q_{2j}=r_i s_j b_{i2}b_{2j}$ divides $ZM^2$ because $r_is_j\mid q_{ij}\mid Z$. Taking both arm lcms gives $ZC\mid ZM^2$, hence $C\mid M^2$. This includes extracting rows first and columns second, or reversing their order. [Lean](../lean/WholeSquareDenominatorCofactorContent.lean)

There is an exact primewise optimum, external to Lean. Write $E_{ij}=v_p(q_{ij})$, $\alpha_i=E_{i2}$, $\beta_j=E_{2j}$, and $c=v_p(C)$. The equation at each corner gives $E_{ij}\le\max(\alpha_i,\beta_j)$, with equality when $\alpha_i\ne\beta_j$. The minimum possible maximum residual exponent is

$$
m_p=\left\lceil\frac12\max_{i,j}(\alpha_i+\beta_j-E_{ij})\right\rceil.
$$

For necessity, the two arm residuals sum to at least $\alpha_i+\beta_j-E_{ij}$. For sufficiency, remove row depth $(\alpha_i-m_p)_+$ and column depth $(\beta_j-m_p)_+$, where $x_+=\max(x,0)$. When both depths are positive, their sum fits by the defining inequality. When just one is positive the arm depths are unequal, so their maximum is $E_{ij}$ and the extraction fits as well. In every case the residual is at most $m_p$ by $E_{ij}\le\max(\alpha_i,\beta_j)$. Since $c=\min(\max_i\alpha_i,\max_j\beta_j)$, the largest defect is at most $2c$. For unequal arm depths the defect is their minimum, and for equal depths both depths are at most $c$. Thus some extraction has $M\mid C$.

For pure pivot support, every nonpivot exponent is $e=v_p(Z)$. A full sequential extraction leaves depth $e$ on one far arm. The best simultaneous extraction leaves depth $\lceil e/2\rceil$ and attains that value by splitting the depth between rows and columns. In particular the bounded-degree construction below also prevents an absolute upper bound for $M$ in that setting.

## The boundary where only the maximum vanishes

Over an algebraically closed field $K$ of characteristic zero, use coordinates $t=Z$, $u_i=g_{i2}$, $v_j=g_{2j}$, and $w_{ij}=g_{ij}$, with $i,j<2$. The affine cone is given by $w_{ij}^3=u_i^3+v_j^3-t^3$. On $t=0$ the four radicands split into triples $u_i+\zeta v_j$, $\zeta^3=1$. These twelve linear factors are distinct up to associates. The valuation at any one of the three belonging to a fixed pair $(i,j)$ proves independence of the four radicands modulo cubes in $K(u_0,u_1,v_0,v_1)^\times$. Kummer theory gives degree $3^4$ for the generic field. The boundary coordinate ring is free of rank $3^4$ over $K[u_0,u_1,v_0,v_1]$ by monic reduction, so it injects into that field and is integral. Independence for the four radicands with $t$ follows by specializing at $t=0$, since a putative cube relation has $t$-adic valuation zero. The same free-module argument then gives an integral cone of dimension five. Consequently $t=0$ is an irreducible divisor of the projective fourfold. On its open set with the other eight coordinates nonzero, the four equations have a diagonal Jacobian in the $w_{ij}$ with nonzero diagonal. Each cofactor factor is a unit at the generic point of this divisor. This geometric argument is external to the Lean certificates.

A codimension-two gcd center made from $t$ and any cofactor factor misses the open boundary. Taking the gcd of two cubic expressions $u_i^3+v_j^3-w_{ij}^3$ detects $t^3$, since both expressions equal $t^3$ on the grid variety. Their common center on that variety is the same divisor, of codimension one. In the ambient chart on the eight nonpivot coordinates, the grid locus satisfies the polynomial equations equating the expressions. A divisor-bounding argument must control contact with $t=0$ itself.

## Bounded-degree obstruction with all four equations

The full residual is unbounded on a Zariski-dense family of algebraic-integer grids of degree at most $81$. Fix any odd prime $p$ and let $Z=p^e$. Choose four integer arm roots $u_0,u_1,v_0,v_1$ congruent to $1$ modulo $p$. Require their ratios to $Z$ to lie in an open real box in $(0,1)^4$ where all four corner cube values are positive and all nine cube values are distinct. Such a box exists by taking ordered arms close to $1$ and avoiding the finitely many distinct-value hypersurfaces. For the other four roots take the positive real cube roots of $u_i^3+v_j^3-Z^3$. This preserves the ordering and all the grid equations. The field $K$ generated by the four added roots has degree at most $3^4$.

At every prime of $K$ over $p$, the four arm roots and the four corner roots are units, because the corner cubes reduce to $2$. Since $Z$ is a power of $p$, every nonpivot reduced denominator ideal is $Z\mathcal O_K$. The two line content ideals are the unit ideal, leaving residual ideal $Z\mathcal O_K$. Its logarithmic norm divided by $[K:\mathbb Q]$ is $\log Z$. All conjugates of each root have the same modulus, so the projective logarithmic height is also $\log Z$.

As $e$ increases, the normalized arms in the box have mesh $p/Z$ in every coordinate. Their projections are Zariski dense in the four-dimensional affine base. The normalized grid variety is irreducible by the preceding Kummer argument, and its projection to the four arms is finite. A proper closed subvariety has dimension at most three, and so does its image. Thus these bounded-degree grids with arbitrarily large full residual cannot be removed by one proper closed exceptional set. This argument uses algebraic integers in varying fields and leaves the degree-one case open.

## Scope of existing GCD theorems

- Huang and Levin's Theorem 1.6 treats a codimension-at-least-two center and points integral outside a fixed set of places with respect to the stated divisor boundary. Taking $t=0$ as the center fails the codimension hypothesis. Using $t$ and a cofactor factor instead misses the contribution sought. [Huang–Levin, *Greatest Common Divisors and an Unlikely Intersection Type Conjecture*](https://arxiv.org/html/2207.14432)
- Xiao's Theorem 1.3 applies to coprime polynomials evaluated on almost $S$-units, for a fixed $S$, outside a proper closed exceptional set. Primitivity and the relative denominator shapes do not impose almost-unit conditions on all of the numerators. Replacing $S$ by the support of $Z$ gives a varying set. [Xiao, *Greatest common divisors for polynomials in almost units and applications to linear recurrence sequences*](https://arxiv.org/html/2110.01751)
- The decomposable form $t\prod_{(i,j)\ne(2,2)}F_{ij}$ has rational zeros in the ambient space, so it fails (2.10) of Theorem 2.9. Its linear factors span the coordinate space and are triangularly connected through $t$, so Theorem 2.10 does apply for fixed $S$. Its exponent depends on the primes in $S$, and it bounds an $S$-part relative to the value of the degree-25 form. The resulting estimate supplies no uniform sublinear bound for $C$ when the support varies. [Bugeaud–Evertse–Győry, *S-parts of values of univariate polynomials, binary forms and decomposable forms at integral points*](https://arxiv.org/html/1708.08290)
- Silverman's bounds via blowups are conditional on Vojta's conjecture. The boundary contribution at issue already has codimension one. Blowing up its Cartier ideal gives an isomorphism, so this blowup introduces no additional exceptional divisor. [Silverman, *Generalized Greatest Common Divisors, Divisibility Sequences, and Vojta's Conjecture for Blowups*](https://arxiv.org/abs/math/0407415)
