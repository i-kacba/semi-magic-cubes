# Translated torsion fibres in the mixed cubic arguments

Work in the group of geometric points $G$ of an elliptic curve in characteristic zero with rational subgroup $R$. For each positive $m$, the Lean input `MultiplicationData` supplies surjectivity of $[m]$ and a finite kernel of cardinality $m^2$. The rational torsion inputs are $R[3]=0$ and, when there are five residual factors, $\#R[2]\leq 2$. The specialization to the diagonal cubics now derives both inputs from Mathlib's Weierstrass group. [Rational torsion](WholeSquareMixedCubicTorsion.md)

## Fibre arithmetic

Suppose $[m]P+A=U$ and $[n]P+B=V$, with $A,B\in R$ and $U,V\in G[3]$. Put $h=\gcd(m,n)$, $m'=m/h$, $n'=n/h$. Multiplying the two equations by $n'$ and $m'$ cancels their terms in $P$. The difference $[n']A-[m']B=[n']U-[m']V$ belongs to $R[3]$, so both sides are zero. `reduced_relation` proves the two equalities. Bézout gives $G[m]\cap G[n]=G[h]$, so each nonempty simultaneous fibre is a translate of $G[h]$ and has exactly $h^2$ points.

If $U\ne0$, then $3$ cannot divide $m'$ at an intersection. Otherwise both $[m']U$ and $[n']U$ would vanish, contradicting $\gcd(m',n')=1$. Since $[m']$ is injective on $G[3]$ when $3\nmid m'$, $U$ determines at most one $V$. `overlap_bound` gives at most $|S|h^2$ common points for a finite first target set $S\subseteq G[3]\setminus\{0\}$ and the full second target $G[3]$. The first pullback has exactly $|S|m^2$ points.

For $0<n<m$ we have $2h\leq m$, so the overlap is at most one quarter of the first pullback. If at most four such pullbacks cover the first, the sum of their overlaps forces four maps with equality in every quarter bound. Equality gives $2h=m$, hence $n=m/2$ and $[2]B=A$ by the reduced relation. Two such rational translations differ by a point of $R[2]$. At most two distinct translations survive, and their union covers at most half the first pullback. `no_four_cover` checks the whole argument, with the $R[2]$ hypothesis needed only for four smaller maps. [Fibre and cover lemmas](../lean/WholeSquareMixedCubicDivisors.lean)

Four translates can cover a fibre in the abstract model if $R=G[2]$. Take $m=2$, $n=1$, $A=0$, and $S=\{U\}$ with nonzero $U\in G[3]$. Each $P$ with $[2]P=U$ has $B=P-[2]U\in R$, and $P+B=[2]U\in G[3]$. This uses the four available translations, even though $R[3]=0$.

## From a signed divisor identity to a cover

For each varying factor, the geometric input gives a positive coefficient $n_i$, a rational translation $A_i$, a nonzero signed weight $e_i$, and a divisor profile $D_i$ supported in $G[3]$. The zero divisor of the monomial pulls back to
$$
 \sum_i e_i D_i([n_i]P+A_i)=0\quad\text{for every }P\in G.
$$
Multiplication is étale, so the profile at each image has its original multiplicity. For each profile there is a nonzero torsion target where that profile is nonzero and every different profile vanishes. For the ratio $X/W$ there is a single profile. For the ordinates $Y/W$ and $-Y/X$, choose a pole on $W=0$ or $X=0$, respectively.

Remove identical maps and profiles with opposite exponents. The remaining copies of each map and profile have equal sign. Choose a remaining map of maximal coefficient and a detecting target for its profile. On the pullback of that target, any equal-coefficient map with different rational translation has zero contribution by `reduced_relation`. Equal-coefficient maps with the same translation either vanish there or contribute the same nonzero value. A point missed by the strictly smaller maps would therefore have a nonzero sum. `uncancelled_divisor_impossible` extracts that cover from the signed identity and excludes it. The ratio argument has at most five residual factors, and the ordinate argument has at most four.

`finite_five_from_divisors`, `finite_four_from_divisors`, and `finite_stars_from_divisors` apply this verified calculation to the existing grid declarations. The residual hypotheses supply finite rational coset charts and the divisor data on a noncubic diagonal factor. Mordell–Lang, the rational isogeny, the choice of direction, the actual elliptic divisor profiles, and their identification with the original coordinates remain written inputs. `FibreFinite` and `ShiftFiniteness` remain the two explicit rational point finiteness inputs. [Grid implications](../lean/WholeSquareMixedCubicDivisorGrid.lean) · [Kernel output](../evidence/WholeSquareMixedCubicDivisors.kernel.log)

