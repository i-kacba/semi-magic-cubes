# Common content of the exact translation equations

Let $g$ be a sorted positive additive grid of nine integral cubes, written
in roots. Put $m=g_{00}$, $Z=g_{22}$, $W=Z-m$, and $h=g-m$. On each of
the four adjacent rectangles use the sign convention
$\Delta f=f_{01}+f_{10}-f_{00}-f_{11}$. Write $M=\Delta h$,
$P=\Delta(h^2)$, and $Q=\Delta(h^3)$ as four-entry integer vectors.
Their pairwise wedges consist of the two-by-two minors, and the content
of each wedge is the gcd of their absolute values.

## Exact elimination and the missing cube

The four equations give $Q=-3m^2M-3mP$. Consequently
$M\wedge Q=-3m(M\wedge P)$ and $P\wedge Q=3m^2(M\wedge P)$. The
content $C$ of $M\wedge P$ is invariant under translation and positive
on the full grid. The three contents are $C,\ 3mC,\ 3m^2C$. The
two latter contents carry the same normalized gcd. A nonzero
$M\wedge P$ minor also gives the unique common root of the corresponding
two translation equations. The field argument below excludes simultaneous
proportionality of the first and second moment vectors.

Assign an integer placeholder to the missing cell of an eight-root array,
with that cell at $(2,2)$ after reindexing. Only the last adjacent rectangle
can have a nonzero third moment $E$ of the unshifted roots. For a pair of
rectangles with the retained rectangle first and the defective one second,
the two wedge formulas acquire the terms $M_uE$ and $P_uE$, respectively.
Pairs of retained rectangles still have the original factors. The equation
$E=0$ is the integer cube test. The pairwise quadratic resultant divided
by nine is invariant under translation. For a retained rectangle paired
with the defective one it is
$E(M_u^2E-3(M\wedge P)_{uv}(P_u+2mM_u))$.

## Field obstruction

Work over a field of characteristic different from two and three and suppose
that both cubed axes are injective. If all first mixed moments vanish,
additivity of both $g$ and $g^3$ forces two distinct offsets on the
same axis to be equal. Otherwise, rank at most one makes
$u=g^2-\lambda g$ additive for some $\lambda$. Simultaneously
$v=g^3$ is additive, and each cell satisfies

$$
v^2-(3\lambda u+\lambda^3)v-u^3=0.
$$

Write $a,A$ and $b,B$ for the two axial increments of $u$, and
$c,C'$ and $d,D$ for those of $v$. The weighted double contrast of
the four anchored equations gives $2(aC'-Ac)(bD-Bd)=0$. Each axis has
a nonzero $u$-increment because its three roots are distinct and
$x^2-\lambda x$ takes a fixed value at at most two distinct roots. If the
first determinant vanishes, use any nonzero $u$-increment $b$ on the
opposite axis. Subtract the equations at $(A,b)$ and $(a,b)$ with weights
$a,A$. The result is $-3aAb(A-a)=0$. The nonzero, distinct cubed increments
and the zero determinant force $a,A,A-a$ to be nonzero. Interchanging
the axes handles the other determinant.

Thus every prime $p>3$ dividing $C$ divides at least one of the six
axial cube gaps. If $p\equiv2\pmod3$, cubing is injective modulo $p$, so
the collision gives three ordinary differences divisible by $p$ on a
pair of parallel lines and $p\le W$.

For $p>W$ the colliding parallel pairs have nonzero denominators and
nontrivial cube-root ratios in the prime field. Two of the three ratios
must agree, since they satisfy $t^2+t+1=0$. Clearing that equality gives
$p\mid D$ for a crossed two-by-two root determinant with $0<D<3W^2$.
For an ordered rectangle of roots $(u,s;v,t)$ the determinant is
$D=(s-u)(v-u)+u(s+v-u-t)$. The positive mixed difference satisfies
$t(s+v-u-t)<2(s-u)(v-u)$.

Over $\mathbf F_{11}$, the table $(2,9,10;7,2,5;5,10,5)$ has both cubed
axes injective, three retained cube equations, and rank one for its
first and second moment vectors. Its fourth cube moment is $2$.
This certifies the dependence of the field rank obstruction on the
missing equation.

## Width and remaining estimate

For $A=g_{20}-m$ and $B=g_{02}-m$, the estimates are

$$
3mZC<2ABW^3,\qquad 3m^2C<2W^5.
$$

They use the absolute third mixed moment bound $W^3$ and the upper bound
$2AB/Z$ for the sum of the four positive first mixed moments. If $W\le\eta m$,
then $C/m^3<2\eta^5/3$. A uniform positive lower bound for $C/m^3$ in this
sector would give a relative width gap. A lower bound
$C\ge c m^{7/4+\delta}$ with $\delta>0$ would improve the width exponent
$3/4$ by $\delta/5$. The unconditional support result locates the
primes that already divide $C$. A joint lower estimate at all heights still
needs control of how much of the simultaneous rectangle arithmetic survives
in $C$, including powers at the collision primes and grids with small common
content.

[Field rank](../lean/WholeSquareMomentRank.lean) ·
[Content and the missing cube](../lean/WholeSquareMomentResultant.lean) ·
[Width](../lean/WholeSquareMomentWidth.lean) ·
[Large-prime determinants](../lean/WholeSquareMomentPrimeWidth.lean) ·
[Pinned kernel audit](../evidence/WholeSquareMomentResultant.kernel.log)
