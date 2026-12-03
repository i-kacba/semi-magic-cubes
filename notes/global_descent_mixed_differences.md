# Six-gap constraints from Eisenstein norms and mixed differences

Consider the [additive grid equivalent to the semi-magic square](README.md#equivalent-search-for-three-translated-triples). Write its positive integer roots as `x[i,j]`, so that

```
x[i,j]^3 = A_i + B_j,       A_0 < A_1 < A_2,       B_0 < B_1 < B_2.
```

Use rows and columns numbered from zero. The six gaps are the three positive differences on each axis. A primitive grid has gcd of its nine roots equal to one. `primitive_factor` expresses each sorted integer grid as a positive integer multiple of a primitive grid, and `semiMagic_iff_primitive` transfers existence to the original square. [Kernel proof](../lean/PrimitiveRootGrid.lean)

The first proposition is an exact norm identity across the six gaps. The second gives a necessary inequality computable from the gaps alone. Neither bounds the split-prime factors of arbitrary gaps.

## 1. A norm class shared by diagonally opposite corners

Choose any two rows and any two columns. Write the roots of their rectangle as

```
a  b
c  d
```

with horizontal gap `H=b³−a³=d³−c³` and vertical gap `V=c³−a³=d³−b³`. Define its integer mixed difference `m=b+c−a−d`. It is strictly positive because the function `s ↦ (s+H)^(1/3)−s^(1/3)` strictly decreases on the positive reals.

Put `Q(u,v)=u²+uv+v²=N(u−ζv)` in the Eisenstein field `K=Q(ζ)`, where `ζ²+ζ+1=0`. Since `d+m=b+c−a`, expansion using `d³=b³+c³−a³` gives

```
m Q(d+m,d) = 3(b−a)(c−a)(b+c).
3 H V (b+c) = m Q(a,b) Q(a,c) Q(d+m,d).                     (1)
```

`norm_identity` proves the second polynomial identity for every integer cube rectangle. The following norm-class consequences use the written factorization. [Kernel proof](../lean/MixedGapObstruction.lean)

Consequently `m(b+c)/(HV)` is an Eisenstein norm. An explicit preimage is

```
(1−ζ)(b+c) / ((a−ζb)(a−ζc)(d+m−ζd)).
```

Index the three row pairs by `r` and the three column pairs by `s`. Let `V_r,H_s` be their gaps, and set `T_rs=m_rs(b_rs+c_rs)` for the corresponding rectangle. In the group of positive rationals modulo norms from `K`,

```
[T_rs] = [V_r] [H_s].                                         (2)
```

In particular for **any** matching of row pairs to column pairs by a permutation `σ`, the product of the three matched `T_{r,σ(r)}` divided by the product of all six gaps is a norm. Every multiplicative two-by-two minor `T_rs T_tu/(T_ru T_ts)` is a norm as well. Thus, at every prime congruent to 2 modulo 3, its valuation is even. This follows directly from `v_p(Q(u,v))=2 min(v_p(u),v_p(v))` at such a prime, by dividing out the common power and using the absence of nontrivial cube roots of unity in the residue field. This valuation statement also holds at 2.

## 2. A gap-only obstruction in primitive grids

Let `G=gcd(A_1−A_0,A_2−A_1,B_1−B_0,B_2−B_1)`. If a prime `p` divides `G`, all nine cubes agree modulo `p`. Primitivity forces the common residue to be nonzero.

For any of the six gaps `L`, define

```
F(L) = product of p^v_p(L) over p | G with p ≡ 2 (mod 3),
       multiplied by 3^(v_3(L)−1) if 3 | G.
e = 2 if 2 | G, and 1 otherwise.
```

For a single prime `p ≡ 2 (mod 3)`, `mixed_dvd` certifies `p^(h+v) ∣ m` when `p^h ∣ H`, `p^v ∣ V` and `a,d` are units at `p`. Moreover, if `p` divides both gaps and `p³ ∤ H`, `first_gap_large` proves `(1+p²)³ < 1+H` without a primitivity assumption. The formula below combines additional factors and is still a written argument. [Single-prime theorems](../lean/MixedGapObstruction.lean)

```
e F(H) F(V) divides m.                                        (3)
```

Indeed, if `p | G` and `p ≡ 2 (mod 3)`, the roots all have the same nonzero residue modulo `p`. The three quadratic factors in (1) are units. For odd `p` the factor `b+c` is also a unit, giving exactly `v_p(m)=v_p(H)+v_p(V)`. For `p=2` the exact formula is `v_2(m)=v_2(H)+v_2(V)+v_2(b+c)`, with the last valuation at least one. At `p=3` all roots have the same nonzero residue, so `m ≡ 0 (mod 3)` and `b+c` is a unit. Each quadratic factor has valuation exactly one, by `Q(u,v)=(u−v)²+3uv`. Thus `v_3(m)=v_3(H)+v_3(V)−2`.

Write `H_1,H_2` and `V_1,V_2` for adjacent gaps, and `H=H_1+H_2, V=V_1+V_2`. The mixed difference of the outside rectangle is the sum of those of the four adjacent rectangles, by cancellation of the shared root terms. Hence it is at least `S` and divisible by `D`, where

```
S = e (F(H_1)+F(H_2)) (F(V_1)+F(V_2)),
D = e F(H) F(V),
L = D ceil(S/D).
```

The outside mixed difference is strictly less than each of `b−a` and `c−a`, since `d>c,b`. As `a≥1`, the decreasing increment property gives `b−a ≤ (1+H)^(1/3)−1` and the analogous vertical bound. We obtain the purely integral obstruction

```
(L+1)^3 < 1+min(H,V).                                         (4)
```

It applies to every primitive positive integral grid, with both gap ratios free. Any subset of the primes used in (3) gives a valid weaker test, keeping `e=1` when 2 is omitted. For this version the proof needs only that the roots be units at the selected primes. A gap of valuation one at a selected common prime already guarantees this without primitivity, since otherwise all the gaps would be multiples of its cube.

For a common divisor `N` of the four axis offsets having only inert or ramified prime factors, `common_gap_cube_span` proves `(c+4N²)³ < c³(1+min(H,V))` for every primitive sorted grid, with `c=9` if `3∣N` and 1 otherwise. This uses the same divisor on all four adjacent rectangles. The full bound (4) credits different powers on each axis and remains open. [Lean proof](../lean/PrimitiveGapContent.lean)

## 3. What happens at a split prime

Let `p ≡ 1 (mod 3)` divide both `H,V` for one rectangle, and assume its four roots are units there. Their residues belong to one coset of the three cube roots of unity. Put `h=1` if `a=b` and `c=d` modulo `p`, and `h=0` otherwise. Define `v=1` for `a=c` and `b=d` modulo `p`, and `v=0` otherwise. Then

```
v_p(m) = h v_p(H) + v v_p(V).                                (5)
```

If both indicators are one, the residues coincide and (1) gives the formula. If just `h=1`, divide `m=(b−a)−(d−c)` by `H`. Modulo `p` the quotient is `1/(3a²)−1/(3c²)`, a unit since `c/a` has order three. Interchanging the axes handles just `v=1`.

For the remaining case, the six unordered pair sums, repetitions allowed, of `1,ζ,ζ²` are distinct in the residue field. They are `2ζ^i` and `−ζ^i` for `0≤i<3`; an equality between the two groups would give `8=−1 mod p`. Thus `b+c=a+d` forces equality of the two unordered pairs, which gives `h=1` or `v=1`. This proves (5).

For every split prime there is a simultaneous choice `x[i,j] ≡ ζ^(ij) mod p` for which all nine rectangular mixed differences are units. Horizontal agreement in row `i` between distinct columns would require `i=0`, and two different rows cannot both have this property. The column argument is identical. The phase pattern lifts to any prescribed additive entries congruent to 1 modulo `p` by Hensel's lemma at the indicated roots. Thus (3) cannot charge these split prime powers solely from their occurrence in all six gaps.

## 4. An infinite excluded family with five prescribed cubes

Take any prime `p ≡ 2 (mod 3)`, `p≥5`. Prescribe the first row to have roots `1,1+p,1+3p` and the first column to have roots `1,1+4p,1+7p`. This specifies both varying gap pairs. The vertical adjacent gaps both exceed the full horizontal gap, so the nine additive values are distinct. Each of the four adjacent gaps has valuation one at `p`: for offsets `u,v` its quotient by `p` is `3(v−u) mod p`, and the adjacent offset differences are `1,2,4,3`.

Two of these gaps suffice. `no_translated_prime_gap` shows that at any positive integral starting cube, the gap `(1+p)³−1` cannot occur in a rectangle whose perpendicular gap is divisible by `p`. Its horizontal gap would have to exceed `(1+p²)³−1`. `unbounded_incompatible_gaps` gives the pair `(1+p)³−1,(1+4p)³−1` for arbitrarily large inert primes. Each gap is realized separately starting at 1. [Integral exclusions](../lean/MixedGapObstruction.lean)

There is also a restriction on rational translations. Let `W` be the least common denominator of the nine roots of one, and write `W=I J`, where `I` contains only 3 and primes congruent to 2 modulo 3, and `J` contains only split primes. Set `c=3` if `3|W` and `c=1` otherwise. Then

```
J > [4p² / (c²(1+3p))] I^5.                                   (6)
```

`rational_bound` proves (6) and `rational_split_prime` forces a split prime in the denominator. [Kernel proof](../lean/RationalGapDenominator.lean)

To prove this, multiply the roots by `W`, so that all gaps acquire a factor `W³`. For every prime dividing `W` some scaled root is a unit, by its minimality. All scaled roots are units at that prime since their cubes agree there. The distinguished `p` also has this property when `p∤W`, by its gap valuation one. Using just `p` and the primes of `I` in (3) gives `F(H_i), F(V_j) ≥ p I³/c` for all adjacent gaps of the scaled grid. The outside mixed difference is at least `4p² I^6/c²`. It is less than the cube root of the scaled outside horizontal gap, namely `W ((1+3p)^3−1)^(1/3) < W(1+3p)`. This gives (6). In particular a rational realization cannot have `J=1`: if `3∤W` the coefficient on the right exceeds one, and if `3|W` the additional factor `I^5 ≥ 3^5` suffices.

When `G=1`, (3) gives only the strict integrality of the mixed differences. Formula (2) still holds in this case, but its norm classes need not be trivial individually. A general descent would require a global source of further prime factors in the positive mixed differences or a way to control the unbounded split part in (6).

[Exact checks](../evidence/global_descent_checks.py) verify the polynomial identity by interpolation, all 81 rectangle phase assignments at each of 7, 13, 19 and 31, and the exponent formulas at 2, 3 and 5. Run `python3 -B global_descent_checks.py` from this directory.

For any finite set of primes and any integer offsets, a single positive rational
base `1/W³` makes every translated offset a cube in every specified local field.
The denominators `W` can be taken arbitrarily large. Distinct offsets stay distinct,
and nonnegative offsets give positive rational values. [Kernel proof](../lean/FixedGapLocal.lean)

## A denominator bound with at most two split primes

Fix all four adjacent gaps to positive integers and suppose that
adding them to some common base produces nine distinct positive
rational cubes. Let `T` be the sum of the four gaps, the full cube
span, and `W` the least common denominator of the nine roots. Write
`W=I S` where `S` uses the primes congruent to 1 modulo 3 and `I`
uses the others, including 3. Put `c=3` if `3|W`, and `c=1` otherwise.
The scaled integral roots have span strictly less than `W T^(1/3)`,
by `(y−x)^3<y^3−x^3` for positive `x<y`.

For each `p^e || W`, all nine scaled cubes agree modulo `p^(3e)`.
At least one scaled root is a unit by minimality of `W`, hence all
are units. For `p≡2 mod 3` all the roots agree modulo `p^(3e)`,
since the cube map on units is injective. At `p=3`, equality of unit
cubes modulo `3^(3e)` gives equality of roots modulo `3^(3e−1)` by
the difference-of-cubes valuation. Thus all nine roots agree modulo
`I^3/c`. At a split prime `p` they occupy at most three residue
classes modulo `p^(3e)`, because their ratios are cube roots of unity
modulo that prime power. At least three of the nine share one of
those classes. Combining with the common modulus `I^3/c` gives

```text
8 I^3 < c W T^(1/3),
2 I^3 (p^e)^3 < c W T^(1/3)   for every split prime power p^e || W.
```

In particular, if `W` has at most two split primes, write `W=I A B`
with `A≥B`, where `A,B` are the split prime powers, padded with ones.
For at least one split prime the second bound gives
`2 I² A² < c B T^(1/3)`, hence `2 I² A < c T^(1/3)`. This bounds
`W` by `c² T^(2/3)/4`. With no split primes the first bound is stronger
and gives `8 W² < c T^(1/3)`. Thus these denominators can be enumerated
exactly, after which any base must occur in a positive integer pair
of the already fixed scaled gap.

The Vandermonde product of the nine scaled roots also gives a
condition with no restriction on the split primes. It has 36 factors.
Each inert prime power divides all 36 root differences to the power
three, with the one-power loss at 3. At a split prime the three
residue classes account for at least nine equal-residue pairs, since
the sum of their three `binom(size,2)` is minimized at `(3,3,3)`.
Consequently the product is divisible by `I^108 S^27/c^36` and is
strictly below `W^36 T^12`. Simplifying gives `I^8 < c^4 S T^(4/3)`.

For the published eight-cube configuration the two pairs of adjacent gaps are
`(240597,1147627)` and `(4118877,231536907)`, with `T=237044008`.
For 21 specific primes there is no translate of these offsets modulo that prime
consisting of nine cubes. In any rational completion, the least common denominator
of the roots must therefore be a multiple of their product,
`1440089504613844538810842192961420432132281485001`. The proof already
excludes at most two split primes using 31, 37 and 73. A search had previously
tested 210 denominators and 455 starting pairs. The modular theorem applies at
every denominator size. [Kernel proof](../lean/NoCubeTranslate.lean) · [Earlier search](../evidence/bounded-denominators.log)

## Three split primes when the rows or columns are separated

Suppose each vertical adjacent gap exceeds the full horizontal span,
or the analogous condition holds after transposition. Then the sorted
root values form three consecutive blocks, one per row. If the least
root denominator `W` has exactly three split primes, it satisfies

```text
W < 3c T^(2/3).
```

Use the notation of the previous section. At each split prime power
`A=p^e`, label the nine roots by their three residue classes modulo
`A^3`, equivalently by their cube-root-of-unity phases relative to
one unit root. Suppose two cells have equal labels for two split
prime powers `B,C`. Their positive root difference is at least
`I^3 (BC)^3/c`. The single-prime spacing bound for the third power
`A` gives `2 I^3 A^3 < c W T^(1/3)`. Multiplying those two bounds,
and using `ABC=W/I`, gives `W < c² T^(2/3)/(2 I³)`, which is already
stronger than the claimed bound.

Otherwise every pair of label columns gives all nine pairs of
symbols exactly once. Arrange the cells by their first two labels.
The third labels form a Latin square of order three. Permuting
labels makes it the addition table of `Z/3`: after normalizing the
first row and column there is only one Latin square of order three.
The triples `j=i+k mod 3` for `k=0,1,2` partition the cells into
sets that each use all three phases at each of the three primes.

Subtract the least scaled root from every scaled root. For each of
the three triples, its sum and its sum of squares are congruent to
the corresponding sums of the other triples modulo `W³/c`. At each
split prime the unshifted sum and sum of squares vanish modulo the
cubed prime power, because both the three cube roots of unity and
their squares sum to zero. The common shift preserves equality of
the sums. At all other primes the shifted roots are individually zero
modulo `I³/c`. If `W ≥ 3c T^(2/3)`, the difference between any two
of these sums, or of their sums of squares, is strictly smaller than
`W³/c`. Indeed all shifted roots lie in `[0,W T^(1/3))`, and each
triple has three terms. The first and second power sums would
therefore be equal as integers.

Such a partition is impossible when the rows are separated. If the
triples have the same root sum `s` and the same sum of squares, they
have the same second elementary symmetric function `p`. Each is the
root set of `X³−sX²+pX−q` with a different constant `q`. The two
critical points of `X³−sX²+pX` split the nine ordered roots into
three consecutive blocks, with one root of each triple per block.
As `q` increases, the smallest and largest roots increase and the
middle root decreases. Thus the triples with least and greatest `q`
use the two extreme columns in rows zero and two in the same order
and in row one in the reverse order. Equality of their sums would
say that the full horizontal root increment in row one equals the
sum of those in rows zero and two. Strict concavity of cube root
makes the increment in row zero larger than in row one, a
contradiction.

For exact enumeration one may also use `2 I² < c T^(1/3)`,
because `A²≥BC` for the largest split prime power. The spacing
bound `2 I³ A³ < c W T^(1/3)` and the bound on `W` give
`2 I³ A³ < 3c²T`, bounding every split prime power before forming
denominators.

For the published eight-cube shape, the rows are separated. Exact
enumeration adds 9,314 possible denominators with exactly three split
primes to the previous 210. All 22,639 positive starting pairs were
tested, and none gives nine cubes. [Output](../evidence/bounded-denominators-three.log)

The argument also applies to any three chosen split prime powers,
with `R` the product of the remaining split prime powers. In the
collision case the product bound becomes
`W < c² R³ T^(2/3)/(2 I³)`. In the orthogonal case the common modulus
for the moment differences is `W³/(c R³)`. Thus in either case
`W < 3c R³ T^(2/3)`. With four split primes choose the three largest
powers, so `R ≤ (W/I)^(1/4)`. This gives the unconditional bound
`W I³ < (3c)^4 T^(8/3)` for separated rows. The four-prime case is
bounded by this inequality and was not enumerated.

## A two-prime argument for arbitrary gap shapes

For any fixed positive integral gap tuple of span `T`, there is a
stronger bound independent of the ordering of its nine entries:

- With at most four split primes in `W`, one has `W < 9 T^(2/3)`.
- With at most five split primes in `W`, one has `W < 243 T^(5/3)`.

Use `W=I S` and `c` as above. Write `x_ij` for the nine scaled
integer roots, and `δ < W T^(1/3)` for their span. The cases with
fewer than two split primes already follow from the spacing bound.
For the other cases let `A,B` be the two largest split prime powers
in `W`. Set `M=I³(AB)³/c` and `N=W³/c`.

Suppose first that `M ≥ 3 W T^(1/3)`. The pair of phase labels at
`A,B` distinguishes all nine roots: two roots sharing both labels
would differ by a nonzero multiple of `M`, which exceeds their span.
We may thus index the roots by their two labels `(i,j)` in
`(Z/3)^2`. For the three triples defined by `j−i=k`, the sums of
roots are congruent modulo `M` and hence equal, because each triple
uses one of each phase at both primes and all roots agree modulo
`I³/c`. The difference of two sums has absolute value at most
`3δ<M`. The same holds for the three triples `j+i=k`.

Equality of the sums of two such triples also forces equality of
their counts of each phase at every other split prime `p^e || W`.
Indeed let `d_0,d_1,d_2` be the differences of their counts, with
`d_0+d_1+d_2=0` and `∑|d_i|≤6`. Dividing the congruence of sums by
the common phase unit shows `d_0+d_1ω+d_2ω²=0 mod p^(3e)` for a
primitive cube root of unity `ω` modulo that power. The integer
Eisenstein norm of `d_0+d_1ζ+d_2ζ²` is therefore divisible by
`p^(3e)`. It is at most 36, while `p^(3e)≥7³`. It must be zero,
so `d_0=d_1=d_2` and all three vanish. Thus the sums of squares
are congruent modulo every split prime's cubed power as well as
modulo `I³/c`. This also holds for squares after subtracting the
least root from every entry, since the sums of roots are equal.
If `W ≥ 3 c T^(2/3)`, the differences of these centered square
sums have absolute value at most `3δ²<N`. They are therefore zero,
for both triple partitions.

For arrays on `(Z/3)^2`, the constants and the four spaces of
zero-mean functions of `i`, `j`, `j−i` and `j+i` are mutually
orthogonal under the sum-of-products pairing. Any two of the
four linear forms give each ordered pair of labels once, and
the dimensions are `1+2+2+2+2=9`. Equal sums over the fibers of
`j−i` and `j+i` therefore force an array to be additive in `i,j`.
Applied to the shifted roots and their squares, this is impossible.
If the shifted roots are `a_i+b_j`, their square array has a mixed
difference `2(a_k−a_i)(b_l−b_j)`, which is nonzero by distinctness.

It remains to verify the numerical thresholds. With at most four
split primes, `AB≥S^(1/2)`, hence `M≥I^(3/2)W^(3/2)/c`. The first
threshold follows from `W I³ ≥ 9c² T^(2/3)`. If `3∤W`, then
`W ≥ 9 T^(2/3)` implies both thresholds directly. If `3|W`, then
`I≥3`, so the same lower bound on `W` implies both thresholds too.
For at most five split primes use `AB≥S^(2/5)`, giving
`M≥I^(9/5)W^(6/5)/c`. The sufficient inequality is then
`W I^9 ≥ (3c)^5 T^(5/3)`. Since `I^9≥c^5` and `T≥1`,
`W≥243 T^(5/3)` would meet it and the square-sum threshold.
Both alternatives contradict distinctness.


## Checks for the published gap tuple

For exactly four split primes the bound and largest-prime spacing
test give 3,079 candidate denominators. All 8,959 positive starting
pairs failed to give the nine cubes. [Output](../evidence/four-split-denominators.log)

A separate local check is stronger for this tuple. If a prime `p`
does not divide `W`, each unscaled root reduces modulo `p`. The
base cube residue must then belong to the intersection of the nine
sets `{cube−offset mod p}`, one for each fixed offset. Testing every
split prime below 2,000 gives an empty intersection at 92 primes,
whose 265-digit product must divide `W`. [Sieve](../evidence/gap_denominator_modular.py)
· [Prime list](../evidence/gap-denominator-modular.log)

The [rank-zero proof](eight_cube_gap_exclusion.md) excludes the fixed
tuple in full, without a denominator restriction.
