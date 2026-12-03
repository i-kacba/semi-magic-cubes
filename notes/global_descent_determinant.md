# A determinant carrying the six cube gaps

Use the [additive coordinates](README.md#equivalent-search-for-three-translated-triples) `x_ij³=A_i+B_j`, with the two lists strictly increasing and all roots positive integers. Let `X=(x_ij)`, `D=det X`, `a=x_00`, and

```
Δ = ∏_{i<k}(A_k−A_i) · ∏_{j<l}(B_l−B_j).
```

There is an integer divisor of `D` built simultaneously from all six gaps. It can include primes dividing gaps on just one axis. This complements the [mixed-difference bound](global_descent_mixed_differences.md), which gives an obstruction from the common gap content alone.

## Divisor from compatible roots of unity

For each prime `p≠3` dividing `Δ` at which all nine roots are units, give credit to the following gap factors.

- Credit `p^v_p(A_k−A_i)` for a row pair if `A_k=A_i mod p` and the two root rows are proportional modulo `p`.
- Credit `p^v_p(B_l−B_j)` for a column pair if `B_l=B_j mod p` and the two root columns are proportional modulo `p`.

At 3, if all nine roots are units, credit `3^(v_3(L)−1)` for each of the six gaps `L` divisible by 3. Let `M` be the product of all credited factors. The conditions away from 3 use residue ratios at the linear Eisenstein factors: when the cubes coincide, the ratio of the roots is a cube root of unity. For `p≡2 mod 3` the proportionality condition is automatic for each colliding pair.

For every sorted integer root grid the following bound holds. [Full product](../lean/AllGapDeterminant.lean) · [Real estimate](../lean/RootDeterminantUpper.lean)

```
M | D,         0 < D ≤ (62/729) Δ/a^15.
```

`det_upper_int` proves the upper inequality. For a prime congruent to 2 modulo 3, `inert_credit` proves its full part in the divisibility statement whenever all nine roots are units. At every prime other than 3, `common_residue_credit` gives the same divisibility when all roots share one nonzero residue. The full primewise credit is checked at every prime with unit roots, including the ramified factor at 3. [Other primes](../lean/SplitGapDeterminant.lean) · [Prime 3](../lean/ThreeGapDeterminant.lean) [Upper inequality](../lean/RootDeterminantUpper.lean) · [Prime-by-prime divisibility](../lean/CompatibleGapDeterminant.lean)

For any finite set of unit-root primes congruent to 2 modulo 3, let `U` be the product of their full parts in `Δ`. The kernel proves `U ∣ D` and `729a¹⁵·lcm(36,U) ≤ 62Δ`. The unit hypothesis follows from the gaps if the three offsets along one axis agree modulo the prime and at least one pair differs modulo its cube. [Combined bound](../lean/DeterminantCredit.lean)

In particular `Δ ≥ (729/62)·a¹⁵·lcm(36,M)`, so the ratio `Δ/M` must be at least `729 a^15/62`. The lower bound is meaningful for compatible residue patterns even when the gcd of the six gaps is one.

There is also a bound in terms of the largest root `Z`. Each of the six gaps `L` satisfies `Z⁴ < L³`, so `Z⁸ < Δ`. The three positive terms in the determinant expansion give `D ≤ 3Z³`. Thus every positive divisor `m` of `D`, including `M`, satisfies `Z⁵m < 3Δ`. Each gap is at least `10⁷`, so `Δ ≥ 10⁴²`. When `Z ≤ 175000`, this and `m ≤ 3Z³` imply `(5·10²⁵)m < Δ`. For `Z ≥ 175000`, the same conclusion follows from `Z⁵m < 3Δ`. Hence any proposed family forcing `Δ ≤ (5·10²⁵)M` is excluded at every height. [Kernel proof](../lean/RootHeightCredit.lean)

**Divisibility away from 3.** Fix an eligible prime. Group rows by the pair consisting of `A_i mod p` and the projective class of their root row in the residue field. Group columns in the same way. A pair is credited precisely when it belongs to one group. Within each row group, multiply each row by a cube root of unity in the p-adic integers to make their residues agree componentwise. The required residue ratios have cube one, and each lifts by Hensel's lemma since `p≠3`. Do the same within each column group. Column scaling preserves agreement between rows and row scaling preserves proportionality of columns. The determinant changes by a unit and the entrywise cubes stay fixed.

In a block indexed by one row group and one column group the adjusted roots now have a common residue. Pick a corner with adjusted root `r`, and write the row and column displacements from that corner as `u_i,v_j`, both in `p Z_p`. All adjusted entries in the block are values of the same convergent series

```
f(u,v) = r ∑_{n≥0} binom(1/3,n) ((u+v)/r³)^n.
```

Its cube is `r³+u+v`; Hensel uniqueness identifies the indicated branch. Its coefficients are p-adic integers since the polynomial `binom(t,n)` takes integral values at nonnegative integers, which are dense in `Z_p`, and `1/3∈Z_p`.

Within each row group replace successive rows by their Newton divided differences at the successive row nodes. This divides the determinant by the product of all row gaps internal to that group. Make the corresponding replacement in each column group. In a block the new entries are mixed divided differences of `f`. For any polynomial in `Z_p[u,v]` such differences are in `Z_p`: the divided difference of `u^n` at `k+1` nodes is zero for `n<k`, and otherwise is the complete homogeneous polynomial of degree `n−k` in the nodes. Apply this in each variable. It also applies to the series by taking its partial sums, since a divided difference at these fixed distinct nodes is a finite linear combination of evaluations with fixed denominators. The resulting determinant belongs to `Z_p` after division by *both* products of gaps. This gives all credited valuations at once.

**Divisibility at 3.** Group rows and columns by their respective node residues modulo 3. Two unit cubes congruent modulo 3 agree modulo 9, since a unit cube is 1 or −1 modulo 9. In each block use nodes `U=u/3,V=v/3`, which therefore belong to `3 Z_3`. The unique cube-root branch through the unit `r` is given by

```
r ∑_{i,j≥0} [∏_{t=0}^{i+j−1}(1−3t)] U^i V^j / (i! j! r^(3(i+j))).
```

This is the binomial series for `r(1+3(U+V)/r³)^(1/3)`, convergent on these nodes. Cubing gives the desired values and `Q_3` has no nontrivial cube root of unity. A divided difference of `U^i` of order `k≤2` on these nodes is divisible by `3^(i−k)` for `i≥k`, by the homogeneous polynomial formula above. This cancels the entire denominator of `1/i!` at 3: for `i≤2` it is a unit, while `i≥3` gives `v_3(i!)≤(i−1)/2≤i−2`. The same argument holds for `V`. All the block's mixed divided differences in the scaled variables are integral, and the divided series converges since `i−k−v_3(i!)` tends to infinity. The Newton replacements thus credit the full factor `L/3` for each colliding gap.

**Positivity.** `det_pos_real` and `det_pos_int` prove `D > 0` for every sorted real or integer grid. The kernel proof divides each row by its middle entry. The two remaining coordinates lie on `A·x³ + B·y³ = A+B` with fixed positive `A,B`. The abscissas increase and strict convexity places the middle ordinate above the chord joining the other two. [Lean proof](../lean/RootDeterminantPositive.lean)

An alternative derivation divides row `i` by `(A_i+B_0)^(1/3)`. Put `t_i=1/(A_i+B_0)`, `b=B_1−B_0`, `c=B_2−B_0`. The row becomes `(1,g(t_i),h(t_i))`, where `g(t)=(1+bt)^(1/3)` and `h(t)=(1+ct)^(1/3)`. Here `g` is increasing and

```
h'(t)/g'(t) = (c/b) ((1+ct)/(1+bt))^(−2/3)
```

is strictly decreasing, as `c>b>0`. Thus `h` as a function of `g` is strictly concave. With the three `g(t_i)` in decreasing order, their Vandermonde and their second divided difference of `h` are both negative. Their product is the determinant of the normalized matrix.

**Upper bound.** `det_upper_real` bounds the determinant at every positive real grid and `det_upper_int` uses the integer `SixGaps.gapProduct` directly. The proof gives the coefficient 62/729. [Kernel proof](../lean/RootDeterminantUpper.lean) · [Compilation](../evidence/root_determinant_upper_lean.log)

Perform the real Newton replacements on all three rows and all three columns. The transformed determinant is `D/Δ`. Its `(k,l)` entry, numbered from zero, is the mixed divided difference of `s^(1/3)` of orders `k,l` in the two summands of `s`. The integral formula for divided differences applies once in each variable. It shows that the entry has the sign of the derivative of order `k+l`, and its absolute value is bounded by the maximum absolute value of that derivative divided by `k! l!`. For positive derivative order the maximum is at the smallest possible argument `s=a³`. The entry of order zero is exactly `a`. Thus the signed coefficients multiplying the bounds `(a³)^(1/3−k−l)` are

```
      1      1/3    −1/9
    1/3     −2/9     5/27
   −1/9     5/27   −20/81.
```

Each determinant term has the same factor `a^(3−18)=a^(−15)`. In the determinant expansion the only positive terms have coefficient bounds `40/729,20/729,2/729`. Dropping the three negative terms proves the bound.

## Universal divisibility at 2 and 3

Every integer root array with additive cubes satisfies `36 ∣ D`. If all nine roots are prime to 3, `324 ∣ D`. The kernel proofs use integer row and column operations and require neither ordering nor positivity. The combined inequality with `lcm(36,M)` is `credit_bound` in the full-product proof. [Divisibility proofs](../lean/RootDeterminantDivisibility.lean)

Suppose two rows agree modulo a prime `p` and two columns agree modulo `p`, with `p=2` or `3`. Subtract one row from its partner and one column from its partner. The resulting row and column are divisible by `p`. Their shared entry is divisible by `p²`, as follows. All four roots in that rectangle have a common residue `r`. If `r=0`, divide the roots by `p` and reduce the cube identity modulo `p`; the cube map is the identity there, so the mixed difference of the original roots is divisible by `p²`. Otherwise write each root as `r+pz`. In the cube expansion the linear term is `3p*r²*z`. The quadratic and cubic terms vanish modulo 4 at `p=2` or modulo 27 at `p=3`. Thus the alternating sum of the `z`'s is zero modulo `p`. This gives the required shared-entry divisibility, so a factor `p` can be extracted from each of the row and column.

At 2, the root residues form an additive grid, since cubing is the identity modulo 2. Each axis has three offsets in two residue classes, so both axes provide a repeated pair. At 3, take the cube residues modulo 9 in `{-1,0,1}`. The alternating sums around rectangles lie between −4 and 4 and vanish modulo 9, so they vanish as integers. These centered residues form an additive integer grid and give the root residues modulo 3. The two axis spreads sum to at most two. If either spread is zero, the residue matrix has rank at most one, so `9 | D`. Otherwise both spreads are one, so each axis provides a repeated pair and the preceding argument again gives `9 | D`.

If all roots are 3-adic units, the centered residue grid has only `−1,1` and varies on at most one axis. The sharp lower bound is `3⁵ ∣ D`. The positive integer value table with rows `(1,17,53)`, `(10,26,62)`, `(19,35,71)` has 3-adic cube roots with determinant congruent to 486 modulo 729. If all roots have the same residue modulo 3, the minimum exponent is 9. For sorted integer roots, the old six-gap exponent `e = ∑ max(v₃(L)−1,0)` undercounts the determinant valuation by at least one in every unit grid and by exactly three in the common-residue case. [Sharp bounds and examples](../lean/ThreeUnitDeterminant.lean)

The same positive, strictly ordered integer value grid attains both local determinant minima. Its base is `31917598721`, with row offsets `(0,2103229130184,4113052249663)` and column offsets `(0,590722416648,1239802310647)`. All nine values have cube roots at 2, 3, 7 and 13. The root determinants are 4 modulo 8 and 18 modulo 27 at 2 and 3, respectively. The gap product attains the four exponents 6, 6, 4 and 2 on this same grid. [Kernel certificate](../lean/DeterminantControls.lean)

Write `T` for the span of all nine cube values. If `H,V` are the spans of the two axes, then `T=H+V`, and the product of the two adjacent gaps on each axis is at most one quarter of its squared span. Setting `d=H−V` gives `1024·Δ ≤ (T²−d²)³ < T⁶`, since the axis endpoints have distinct cube values. This part is kernel-checked. `root_det_lower` gives `D ≥ 36`, or `D ≥ 324` when all roots are units at 3. Combining the proved upper and lower determinant bounds, `cube_span_lower` proves `31·T⁶ > 13436928·a¹⁵` in general and `31·T⁶ > 120932352·a¹⁵` in the unit case. [Span and determinant bounds](../lean/SixGapBounds.lean)

## Prime factors forced in the gap product

`six_gap_divisor` proves `2^6 * 3^6 * 7^4 * 13^2 | Δ` for every integral root array with additive cubes. `required_by_square` transfers the result to the upstream problem with a strictly positive quotient. [Universal divisor](../lean/SixGapProduct.lean) · [Transfer](../lean/SixGapBounds.lean)

- At 2, group the axes by the parity of their offsets. If both are constant, all six gaps are even. If just one varies, there is a line of even cubes parallel to the constant axis, so each of its three gaps is divisible by 8. If both vary, choose an equal-parity pair on each axis. Each pair has a line in the other direction where its cube entries are even, giving two gaps divisible by 8.
- For cubes modulo 9 or 7 the centered residues are `−1,0,1`. The rectangle equations hold for these representatives as integer identities, because every alternating sum lies between −4 and 4. The two axis spreads therefore sum to at most two. If both vary, they each have spread one and each axis has a repeated pair. A line in the other direction makes both entries of that pair zero in the residue grid. Hence each repeated gap is divisible by the cube of the prime. If one axis is constant modulo 9, its three gaps are divisible by 9. At 7, a constant axis gives three factors of 7, and the other axis contributes one more if it repeats. If the other axis has three distinct offsets, a line of zeros makes each gap of the constant axis a multiple of `7^3`.
- At 13, put `C={0,±1,±5}`, the cube residues. For any nonzero shift `d`, at most two elements of `C` remain in `C` after translation by `d`. Multiplication by nonzero cubes reduces this check to the three shifts `1,2,4`, with intersection sizes `2,1,2`. Thus if both axes vary, each has at most two residues and contributes a repeated pair. A constant axis contributes three gaps.

The following certified examples have nine distinct positive integer values. Each cell has a cube root in the corresponding `ℤ_p`, and the valuation of the signed gap product equals the lower bound. The root determinant has separate local examples in the preceding section. [Certificates](../lean/SixGapSharpness.lean) · [Exact values](six_gap_sharpness.md)

| Prime | First row of cube values | Row offsets from the first row | `v_p(Δ)` |
| --- | --- | --- | --- |
| 2 | `(513,521,504)` | `(0,−56,63)` | 6 |
| 3 | `(19898,19682,19656)` | `(0,54,514)` | 6 |
| 7 | `(330,351,349)` | `(0,7,−7)` | 4 |
| 13 | `(2179,2192,2183)` | `(0,26,19)` | 2 |

`unforced_all` gives a positive additive integer value grid with nine distinct `p`-adic cube cells and unit gap product for every other prime `p`. The formal proof counts triples of nonzero cube residues for `p ≥ 67` and handles smaller primes separately. The following written argument also allows zero residues. [All-prime proof](../lean/SixGapUnforced.lean)

For `p≠3`, a residue grid with three distinct offsets on each axis lifts to a local grid where `Δ` is a unit. Zero sums are a partial matching since the axis residues are distinct. Lift the column offsets freely. In a matched row, choose the row offset so its zero sum becomes a specified nonzero `p`-power cube. Choose these cubes distinct. In an unmatched row, lift the row offset freely. All sums that were nonzero modulo `p` are unit cubes by Hensel's lemma. Two different unit entries depend on different linear forms in the free offsets: an unmatched row uses its own row parameter, and a matched row uses the difference of the target column parameter and its unique matched column parameter. Their equality gives a proper hyperplane to avoid. The resulting roots are all nonzero and distinct.

Every prime `p≡2 mod 3` with `p≥5` admits the required residue grid since cubing is surjective. At `19,31,37,43` respectively, take the offsets `((0,11,18),(0,1,8))`, `((0,29,30),(0,1,2))`, `((0,28,35),(1,8,10))`, and `((0,41,42),(0,1,2))`. For a prime `p≡1 mod 3` with `p≥61`, the cube set has size `m=(p+2)/3`. Form the bipartite graph of residue offsets joined when their sum is a cube. Each column offset has `m` row neighbors. If every triple of rows had at most two common column neighbors, counting triples at the `p` column vertices would give `p*binom(m,3) ≤ 2*binom(p,3)`. The reverse strict inequality follows from `p^2−56p+100>0`. Thus some three rows have three common columns, giving the residue grid for the lift.

The local lower bounds on `D` and `Δ` can be attained simultaneously at each prime. At 2 and 3 this written argument uses the determinant examples in the preceding section. The examples in the table at 7 and 13 have unit cubes throughout. For the other split primes use residue grids with distinct axis offsets, so the zero pattern is a partial matching. In either case some determinant permutation avoids the zeros. Multiplying each nonzero root independently by a cube root of unity gives a determinant polynomial of degree at most one in each multiplier. It has a nonzero monomial from the chosen permutation, so it takes a nonzero value on the product of the three-element sets of multipliers. Those root choices lift at the unit cells.

For an inert prime `p≥5`, put `d=(2p−1)/3`. Then the inverse of cubing is `z -> z^d` on `F_p`. The `p`-by-`p` matrix with entries `(a+b)^d` has rank `d+1`, by expanding in powers of `a`. The binomial coefficients are nonzero, Vandermonde evaluation in `b` gives all degree-at-most-`d` coefficient vectors, and evaluation in `a` is injective. Hence the matrix has an invertible `3`-by-`3` submatrix. Its distinct offsets and determinant lift to units for `Δ` and `D`.

## Which prime factors must remain

The residual `R = Δ/M` is a positive integer exceeding `5·10²⁵`. At a prime dividing a root it retains the full prime part of `Δ`. At an inert prime where all roots are units it retains nothing. At a split prime where all roots are units it retains precisely the valuations of incompatible colliding pairs. If all roots are units at 3, its 3-part is `3^e` with `e` equal to the number of gaps divisible by 3. In this case the part away from 3 exceeds `(5·10²⁵)/729`. In particular it is impossible for every prime dividing `Δ` to be prime to all nine roots and every split-prime collision to be compatible. [Factorization and exclusion](../lean/ResidualGapProduct.lean)

For a split common prime, congruence of all nine cubes can coexist with phases `x_ij ≡ ζ^(i+j) mod p`. The determinant credits all six gap factors there, although all nine mixed differences are units. Conversely the phases `x_ij ≡ ζ^(ij) mod p` give neither a proportional pair of rows nor a proportional pair of columns. In this case `D` is a unit: its reduction is the Vandermonde determinant on `1,ζ,ζ²`. These phases lift to any prescribed additive entries congruent to 1 modulo `p`. A general contradiction from this determinant would need another arithmetic constraint forcing enough credited factors globally.

[Exact checks](../evidence/global_descent_checks.py) verify the archimedean coefficient, all 81 row-and-column phase classes at a grid of nodes modulo `7^20`, and the 3-adic bound with one and two residue blocks modulo `3^18`.

