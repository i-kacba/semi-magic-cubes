# A degree obstruction at a common split prime

A fixed nonzero auxiliary polynomial of root degree less than 18 cannot obtain all six cube-gap factors uniformly from independent local cube-root branches. This holds even after imposing all four additive rectangle identities. At degree 18 the threshold can be attained by the six-gap product itself. The argument applies to determinants, their conjugate norms, and integer polynomial combinations of rectangle expressions. [Lean certificates](../lean/CrossAxisDeterminants.lean)

## Why the degree costs 18

Write the cube values on an affine ray as `x_i³=L_i(T)=1+s_i T`, with the nine slopes chosen as row offsets plus column offsets. Take slopes with all six axial gaps nonzero. A cube-root branch through 1 is a unit `r_i(T)` of the formal series ring over a characteristic-zero field containing a primitive cube root ζ. Every branch is independently `ζ^{e_i}r_i(T)`. Reduce every monomial of a polynomial P of root degree d by writing its exponents as `3b_i+a_i`, with `0≤a_i≤2`. The branch expansion is

```
P_e(T) = Σ_a ζ^{a·e} u_a(T) q_a(T),
u_a(T) = ∏ r_i(T)^{a_i},          3 deg(q_a) + Σ a_i ≤ d   (q_a ≠ 0).
```

Indeed each monomial contributes the polynomial `∏ L_i(T)^{b_i}` to its remainder class. For each coordinate, evaluating a quadratic at 1, ζ, ζ² isolates three times each of its coefficients by taking the three Fourier combinations. Iterating over the nine coordinates proves that `T^m` divides *every* branch precisely when it divides every `q_a`. The factors `u_a` are units. Consequently every surviving character satisfies **3m + Σaᵢ ≤ d**. At equality d=3m the only possible character is zero and its coefficient is a constant multiple of `T^m`. The zero polynomial on a ray is excluded from this statement. A generic additive ray can be used to avoid accidental cancellations.

The same conclusion follows from divisibility at a single split prime p at every depth, allowing completely different branch units at different depths. The Fourier combinations over ℤₚ give pᵐʰ dividing each integer qₐ(pʰ). If m≥1, reduction modulo pʰ shows that qₐ(0) is divisible by every pʰ, hence zero. Cancel T from the polynomial and induct on m. This gives Tᵐ dividing qₐ in ℤ[T]. [Theorems `integer_ray_dvd` and `local_degree_barrier`](../lean/CrossAxisDeterminants.lean)

Each of the six gaps has order one on the ray. Uniform credit of Δᵍ requires m≥6g, hence **d≥18g**. For a homogeneous P of degree d, scaling all positive real roots by A≥1 in an upper bound `0<|P|≤C Δᵍ / a^ν` forces **d+ν≤18g**. For ν>0 the two requirements are incompatible for a polynomial nonzero on the ray. This explains why replacing the determinant by a higher-degree numerator alone cannot give this descent. It does not impose a restriction on a branch selected by a global integer grid. [Theorems `degree_equality` and `incompatible_local_and_real_bounds`](../lean/CrossAxisDeterminants.lean)

## Local test with both axes varying

Take row offsets `r=(0,1,3)`, column offsets `c=(0,5,9)`, and positive integer values `y_ij=1+9·13^h(r_i+c_j)` for h≥1. They are distinct, strictly increasing along both axes and every axial gap has valuation h. Since 3 is a primitive cube root modulo 13, each of the nine cells has actual 13-adic cube roots in each of the residues 1, 3, 9. Hensel lifting uses the unit derivative `3x²`. [Theorems `value_grid`, `local_orbit` and `switched_local_units`](../lean/CrossAxisDeterminants.lean)

For the phase matrix with 3 only at positions (1,2) and (2,1) and 1 elsewhere (zero-based indices), replacing any of the nine roots independently by its first or second power gives determinant `−(3^s−1)(3^t−1) mod 13`, with s,t∈{1,2}. All these determinants are units on the *same* local grid at every depth. For row or column switches the finite test covers all 81 arrays normalized to first row and column 1. Every one of the 48 arrays whose interior exponent matrix has rank two over F₃ survives every switch. For mixed powers a raw row or column rescaling can change an individual switch. Restoring relative column phases sⱼ changes the renormalized interior exponent to kᵢEᵢⱼ+(kᵢ−k₀)sⱼ for row powers kᵢ. The column formula is its transpose. Enumerating both pairs of relative phases and the three choices of common corner gives **2,268 out of 19,683 raw arrays** on which every row and column switch is a unit. The explicit witness even permits nine independent powers. [Raw census](../lean/CrossAxisDeterminants.lean) Conjugating both exceptional phases swaps 3 and 9 and leaves both factors nonzero.

## How much a product of twists recovers

Let E range over the 81 normalized phase arrays. The product F of all `det(ζ^{E_ij}x_ij)` has root degree 243. For integer roots F is an integer since its factors are algebraic integers and conjugation permutes them. Multiplying the nine entries independently by cube roots permutes the factors up to row and column units; their combined scalar is one (it is a single cube root raised to 81). Thus F is a polynomial in the cubes.

On the test ray let `x_ij=(1+9T(r_i+c_j))^{1/3}` be the branch through 1. The distribution of the first nonzero coefficient of each twisted determinant is exact over ℚ(ζ), and the leading coefficients are units at ζ≡3 mod 13.

| Order in T | Number of twists |
| ---: | ---: |
| 0 | 50 |
| 2 | 30 |
| 6 | 1 |

The certificate cubes the degree-six approximation `1+3T−9T²+45T³−270T⁴+1782T⁵−12474T⁶` modulo T⁷. It convolves its coefficients at the three slopes picked by each permutation, then takes the alternating sum in the basis 1,ζ for each E. Lower coefficients vanish exactly and the displayed leading coefficient survives mod 13. For T=13ʰ the approximation agrees with the actual untwisted root modulo T⁷: the difference of the cubes is divisible by T⁷ and the quadratic cofactor reduces to 3. Thus the valuations of the 81 factors are their listed orders times h, with no error term. Changing the starting branch translates E and leaves the total at **66h**. [Certificates `matrix_jet`, `first_jet`, `orbit_spectrum` and `full_product_precision`](../lean/CrossAxisDeterminants.lean)

For any multiset of N fixed ordinary twists, average its total order over the 81 possible starting branches. Each summand contributes 66/81, hence some starting branch gives total order at most **22N/27**. The full orbit attains the mean on every branch. This covers products of conjugate pairs and allows arbitrary multiplicities. Only eleven copies of the six-gap valuation fit in the full orbit on this family. [Theorem `twist_minimax`](../lean/CrossAxisDeterminants.lean)

There is an independent real size test. Use the positive real roots of `A³+9(r_i+c_j)`, so the six cube gaps remain fixed. Factoring A out of each entry gives `F=A^243 (C·T^66+O(T^67))` with `T=A⁻³` and C≠0 by the coefficient check. In particular `|F|/A^45 → |C|>0`. The full orbit grows without bound even at fixed gaps. The asymptotic follows by the ordinary real Taylor expansion of the positive cube root at 1; Lean checks the matrix jet, its leading coefficients, and the homogeneous scaling bound. These real roots and the 13-adic witnesses test the two bounds separately.

For the original determinant, a sufficient missing global lemma is a lower bound on the product M of compatible prime powers forcing Δ/M < (729/62) a¹⁵ on every hypothetical primitive grid. Such a bound would have to restrict the joint prime factorizations or phase patterns of **one integer grid**. The all-branch degree obstruction also leaves open arguments using several auxiliaries with different local divisors, or a stronger size bound on a restricted set of real shapes. [Existing determinant inequality](global_descent_determinant.md)
