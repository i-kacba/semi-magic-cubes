# Sumsets in cubes: literature check and a sign-free bridge

**Outcome.** We found no theorem that bounds by 2, unconditionally, the number of rationals
`t` with `t, t+p, t+q` all positive cubes. That bound would exclude every 3-by-3 additive
grid `A+B` of distinct positive cubes, with `|A|=|B|=3`. We also found no theorem that forces
one of the six gaps of a primitive grid below `10^13`. This is a statement about the sources checked below, not a claim about the whole
literature. Every unconditional sumset-in-powers bound we found grows with the height `N`,
so its quantifiers give nothing for three-element sets. The bounds we found that do not grow
with height are conditional with unspecified constants, depend on the Mordell–Weil rank, or
require a rank hypothesis and allow thousands of points. The proposed bridge is a sign-free
two-row bound. It was stress-tested on 1,704,812 signed two-row seeds, each completed exactly
with no root bound. No counterexample was found.

## What the checked sources prove, and why they do not decide the grid

The follow-up verifies the Elsholtz–Wurzinger asymmetric bounds, the recent convex-set results, and what one grid would contribute to an average over all offsets. It also checks the scope of homothetic amplification and a corner unit equation. [Follow-up and pinned Lean](WholeSquareSumsetAmplification.md)

Here `C_{p,q}: Y³−X³=pW³, Z³−X³=qW³` is the genus-10 curve whose positive affine points are
the rows `t, t+p, t+q` ([README](README.md#equivalent-search-for-three-translated-triples)).
Rows marked † were checked against the source text, or the arXiv abstract where stated, in
this pass. The other rows give standard statements or quotations, as marked.

| Result | Hypotheses and conclusion as stated | Why it does not decide the grid |
|---|---|---|
| [Gyarmati–Sárközy–Stewart 2003](https://doi.org/10.1023/A:1024545026029), Thms 1–2 † | `V_K={z^k : z∈ℕ, 2≤k≤K}` and `V` is the set of all powers with `k≥2`. Let `A⊆{1,…,N}`, with `a+a'∈V_K` (Thm 1) or `a+a'∈V` (Thm 2) for all distinct `a,a'∈A`. Then `\|A\|<c₁e^{46K}log N` (Thm 1), or `\|A\|<c₂(log N)^{48}` (Thm 2). | These concern `A+A` with distinct summands, and the bounds exceed 3 once `N` is moderately large. |
| Gyarmati 2001 (Acta Arith. 97), quoted in [Bremner–Elsholtz–Ulas §1](https://arxiv.org/abs/2604.05459), not checked against the original | `A+B ⊆ squares ∩ [1,N]` gives `min(\|A\|,\|B\|) ≤ 8 log N`. | It is about squares, and it gives nothing at size 3. |
| [Croot–Mao–Yip 2026](https://arxiv.org/abs/2603.14654), Lemma 6.13 † | Let `A₁,A₂⊆[N]` and `a₀≥0`, with `a₀+A₁+A₂` inside the `k`-th powers and `2≤k≤3log(a₀+N)`. Then `\|A₁\|≤L₁log log(a₀+N)` or `\|A₂\|≤(log(a₀+N))^{L₂}`, for absolute constants `L₁,L₂` that are not specified. | `\|A₁\|=\|A₂\|=3` contradicts this only when both right-hand sides are below 3, which bounds `a₀+N`. It never excludes small sets at large height. |
| [Hegyvári–Sárközy 1999](https://doi.org/10.1023/A:1009883404485); [Dietmann–Elsholtz II](https://arxiv.org/abs/1207.1461) † (abstract); [Dietmann–Elsholtz 2015](https://arxiv.org/abs/1510.05260) | A Hilbert cube `a₀+{0,a₁}+…+{0,a_d}` inside the squares in `[1,N]` has `d=O((log N)^{1/3})` (Hegyvári–Sárközy, as quoted by later papers). II improves this to `d=O(log log N)` (abstract). For perfect powers, `d≪(log N)²` (Dietmann–Elsholtz Cor. 1.6, as quoted by Croot–Mao–Yip). | A 3×3 grid is not a Hilbert cube, since each Hilbert-cube summand has two elements. A two-dimensional Hilbert cube of cubes is a taxicab rectangle, and these are plentiful. |
| [Dujella–Elsholtz 2013](https://doi.org/10.1007/s10474-013-0334-8), quoted from [Bremner–Elsholtz–Ulas](https://arxiv.org/abs/2604.05459) | For every large `N` some three-element `A` of positive integers has `B⊆[0,N]` with `\|B\|≫(log N)^{15/17}` and `A+B` inside the squares. Bremner–Elsholtz–Ulas show there are infinitely many three-dimensional Hilbert cubes in the squares. | For squares, three translates give an elliptic curve. For cubes the elliptic case is `\|A\|=2`, with unbounded `\|B\|` ([single_gap_limits.md](single_gap_limits.md)). `\|A\|=3` gives genus 10, which neither paper treats. |
| [Alon–Angel–Benjamini–Lubetzky](https://arxiv.org/abs/0905.0135), Theorem 2 and Corollary 4 † | `F_k` is the maximum number of integers `x` with `A+x` inside the squares, over `k`-element `A⊆ℤ`. They show `F₃=∞`. Corollary 4 assumes Bombieri–Lang. | This is the square analogue of our problem. The cube version asks whether three translates of some three-element set can all be cubes. Bombieri–Lang via [Caporaso–Harris–Mazur](https://doi.org/10.1090/S0894-0347-97-00195-1) bounds that count by an unspecified constant, not by 2. |
| [Shkredov–Solymosi 2021](https://arxiv.org/abs/2005.11559), Conj. 4 and Thm 14 †; [Cilleruelo–Granville 2007](https://arxiv.org/abs/math/0608109), as quoted by Bremner–Elsholtz–Ulas | Conjecture 4 is a uniformity conjecture: if `y^k=f(x)` has genus `g≥2`, it has at most `BL_g` rational solutions. Theorem 14 bounds square sums for `5≤\|A\|≤\|B\|` under this conjecture. Cilleruelo–Granville use the corresponding Bombieri–Lang consequence for sextic `f`. | Each row maps to a point of the genus-2 quotient `h²=v⁶+(4q−2p)v³+p²` (README), and distinct rows map to distinct points because `x=(h+v³−p)/2`. So Conjecture 4 bounds the rows by `BL₂`. That is conditional, and `BL₂` is unknown. |
| [Dimitrov–Gao–Habegger 2021](https://arxiv.org/abs/2001.10276) † (abstract); see also [Kühne 2021](https://arxiv.org/abs/2101.10272) | For a curve of genus `g≥2` over a number field of degree `d`, the number of rational points is bounded unconditionally in terms of `g`, `d` and the Mordell–Weil rank alone. The main theorem has the shape `c(g,d)^{1+rank}`, which was not re-checked here. | The quotients that forget `Z`, `Y` or `X` give `E_p`, `E_q`, `E_{q−p}`. Their invariant differentials pull back to distinct characters `(ζ,ζ,1)`, `(ζ,1,ζ)`, `(1,ζ,ζ)` of the `μ₃³` action. So the three are independent isogeny factors of `J(C_{p,q})`, even when two of `p,q,q−p` share a cube class. A positive row gives each of them positive rank, so `rank J≥3`, and the rank varies over the family. No value of `c(10,1)` is given. |
| [Katz–Rabinoff–Zureick-Brown 2016](https://arxiv.org/abs/1504.00694); survey [Thm 1.11](https://arxiv.org/abs/1606.09618), as stated in the survey | If a genus-`g` curve over `ℚ` has Jacobian rank `≤g−3`, then `#C(ℚ)≤84g²−98g+28`. | For `g=10` the bound is 7,448, and `rank J(C_{p,q})≤7` is not known in general. |
| [Darmon–Granville 1995](https://doi.org/10.1112/blms/27.6.513), standard statement | For nonzero integers `A,B,C` and `1/p+1/q+1/r<1`, the equation `Ax^p+By^q=Cz^r` has finitely many solutions in coprime integers. | A single gap equation `Y³−X³=pW³` has signature `(3,3,3)`, where `1/3+1/3+1/3=1`, so the theorem does not apply. Rectangle equations `a³+d³=b³+c³` have four terms and lie outside its scope. |
| [Bennett 2001](https://doi.org/10.1515/crll.2001.044), Thm 1.1 † | For integers `a,b` with `ab≠0` and `n≥3`, `\|ax^n−by^n\|=1` has at most one solution in positive integers. Earlier exceptional ranges, such as `b=a+1`, are covered by this theorem. | It needs right-hand side 1. Grid gaps are never units ([prime_power_gaps_exclusion.md](prime_power_gaps_exclusion.md)). The README's diagonal cubics `aA³+bB³=cC³` reach this form only when `cC³=±1`. |
| [Bombieri–Schmidt 1987](https://doi.org/10.1007/BF01405092), standard statement | For an **irreducible** binary form `F` of degree `n≥3`, the primitive solutions of `F(x,y)=h` number `≪n^{1+ω(h)}`. | `x³−y³=(x−y)(x²+xy+y²)` is reducible, so the theorem does not apply. For this form the elementary divisor identity gives at most `2·#{δ \| p : δ³≤4p}` integer solutions of `y³−x³=p`, which also grows with `p`. |
| [Rome–Yamagishi 2024 (v2)](https://arxiv.org/abs/2406.09364), Thm 1.3 and (1.1) † | Magic squares here have distinct positive entries, with equal rows, columns **and both diagonals**. An `n×n` magic square of `d`-th powers exists for all `n≥n₀(d)`, with `n₀(d)=4min{2^d,d(d+1)}+20` for `3≤d≤4`. So `n₀(3)=52`. They also note earlier existence results for cubes when `n` lies in certain congruence classes. | Nothing at `n=3`, and the semi-magic `3×3` case lies outside their definition. A `3×3` magic square of cubes, with diagonals, is impossible ([Boyer](http://www.multimagie.com/English/SquaresOfCubes.htm)). |
| [Boyer, multimagie](http://www.multimagie.com/English/SquaresOfCubes.htm); [Morgenstern 2013](http://www.multimagie.com/English/Morgenstern21.htm) | The problem is listed as open. A search excluded all roots below `10^6`. | This is the status record. |

**What local solubility rules out, and what it does not.** For every modulus `m`, the README
gives nine distinct integers `1+3m(i+3j)` forming an additive grid
([README](README.md#local-conditions-and-rational-completion)). Each is a cube in `ℤ_ℓ` for
every prime `ℓ | m`. Their residues modulo `m` all coincide; no claim is made about nine
distinct residues, which is impossible for `m<9`. Consequently a test that only looks at the
residues of the nine entries modulo a fixed modulus, chosen independently of the grid, cannot
exclude every grid. This says nothing about arguments whose moduli or counting depend on the
height, or about global methods such as uniform Mordell bounds, Chabauty, or Padé
approximation. The sieve-based results in the table (Gyarmati–Sárközy–Stewart, Croot–Mao–Yip,
Dietmann–Elsholtz) have the form "size at most `f(N)`" with `f(N)→∞`. With `|A|=|B|=3` their
quantifiers give nothing, but that does not rule out a different height-dependent sieve.

**The `10^13` question.** Asking that every primitive grid have some gap below `10^13` is a
statement about configurations of three rows. It asks for much less than a height bound on
every rational point of every `C_{p,q}`: only one gap per grid has to be small. We found no
theorem of either kind. For fixed integers `p,q` the integral rows are bounded effectively by
the divisor identity (README). The gaps are not fixed in advance, though, so this gives no
bound across grids.

## Bridge SF2: a sign-free two-row bound

**Conjecture SF2.** For all nonzero rationals `p≠q`, the set
`T(p,q) = {t∈ℚ : t, t+p, t+q are cubes of nonzero rationals}` has at most two elements.

*SF2 implies the negation of the target.* A positive grid gives three distinct positive
`t∈T(p,q)`. *Equivalent form.* SF2 holds exactly when no 3×3 additive grid of nonzero
integer cubes of either sign exists, since scaling clears denominators. Three distinct rows
force nine distinct entries. A coincidence `t₁+u=t₂+v` with `u≠v` makes `t₁+v, t₁+u, t₂+u` an
arithmetic progression of distinct nonzero cubes. The only rational solutions of
`x³+z³=2y³` are `x=y=z` or `y=0`, so this is impossible
([Darmon–Merel](https://doi.org/10.1515/crll.1997.490.81)).

*Why this bridge.* Descent, Chabauty, the Mordell–Weil sieve and the uniform-bound theorems
above count all rational points, whatever their signs. A uniform bound of 2 obtained from them
alone, for every `C_{p,q}`, would be exactly SF2. A single signed grid would refute SF2. Every
uniform proof of the target would then have to use positivity, that is, the real place. A
curve-by-curve computation that finds all points could still exclude the positive ones.

**Lemma (reflections).** Call two rows *reflected* if one shared pair `(x,y)` reappears as
`(−y,−x)`. Equivalently `t₁+t₂ ∈ {−p, −q, −p−q}`. In a signed grid, at most one pair of rows
is reflected. *Proof.* Two reflections through a common row, in distinct gaps, put three
nonzero distinct cubes in arithmetic progression:
- gaps `p,q` force `t₁−(q−p), t₁, t₁+(q−p)`;
- gaps `p, q−p` force `t₁−(q−p), t₁+p, t₁+p+q`;
- gaps `q, q−p` force `t₁+q−p, t₁+q, t₁+q+p`.

Two reflections in the same gap would make two rows coincide. Positive grids have no
reflected rows.

### Stress test

[`literature_sumsets.cpp`](../evidence/literature_sumsets.cpp) runs in three modes:

- **Bounded search.** It looks for signed grids with every root satisfying `0<|n|≤R`.
- **`--seeds R`.** It finds every pair of rows, in either orientation, whose six roots are
  bounded by `R`. These are two starts sharing two gaps. It then counts **all** integer rows
  of that gap pair, with no root bound. Write `δ=y−x>0`. Then `δ|p`, `δ³≤4p`, and
  `4p/δ−δ²=3(2x+δ)²`, using the smaller of `p, q−p`.
- **`--pairs`.** It completes the README's positive seed gap pairs over signed rows.

Every completion is checked to contain the bounded rows it started from.
[`literature_sumsets.py`](../evidence/literature_sumsets.py) is an independent brute force over
`|x|≤√p+1`. At `R=150` it reproduces 3,184 seeds and 2,712 reflected seeds, with a maximum of
2 rows. [Full log](../evidence/literature_sumsets.log).

| Run | Result |
|---|---|
| Bounded signed search, `R=12000` | No grid. Among gaps with three bounded starts, 605,397 gap pairs have two rows and none has three. |
| `--seeds 12000` | 1,704,812 two-row seeds, of which 1,492,164 are reflected. Every one has **exactly two rows at any height**. |
| `--pairs` on 6,831 positive seed pairs (from `seeds-20000.txt` and `seeds-partial-20000.txt`) | None gains a negative row. The maximum is 2 rows. |

**Consequence (exact computation, no Lean certificate).** Take any signed 3×3 grid of nonzero
cubes. Every pair of rows has a root with `|n|>12000`, and so does every pair of columns.

**Calibration.** Use a random-cube model in which `m` is a cube with probability
`|m|^{−2/3}/3`. Add this up over all non-row candidates produced by the exact completions:
- the signed seeds predict about **1.20** accidental third rows in total, and the sum already
  reaches 0.95 at `R=150`;
- the positive seeds predict **0.0022**.

Zero were observed. The signed test is therefore about 550 times more sensitive than the
positive seed completion. Still, under the random model the chance of seeing zero is
`e^{−1.2}≈0.30`, so this is weak support for SF2 rather than evidence of a mechanism. The
expectation has nearly saturated: 1.14 at `R=1000`, 1.20 at `R=8000` and 1.205 at `R=12000`.
Under this model, a larger sporadic search adds almost no expected yield.

### Falsifiable predictions for the next agent

1. **SF2.** Any signed grid refutes it. By the calibration above, a larger root bound is a poor
   test. Rational-point methods are better: for example, the README's Mordell–Weil sieve on
   the 212,648 non-reflected signed seeds.
2. **Low-degree signed rational families.** The README's exclusions of lines, conics, plane
   cubics and genus-0/1 completions use positivity. A signed rational family of low degree
   would probably have produced small points in the range searched here, but this is a
   heuristic. No degree bound has been proved.
3. **The dichotomy.** If SF2 is true, a uniform proof for the target may stay sign-blind. If
   SF2 is false, the real place is unavoidable. Then the useful ingredient is the
   positive-cone argument (`u ∈ (λ^{1/3}, λ)`, [README](README.md#local-signatures-of-the-full-equations)),
   not an extra descent.

This is a research note. It contains no Lean proof, and nothing in it is a submission.
