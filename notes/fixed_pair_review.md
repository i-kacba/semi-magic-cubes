# Review of the fixed-pair and fixed-corner arguments

An independent review of [the fixed-pair proof](fixed_pair_sections.md) and
[the fixed-corner extension](fixed_corner_elliptic_curves.md) found no gaps.
Both theorems hold as stated. Neither restricts individual rational
completions unconditionally. The algebraic identities, local expansions and
curve data are rechecked by `fixed_pair_review_checks.py` (sympy and PARI),
which reports all checks passed.

```text
python3 -m venv /tmp/fpr-venv && /tmp/fpr-venv/bin/pip install cypari2 sympy
/tmp/fpr-venv/bin/python -B fixed_pair_review_checks.py
```

## Fixed-pair proof

- **Twist descent.** Over `F=Q(ζ)` the cocycle argument of the generic note
  gives `δ∘g=g`, so `(δ-1)g=0` and `g=0`, because `δ-1` is a nonzero isogeny.
  A rational `a/d` that is a cube in `F` is a cube in `Q`, since `[F:Q]=2`.
  The `Q`-endomorphisms are `Z`, so `f=σ_s∘([n]+T)` and `c=n/s`.
- **Derivative multiplicities.** `dU/3ω=x²y²` and `dV/3ω=c z1²z2²` are
  regular wherever `U,V` are, and their sum is `dh/3ω`, of order exactly
  `m-1`. The substitution error `V-(α-U)=h` has order `m`. The discriminant
  of `D` equals `16αβ(α+d)(β+d)>0`, so its roots are negative reals, and
  `G` has at most one root of multiplicity two. Since `U` is unramified off
  `0,-d,∞`, every regular zero of `h` is triple and lies over that root.
- **Common poles.** The expansions `U=-τ⁻³-d/2+O(τ³)` and
  `V=-c⁻³τ⁻³+a/2+O(τ³)` hold, with the latter following from `V=z2³+a`.
  Cancellation needs `c=-1`, and then `h=(a-d)/2-α<0`. The counts `|n|=1`
  for `c≠-1` and `|n|≤2` for `c=-1` follow because every zero and pole of
  `h` has order exactly three, so their numbers of points agree. The proof
  uses this without saying it.
- **Elliptic quotient.** The chain `D(-1/u)=0 → v²=r⁶-r³+1 →
  w²=(S-2)(S³-3S-1) → Y²=X³-21X+37` was checked symbolically. Cremona's
  table lists `[0,0,0,-21,37]` as 324a1 with rank 0 and torsion 3. PARI
  agrees, with conductor 324, 2-descent rank bounds `0,0` and analytic rank 0.
  The case `|n|=2, c=-1` reduces to `4T²+36T-49=0`, whose discriminant
  `2080` is not a square.

## Fixed-corner extension

- **Common quotient.** `Hom(C0,E_d)⊗Q` is one-dimensional over `Q(ζ)`, so
  coprime `p,q` and the Bézout map `χ` exist. Since `χ` is étale, the orders
  of `h` on the middle curve stay divisible by three. `K_b` is the set of
  points at infinity, which is `ker(1-ζ)`, and both cube coordinates are
  invariant under it.
- **Counting.** On a target quotient, the derivatives over a non-branch value
  are `D,ζ⁻¹D,ζ⁻²D`. Cancellation fixes `j-i mod 3`, which leaves at most
  three pairs. `ker p ∩ ker q=0` makes each pair come from at most one point
  and allows at most one common pole. The normalization `p/q=m/n` holds
  because `(p/q)³=c³s³>0`. The bounds `m=n=1` (for `c³≠-1`) and
  `(2,1),(1,2)` (for `c³=-1`) are correct.
- **Degree-one deck groups.** `g_U` and `g_V` each fix the unique pole of
  their function. Automorphisms with the same multiplier that agree at one
  point are equal. The point `P` is not fixed, because `U_0` is not a branch
  value. Both branches are therefore sound: `g_U=g_V` gives three zeros and
  at most two poles, while `g_U≠g_V` gives at most one zero and two distinct
  surviving poles.
- **Degree-two cancellation.** The pole set of `U` is the origin, so it is
  the common pole and the second map is a homomorphism `σ_s∘[2ζ^k]`. The
  factor `ζ^k` only changes `s` by a cube root of unity. The formula
  `x([2]P)=y(U+2d)/(2U+d)` was checked, as were the numerator cubic, its
  value `-27/2` at `u=-1/2`, and `B²-3AC=1296`. The limit at `u=∞` is
  `-(9/2+T)`, which matches `(a-d)/2-α`. The transposition to `(2,1)`
  preserves positivity, ordering and distinctness.
- **Scope.** The fixed-corner theorem implies the fixed-pair theorem, since a
  `Q(E_d)` section is a genus-one curve on the surface. It also implies the
  two-fixed-rational-pairs paragraph of the
  [generic classification](generic_pair_sections.md).

## No unconditional restriction on rational completions

The completion surface `S` is the normal triple cover `z³=y³+z1³-α` of
`A=E_d×E_a`. It is branched along `{U+V=α}` with `L=O(H1+H2)` ample, so
`K_S=π*(2L)` and `S` is of general type. Its irregularity is two. The
eigensheaves `L⁻¹,L⁻²` have no `H¹` on an abelian surface. The branch curve
has nine ordinary triple points over the points at infinity, which give
simple elliptic singularities. Their nine adjoint conditions on `H⁰(L²)` are
independent, since evaluation on a three-by-three grid is surjective. The
resolution therefore also has `q=2`. Its Albanese image is all of an abelian
surface isogenous to `A`, so Faltings' theorem on subvarieties of abelian
varieties says nothing.

Under the Bombieri–Lang conjecture for `S`, rational points lie on finitely
many curves. Faltings' theorem handles the curves of genus at least two, and
the fixed-corner theorem excludes genus at most one outside the
repeated-entry locus. So each fixed positive rational two-by-two block would
have only finitely many completions with distinct entries. This conditional
finiteness is not uniform in the block, so it does not bound the problem.
Positive pairs on both `E_d` and `E_a` are nontorsion, as shown in
[the single-gap note](single_gap_limits.md). Both curves therefore have
positive rank, and the genus-10 fibration gives no unconditional finiteness
either.
