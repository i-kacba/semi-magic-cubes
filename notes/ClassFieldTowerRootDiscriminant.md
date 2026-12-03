# Class field towers and root discriminants cannot exclude grids

Status tags: **PRIOR** (already in this project or the side vectors), **LITERATURE** (source named; checked only at abstract or snippet level unless stated), **DERIVED** (hand argument), **REJECTED**.

Question: in the regime of large quadratic discriminant and low gcd, do class field tower or root discriminant constraints on the unramified cubic extensions carried by the nine cell marks exclude all primitive grids? Answer: no. Every available inequality bounds the discriminant from below or the 3-rank from above by a multiple of `log|d|`, and the regime in question has `|d|` large. Nothing here is formalized, and no computation was run.

## What was already known

- **PRIOR.** The cell marks `z_ij = (L_ij + √D)/2` have norm `u_ij³`. If the negative grid discriminant is fundamental then `3 ∣ h(D)`. If `gcd(u_ij, L_ij) = 1` for all nine cells, `D < −4` and `4·max u_ij² < |D|`, then `Pic(O_D)` has 3-rank at least three. Rank four is open. Source: side vector `forms`, summary and §§2–5.
- **PRIOR.** The nine classes in `K*/K*³`, `K = ℚ(√D)`, form an additive grid `ζ_ij = a_i − b_j` with `Σa = Σb`, so they span dimension at most four and sum to zero on each transversal. Source: side vectors `forms` §3 and `ideal`.
- **PRIOR.** On 63 eight-cube discriminants with computed class groups, the order-three ideal-root spans have dimensions `0, 1, 2, 3` with counts `20, 18, 19, 6`. Source: side vector `anomaly` §4, computed under PARI's default GRH assumption.

Neither corpus mentions class field towers, Golod–Shafarevich, Koch–Venkov, Odlyzko bounds or Cohen–Lenstra.

## What tower theory adds

- **LITERATURE.** Koch and Venkov: for odd `p`, an imaginary quadratic field whose class group has `p`-rank at least three has an infinite `p`-class field tower.
- **DERIVED.** Hence a grid in the clean imaginary regime with fundamental `D` would give a field `ℚ(√D)` with an infinite Hilbert 3-class field tower. This is a consequence, not a contradiction.
- **LITERATURE.** Every field in an unramified tower over `K` has root discriminant `|d_K|^{1/2}`. The unconditional lower bound for root discriminants of totally complex fields of large degree is `4πe^γ ≈ 22.3`. An infinite tower therefore needs only `|d_K| ≥ 501`.

## Why no inequality can close

- **LITERATURE.** Ellenberg and Venkatesh: the 3-torsion of the class group of a quadratic field of discriminant `d` has size `≪_ε |d|^{1/3+ε}`. This allows 3-rank up to about `(1/3)·log₃|d|`. A grid demands at most four, by the additive class grid. A conflict would need `|d|` below roughly `3¹²`.
- **LITERATURE.** The smallest imaginary quadratic discriminants with 3-rank at least three and at least four are `−3321607` and `−653329427`. So the rank demand only excludes fundamental discriminants below these values.
- **DERIVED.** In the clean regime `|D| > 4·max u_ij²`, and some cell has the largest root `Z` among its four arms, so `|D| > 4Z²`. With `Z ≥ 10⁶` from the exhaustive exclusion this already exceeds both minimal discriminants. The constraints are vacuous exactly where the regime lives.
- **PRIOR, used as evidence.** The eight-cube controls reach span dimension three without a ninth cube. A full grid can add at most one dimension, and fields of 3-rank four exist.

**REJECTED.** Class field tower and root discriminant arguments give lower bounds on `|d_K|` in terms of the 3-rank. They cannot exclude grids of large discriminant, and for small discriminant they reduce to a finite table lookup that the size condition already passes.

## Other global floors checked

- **DERIVED.** Height floors in fields with the Bogomolov property do not apply to the radical descent of the side vector `descent`. Its tower adjoins iterated cube roots, and such towers contain elements like `2^{1/3ⁿ}` of height tending to zero. The marked points on the fixed curve lie over `ℚ(ω, D^{1/6})`, which is abelian over `ℚ(ω)`, but the resulting absolute floor is weaker than the twist bound of order `log|d|` already in use.
- **DERIVED.** Scholz reflection between `ℚ(√D)` and `ℚ(√−3D)` only propagates lower bounds on the two 3-ranks. It gives a contradiction only together with an upper bound on a rank, and none is available.

## References

- H. Koch and B. B. Venkov, *Über den p-Klassenkörperturm eines imaginär-quadratischen Zahlkörpers*, Astérisque 24–25 (1975), 57–67. Statement taken from secondary sources, for example [arXiv:1111.4679](https://arxiv.org/pdf/1111.4679) and [arXiv:1510.00565](https://arxiv.org/pdf/1510.00565).
- J. S. Ellenberg and A. Venkatesh, *Reflection principles and bounds for class group torsion*, IMRN 2007. [Preprint](https://people.math.wisc.edu/~ellenberg/Scholz-submit-july17.pdf)
- C. Bagshaw, M. J. Jacobson et al., *Improved methods for finding imaginary quadratic fields with high n-rank*, Contemp. Math. 796. [Preprint](https://web.maths.unsw.edu.au/~cbagshaw/Paper_High_n_Rank.pdf)
- F. Hajir and C. Maire, *Tamely ramified towers and discriminant bounds for number fields*. [Abstract](https://link.springer.com/article/10.1023/A:1017537415688)
