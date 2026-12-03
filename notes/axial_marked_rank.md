# Ranks of the axial curves with marked points

Hypothesis under test: in a full rational additive grid, at least one of the six axial curves `E_D: y³−x³=D` (three row gaps, three column gaps) has rank at least 2. Each axial curve carries the marked pairs of the lines that are complete for its two cells, three in a full grid.

**Outcome.** The unrestricted rank hypothesis remains open. On the cube-free twist, two integral marks distinct up to sign extend to a common generator system by Fujita–Nara, Theorem 1.5. If all three marks are integral there, dependence forces a signed secant relation. On a full grid at most one such relation occurs on each axis. These implications also hold under an explicit height window for marks with denominators. [Secant count and hypotheses](WholeSquareAxialSecantCount.md) · [Fujita–Nara](https://doi.org/10.4064/aa168-1-1) All 1,674 eight-cube extensions enumerated at the original integral seed scales have certified rank at least 2 on all six axial curves. Record 2 rescales a seed and has a rank-one axial curve. The other five curves in that example have certified rank at least 2. Two stronger assertions are false at the partial-grid level, by exact records. The useful strengthening is a statement about a single rectangle. It is open, and no counterexample appeared among 5,917 rectangles built with dependent rows. In the rank-one case the mod-3 images of the marked points are governed by local phases. A proof therefore needs global input, such as height bounds.

## 1. Rank one forces collinear 3-descent images

Let `D>2` be cube-free, `K=Q(ζ)`, and use the README model `B²=A³−432D²` with `A=12D/(y−x)`, `B=−36D(x+y)/(y−x)`. The dual 3-isogeny Kummer map of the [descent](README.md#a-second-complete-exclusion-with-rank-two) is `α̂(P)=B−12D√−3`. On a rational pair it equals

```text
α̂(x,y) ≡ ζ·(y−ζ²x)/(y−ζx)   modulo K*³,
```

which the script checks at every place of `S={2,3,primes of D}` for nine points. The rank formula `rank E_D(Q)=dim α+dim α̂−1` has `dim α≥1`, because the torsion point `(0,4D)` of the isogenous curve has the nontrivial class `1/(8D)`. Hence `dim α̂(E_D(Q)) ≤ rank E_D(Q)`. If the curve has rank one, the images of all its marked points lie on one line in `(K*/K*³)⁻`.

In coordinates, `(K*/K*³)⁻` on `S` has basis `ζ` and `λ/λ̄` for the split primes `ℓ=λλ̄` dividing `D`. Take a marked pair in primitive coordinates `(X:Y:W)` with `ℓ∤XY`. It has a phase `t_ℓ∈Z/3` with `Y≡ζ^t X (mod λ)`, as in [the phase lemma](simultaneous_arithmetic.md#3-a-phase-pigeonhole-across-three-rows). The `λ/λ̄` coordinate of `α̂` is `−v_ℓ(D)·t_ℓ`, and the `ζ` coordinate is read at 3. So a rank-one axial curve has a phase matrix of rank at most one: rows are marked points, columns are the split primes of its class plus the 3-adic column. Two marked points with non-proportional phases certify rank at least 2. This is the "modulo 3 independence" test. Phases are local data: at a single prime they can be prescribed freely in a local grid, for instance all trivial. An argument that forces rank 2 through these images therefore needs global information about the primes dividing the gaps.

Simple multiplicity gives no independence. [Record 2](#3-records-against-stronger-assertions) has three positive marked points on the rank-one curve `E_7`. They are `−3G, G, −4G` for `G=(1,2)`, so the third row is the secant `P₂=P₀−P₁` of the first two.

## 2. The tested partial grids

Ranks are certified as follows. Upper bounds come from the 3-isogeny descent of `isogeny_descent.py`, which is unconditional because `K` has class number one. Its slow helpers are replaced by PARI calls. Lower bounds come from marked points proved independent by reduction. If `P,Q` generated a group of rank at most one, then for each prime `m` some `(s:t)∈P¹(F_m)` would put `sP+tQ` in `mE(F_ℓ)` at every good prime `ℓ`. The reduced Tate pairing with `E(F_ℓ)[m]`, `ℓ≡1 mod m`, detects `mE(F_ℓ)`. Images spanning the full dimension therefore prove independence (`m=2,3,5`, `ℓ<3000`). The control rejects `(G,nG)` on `E_7` for `n=2,3,5,6` and `(P,2P)` on `E_91`, and certifies `(P₁,P₂)`, `(2P₁,2P₂)` and `(6P₁,6P₂)` on `E_91`. The descent bound agrees with PARI's `ellrank` on 20 curves and with the analytic rank on the 19 small ones.

- **Two-row seeds.** There are 1,477 gap pairs up to a common cube factor. In 1,476 seeds all four axial curves `E_p, E_{q−p}, E_q, E_v` have certified rank at least 2. The only rank-one curve is `E_q=E_7` in the seed `(3475953241, 21076554688)`, where the descent bound is 1. The three column points on `E_v` have certified rank 3 in 554 seeds and 2 in 923.
- **Eight-cube grids.** Third rows with two cubes come from every integer representation of `p`, `q` or `q−p`. They give 1,674 positive grids with distinct entries. In every one of them all six axial curves have certified rank at least 2. Of the 3,348 axial curves with three marked points, 1,904 have certified rank 3.
- **Root numbers.** None of the 1,674 enumerated eight-cube grids has all six axial root numbers `−1`. By the 3-parity theorem, a curve with root number `+1` and a nontorsion point has `3^∞`-Selmer corank at least 2. The number of `+1` root numbers per grid runs from 1 to 6, with mean 4.3. Among the two-row seeds, 67 have all four root numbers `−1`, and each of them has all four curves of rank at least 2.

## 3. Records against stronger assertions

**Record 1.** Rank at least 3 is not forced by two full rows. The two-row grid

```text
 2³   9³  33³
15³  16³  34³
```

has gaps `721, 35208, 35929` and `3367`, with classes `721, 163, 35929, 3367`. Each of the four curves has two marked points certified independent and descent bound 2, so all four ranks are exactly 2. The three column points on `E_3367` satisfy `(2,15)=(9,16)+(33,34)`. Twenty-one seeds have all four ranks equal to 2.

**Record 2.** An axial curve with three marked points can have rank one inside an eight-cube grid. Start from the unique rank-one seed and add the row from `−4G` on `E_7`. Scaling by 183 gives the integer grid

```text
  118218³               284199³   507642³
  264252³               341295³   528504³
 1813664³   5987127171824175311  1826660³
```

The noncube lies strictly between `1815820³` and `1815821³`. The axial classes are as follows.

| Curve | Class | Marked | Root number | Descent bound | Certified rank | `α̂` rank |
|---|---:|---:|---:|---:|---:|---:|
| columns 0,1 | 3475953241 | 2 | −1 | 3 | 2 | 2 |
| columns 0,2 | 7 | 3 | −1 | 1 | 1 | 1 |
| columns 1,2 | 17600601447 | 2 | +1 | 4 | 2 | 2 |
| rows 0,1 | 49959 | 3 | −1 | 3 | 2 | 2 |
| rows 0,2 | 108692460315721 | 2 | +1 | 4 | 2 | 2 |
| rows 1,2 | 1975256729 | 2 | −1 | 3 | 2 | 2 |

The rank-one curve `E_7` has collinear `α̂` images, as required by §1. Every perpendicular curve has rank at least 2. The hypothesis itself holds here. In the other five curves the `α̂` images alone already certify rank 2.

## 4. One rectangle

Take a rectangle `(a,b;c,d)` with `a³+d³=b³+c³`, row gap `h` and column gap `v`. Its row points `(a,b),(c,d)` lie on `E_h`, and its column points `(a,c),(b,d)` lie on `E_v`. Consider the following statement.

> **(R)** No positive rectangle has dependent row points and dependent column points.

(R) implies the hypothesis for every full grid, and already for every 2-by-2 block. Unlike the hypothesis, it has real exclusion power. It would forbid any row gap and column gap whose classes both have rank one, for instance two classes with descent bound 1. The [rank-zero product obstruction](gap_product_ranks.md) is the analogous statement one rank lower.

**Where counterexamples to (R) live.** Let the row points be dependent, with `h` not of class 1 or 2. Then they are `kG, lG` for coprime `k,l` and some `G=(g₁,g₂)∈E_h(Q)`. Multiplication by `n` commutes with the scalings `E_h→E_{λ³h}`, so `(a:b:c:d)` depends only on `(g₁:g₂)∈P¹(Q)`. Such rectangles therefore lie on a rational curve `C_{k,l}` in the cubic surface `a³+d³=b³+c³`. Dependent columns put the rectangle on a transposed curve `C'_{k',l'}`. A counterexample is a positive rational point of `C_{k,l}∩C'_{k',l'}`, which is finite whenever the two curves differ. The degenerate `Q=−P` gives `C_{1,−1}=C'_{1,−1}`, the nonpositive rectangles `(a,b;−b,−a)`.

**Search.** Take `C_{k,l}` with `|g₁|,|g₂|≤40`, `1≤k≤5`, `|l|≤5` and `l≠±k`. All 4,879 positive rectangles were tested. The rectangles with `|g_i|≤10` and `|k|,|l|≤3` were tested with all sign patterns, adding 1,038 nonpositive ones. In all 5,917 the column pair is certified independent modulo 2. The 1,116 small ones are independent modulo 3 as well. The integer rectangles with entries up to 400 give 167 primitive blocks, and none has both pairs dependent modulo 2. In this test the column gaps are tested without factoring, on the unreduced model of the gap.

**Status of (R).** Open. In the dependent family the column gaps are huge numbers, and two points of small height on such a curve are generically independent. On the integer rectangles, a pair dependent modulo 2 occurs on one side in 3 of 167 blocks. The data fit this heuristic and do not establish a law.

One possible route uses heights. Voutier and Yabuta establish Lang's lower bound for the canonical height of nontorsion points on `y²=x³+b`, with explicit bounds for the difference between canonical and naive height. A marked point of a primitive integer rectangle with entries at most `R` has naive height `O(log R)`, since its abscissa on the class-`D` model is `12(x²+xy+y²)/m²` with `m³ = gap/D`. So when one gap class `D` is at least a fixed power of `R`, the multipliers on that side are bounded by a constant. The rectangle then lies on one of finitely many curves `C'_{k',l'}`. Over each such curve the perpendicular cubic twist family is not split. If its two points are independent over the function field, as the search indicates, Silverman's specialization theorem leaves finitely many exceptions. The remaining regime has both gaps carrying large cube factors relative to the rectangle. None of this is carried out here, and no constants are computed. [Height bounds](https://arxiv.org/abs/1305.6560)

## 5. Assessment

The hypothesis is very likely true and weak. A solution satisfies it as soon as one axial curve has two independent marked points. This holds on all six curves of the 1,674 enumerated extensions, and on five of the six curves in Record 2. A proof would only exclude gap tuples whose six classes all have rank one, a condition far from every known partial grid. Real exclusion needs the rectangle form (R), or upper bounds on axial ranks, which no current method supplies uniformly. Rank 3 is not forced at the two-row level, by Record 1. Among the eight-cube grids, 1,410 have a certified rank-3 axial curve. Another 169 have a curve with two independent points and root number `−1`, which gives rank 3 under the parity conjecture. The remaining 95 leave rank 3 undecided.

## Verification

```text
python3 -m venv /tmp/amr-venv && /tmp/amr-venv/bin/pip install cypari2
/tmp/amr-venv/bin/python -B axial_marked_rank.py > axial_marked_rank.log
```

Run from this folder. It reuses `isogeny_descent.py`, `zeta_descent.py` and `seeds-20000.txt`, and takes about seven minutes. Parts can be run alone with `--control`, `--seeds`, `--grids`, `--records`, `--rectangles` and `--taxicab`. The record grids are checked by exact integer arithmetic. [Log](../evidence/axial_marked_rank.log)
