# Scale 133 and the three genus-two quotients

Any positive compatible row other than `A=(24,55,206)` and `B=(115,178,619)/3` has common reduced root denominator **w > 10^183**. On the first elliptic quotient its image modulo 8192 has precisely three possible classes. These conclusions use the existing rank calculation and the finite arithmetic verified below. The three remaining classes contain a projective point at infinity or a known row. The existence of a further rational point in them remains open.

## Recovering the row

Write `H=152551, K=8727992`. The start in the cube coordinates is `s=133T`, where `T` is the normalized base. For any permutation `a,b,c` of `0,H,K`, let the corresponding positive roots be `x,z,w` and put `u=xz/w`. Then
```
(s+a)(s+b) = u³(s+c)
h = 2s+a+b−u³
h² = u⁶+(4c−2a−2b)u³+(a−b)²
s = (h+u³−a−b)/2.
```
A positive abscissa on a sextic lifts precisely when both numerator cells at its recovered start are positive rational cubes. Their roots give the third as `xz/u`. Positive marked points on all three sextics over the same positive start lift with no further tests. Indeed, the abscissae of the two quotients sharing the cell `s+a` satisfy `(uv)³=(s+a)²`, so its root is `(s+a)/(uv)`. The sextics have simple roots in characteristic zero and hence give genus two after smooth completion.

For a fixed abscissa the other root `t` of the base quadratic satisfies `(t+a)(s+c)=(a−c)(s+b)`. For the first two quotients its sign precludes positive starts on both sides. For the third, a second rational lift would make `H=(t+H)s/(s+K)` a rational cube, impossible since 152551 is 9 modulo 13 and the cubic residues are 0, 1, 5, 8 and 12. Thus a known abscissa on any of the three identifies its start. The six signed points and this uniqueness statement are in [Scale133GenusTwoPoints.lean](../lean/Scale133GenusTwoPoints.lean). The equivalence with `ThirdRowDenominator.Compatible` is [compatible_iff_quotients](../lean/Scale133GenusTwo.lean).

## Mordell–Weil coordinates

These are the existing `H1,H2,H3` in [elliptic-chabauty.md](elliptic-chabauty.md), in the order `xy/z, xz/y, yz/x`. The third sextic uses `YZ/(XW)` in [independence.py](../evidence/independence.py). The earlier note formerly listed its reciprocal. Its corrected table uses the same coordinate. The recorded Jacobian ranks are respectively 2, 2–3, and 2–4. The first upper bound is the existing Eisenstein descent. The three Selmer bounds and the rational elliptic rank-zero calculation were rerun at these coefficients. [Descent transcript](../evidence/scale133_genus_two_rank_replay.log)

Take `F=Q(τ), τ³=H`, `k=4(K−H)/H` and `E: Y²=X³+(3X−k)²`. The map on the first sextic is
```
X = kτu/(u+τ)²,   Y = kh/(u+τ)³.
```
The pullback of `dX/(2Y)` is `τ(τ−u)du/(2h)`. For the three conjugate roots the coefficients sum to zero. For any two the determinant is nonzero, since it is proportional to `τ₁τ₂(τ₁−τ₂)`. This gives the two-dimensional trace-zero image as in [four_offset_curve.md](four_offset_curve.md). At `u=0,h=H` the sum of the three images is three times the same 3-torsion point, fixing the trace constant at zero.

Write `G_A,G_B` for the two known images. The trace-zero surface is isogenous to the first Jacobian and `rank E(Q)=0`, so `rank E(F)=2`. The two known images are independent modulo 2 and `E(F)[2]=0`. Thus they give a basis of `E(F)/2^n E(F)` at every level. Their index away from 2 is immaterial. [Independence and trace replay](../evidence/scale133_genus_two_crosscheck.log)

**A checked local rank obstruction.** At 67 the cubic field splits. In the embeddings indexed by the roots `2555, 2611, 3812` modulo 67², the first formal residues of `[78]G_A,[78]G_B` are respectively `(22,5,40)` and `(45,50,39)`. Here `78=#E(F₆₇)` and the residue is `(−X/Y)/67 mod 67`. Both vectors have sum zero and the first two columns have determinant 4 modulo 67. Consequently the closure of the known-point subgroup is open in the two-dimensional trace-zero formal group at this prime. The sextic lies in that surface, so this elliptic-Chabauty test admits a local arc near each known point. This calculation proves openness at 67. The genus-four quadratic Chabauty route still needs an improved rank bound on another factor. [Formal group replay](../evidence/scale133_genus_two_logs.py) · [Rank gap for H3](h3_rank.md)

## Finite reduction at all heights

At every good prime used here the three offsets are distinct and the curves have good reduction. Reduce a rational projective row, then evaluate its first-quotient image in `E(F_p)/mE(F_p)` at every degree-one embedding of `F`. The affine case uses the formulas above. At `u=−τ` the point maps to the origin. At `u=0` and at either sextic infinity it maps to `(0,±k)`, of order three and hence zero modulo each power of two. When the denominator of the projective row vanishes, its other coordinates are units and the abscissa goes to infinity. A zero denominator coordinate in the quotient of a finite row also gives infinity but retains its finite start `s=−K`. All embeddings use the same row.

At modulus 64 the nine primes `103,197,401,409,439,571,1213,1321,1741` leave the three coefficient pairs
```
(0,0), (1,0), (0,1).
```
Lifting the four possible successors of each pair, the larger primes in the verifier again leave these same three up to modulus 8192, out of 67,108,864 classes. All three are attained on the projective curve. Modulus 16384 leaves twelve with the primes tested. The direct computation enumerates full rows and uses explicit group arithmetic. The independent PARI calculation enumerates the sextic at the small primes and inverts the elliptic map at larger ones, using `(2Xu+τ(2X−k))²=τ²k(k−4X)` and retaining the common liftable start. [Direct replay](../evidence/scale133_genus_two_mw.py) · [PARI verifier](../evidence/scale133_genus_two_verify.py) · [PARI counts](../evidence/scale133_genus_two_verification.log) · [Independent full-row counts](../evidence/scale133_genus_two_lift_replay.log)

Write the primitive roots as `a/w,b/w,c/w`. At further primes through 2,000,000 the origin class forces infinity. In each affine class the complete local enumeration fixes both the start and the first-quotient abscissa to the corresponding known values. The prime products have 52, 89 and 90 factors, with 101 primes in the union.

| Class | Forced divisor | Consequence for an unknown row |
|---|---|---|
| (0,0) | The product divides `w`. | `w > 10^266` |
| (1,0) | The product divides `abs(103ab−660cw)`. | `w > 10^183` |
| (0,1) | The product divides `abs(1857ab−20470cw)`. | `w > 10^184` |

Both affine differences are nonzero for an unknown row by `unique_abscissa`. Put `E=K(b−a)−H(c−a)`. The gap equations give
```
Ew³ = (b−a)(c−a)(c−b)(a+b+c) > 0.
```
Thus the integer `E` is at least one. The three differences of cubes bound `(b−a)a²`, `(c−a)a²`, and `(c−b)a(a+b+c)` by `Hw³`, `Kw³`, and `(K−H)w³`. For the last inequality use `a(a+b+c)≤b²+bc+c²`. Multiplying and cancelling yields `a⁵≤HK(K−H)w⁶`. Since `c≤a+206w`, either `c≤2a` or `c≤412w`. In both cases
```
c⁵ ≤ Cw⁶,     C = 32HK(K−H).
```
For a locked abscissa `U/D`, the divisor `N` therefore satisfies `N⁵≤U⁵C²w¹²`, since `|Dab−Ucw|≤Uc²`. Evaluating these inequalities gives the table and **w > 10^183** in all three branches. The normalized base has `T.den=133w³`. Using only the recovered starts gives the weaker `w>10^98` from the same primes, since they divide `|a³−13824w³|` or `|27a³−1520875w³|` on the affine branches. [Inverse-map calculation and prime lists](../evidence/scale133_genus_two_height_marked.log) · [Arithmetic conversion in Lean](../lean/Scale133GenusTwoHeight.lean)

The forward height verifier reads the actual prime products from the Lean file. It enumerates cube roots of every finite projective start, checks the exceptional coordinates and the common image at the three embeddings. PARI supplies candidate finite-group generators. Their point orders, independence and generation are proved independently by finite-field arithmetic, cyclic discrete logarithm membership and Hasse’s bound. This verifies every prime in all three products. [Forward verifier](../evidence/scale133_genus_two_replay.py) · [Result](../evidence/scale133_genus_two_height_replay.log)

There is also a joint restriction across the three elliptic quotients. If each image belongs modulo 2 to the span of its two known images, simultaneous evaluation at `11,53,59,103,619,643,859` leaves only `(0,0,0),(A,A,A),(B,B,B)` of 64 triples. Membership is automatic on the first quotient. The second and third ranks leave the scope of this extra restriction conditional. [Joint sieve](../evidence/scale133_genus_two_parity.py) · [Local counts](../evidence/scale133_genus_two_crosscheck.log)

## Reproduction

Run these commands from the directory containing this note.

```sh
python3 -B scale133_genus_two_mw.py --lift
python3 -B scale133_genus_two_parity.py 859
python3 -B scale133_genus_two_logs.py
/tmp/rqr-venv/bin/python -B scale133_genus_two_verify.py
/tmp/rqr-venv/bin/python -B scale133_genus_two_height.py 2000000
/tmp/rqr-venv/bin/python -B scale133_genus_two_replay.py
```

The last three commands use cypari2 with PARI 2.19.1. The affine maps, lifts, uniqueness, known points, elliptic-map identities and the height implication from the three products are kernel theorems. The local H₁ sieve is also kernel-checked through modulus 128, including independence modulo two and the branch divisors at five primes. The global upper bound and specialization maps, the lifts through modulus 8192, the residual branch divisibilities at 96 primes, and the formal-group residues use external arguments or computations. [Local proofs and remaining inputs](scale133_genus_two_local.md) · [Pinned Lean transcript](../evidence/scale133_genus_two_kernel.log)

