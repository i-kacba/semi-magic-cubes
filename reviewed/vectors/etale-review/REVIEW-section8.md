# Referee report: `etale/REPORT.md`, section 8 (8.1–8.6)

**Scope.** I reviewed §8.1–8.6 of `etale/REPORT.md` (file dated 2026-12-02 18:16), together with `atlas.py`, `third_jets.py` and `jets.py`. For §§1–5 I relied on `REVIEW.md` in this folder. I treated two other results as inputs:

- the fixed-sextic Lemmas 3.1 and 3.2 in `wildcard/REPORT.md` §3, which I re-checked because §8.2 depends on them;
- the mark construction in `coble/frey/REPORT.md` §1.

The independent exact checks are in the appendix.

## Verdict

**All six claims (i)–(vi) are correct.** I found no wrong step and no gap that affects a theorem.

- **§8.4 theorem: proved as stated.** For fixed $d$ and $T$ there are only finitely many primitive positive cube grids with at least four distinct cell values. The three-value sharpness family is correct.
- **§8.5 uniform bound $C^{1+r}$: proved, given the coset-cover form of Gao–Ge–Kühne.** I could not re-read that paper offline (finding D1).
- **Geometric inputs: all correct.** These are:
  - the inverse on the whole nonzero-cell torus;
  - the jet charts through transverse flexes;
  - the finite-kernel and $\dim\le2$ bound;
  - the identity $\operatorname{div}D\equiv2Z_l \pmod 6$;
  - the surface classification;
  - the arithmetic elliptic classification.

Two cautions:

- **§8.3 has an unstated hypothesis.** Its "at most two shapes" conclusion holds only when at least one line character is nontrivial. The proof uses this, but the concluding sentence and the summary (iii) drop it. §8.4 always supplies a scalene line, so the theorem is unaffected (m1).
- **The input Lemma 3.2 of `wildcard` has two wrong intermediate assertions.** The lemma itself is true, and I give the repair (m2).

Exact computations agree with every elementary identity, inequality and shape count I tested. There were 0 violations in:

- 9,000 random positive rational grids;
- 9,520 exhaustive small-integer grids with at least four values;
- 39,088 integer semimagic squares for the sign argument.

## Findings by severity

### Clear defects

None.

### Doubts

**D1 — §8.5 depends on the exact Gao–Ge–Kühne statement.** It needs the coset-cover form: $B\cap\Gamma$ is covered by at most $c(g,\deg B)^{1+\operatorname{rk}\Gamma}$ cosets contained in $B$. The bound on points of $B^\circ$ alone is not enough. An admissible point can lie on a positive-dimensional coset that carries only finitely many points of $\Gamma$. Such a point is not in $B^\circ$, but §8.5 must still count it.

- §8.5 says this correctly.
- The two local reports cite different numbers: this report cites "Theorem 1.1, full coset-cover form", while `wildcard` §3 cites "Theorem 1.1′" for the $X^\circ$ count.
- My recollection is that GGK state the coset-cover form, with uniformity in $g$ and $\deg_{\mathcal L}X$ only. I could not check the paper here.
- **Action:** quote the exact statement and its number.

The risk is low. The rest of §8.5 is sound.

### Minor issues (correct mathematics; wording or a missing hypothesis)

**m1 — §8.3: state the hypothesis in the conclusion.** The eigenpattern, the common kernel and the "at most two types" conclusion are all proved under the standing assumption that some line character is nontrivial. At a positive rational grid this means some transversal is scalene. When all six characters are trivial (all transversals isosceles), Galois may act trivially on $\operatorname{Hom}^0(H,E)$ and nothing follows; the two-value repeated-row grids are an example. The sentence "Thus the six line shapes on any such rational elliptic translate have at most two types" should carry the hypothesis, and so should claim (iii). §8.4 always produces a scalene line, so no theorem is affected.

**m2 — input Lemma 3.2 (`wildcard` §3): two wrong steps, true lemma.** §8.2 rests on this lemma, so it is worth fixing at the source.

1. *Two moving factors.* "$E[\alpha_i]=E[\alpha_j]$, both slopes are units" does not follow. Only $\alpha_j=u\alpha_i$ with $u$ a unit follows, and that is all the rest of the step uses. From the two coset equalities, $(1+u^{-1})T=0$, so $u\in-\mu_3$, and $U_j=uU_i$. Hence $g_ig_j\equiv1$ and the constant factor gives $U_l=O$. I re-derived this.
2. *Three moving factors.* "The two gcds are coprime" and "$\alpha_3$ coprime to $\alpha_1$" are not justified.
   - Repair: a proper divisor of $\alpha_1$ has norm at most $n_1/3$. So $n_1\le p+q$ forces one gcd to be associate to $\alpha_1$, say $\alpha_2\sim\alpha_1$.
   - If $\alpha_3\not\sim\alpha_1$, the rest of the argument works with $|A_1^-\cap A_3^+|\le n_1/3<n_1$ in place of "at most one point".
   - If all three are associate, $\alpha_i=u_i\alpha$, substitute $s=\alpha t$. This reduces to the unit-slope case, which the lemma handles (directed triangle, Lemma 3.1 gives $-1$).

**m3 — §8.6, descent to $X_{\rm reg}$.** "The inequality is preserved under further blowups" is the wrong justification. The resolution $Z\to X_{\rm reg}$ gives a birational *morphism* $Z\to X'$, which need not be a sequence of blowups of $X'$. What is needed is that the minimum-multiplicity condition pulls back along any dominant morphism from a smooth variety. It does: every component of $g^*f^*q_i$ lies over some $F_j$ with coefficient at least $m_i$. One-line fix.

**m4 — §8.5, "$r_{\rm tw}\le12r$".** This is true, but give the reason: every line of an admissible grid has its points in $E(L)$ by §5. Hence $C_l\subset L$ and $A_{C_l}(\mathbb Q)\hookrightarrow E(L)^2$.

**m5 — §8.4, "isosceles".** The minority-to-minority triple $\{x^2,(x+r)(x+s),(x+r)(x+s)\}$ can be equilateral. For example $x=1$, $r=1$, $s=-1/2$ gives values $1,2,\tfrac12,\tfrac32$ and the triple $\{1,1,1\}$. The argument is unaffected; "non-scalene" is the accurate word.

**m6 — §8.4 OPEN paragraph.** "Four through eight values" should read "four through nine", to match the theorem.

### Optional remarks

**o1 — §8.3 proves more than it states.** The Galois character $c$ on $\operatorname{Hom}^0(H,E)$ has the same kernel as each line's rotation character. So on such a translate all six lines cut out one cubic extension of $F$.

**o2 — §8.4 coverage could be stated explicitly.**

| Axis types | Number of distinct values |
|---|---|
| One axis constant | at most 3 |
| Binary × binary | 3 or 4 |
| Binary × ternary | 4–6, always at least 4 |
| Ternary × ternary | 5–9 |

So "at least four values" is exactly the union of the last two rows and the four-value binary × binary case. The exhaustive run confirms this.

**o3 — §8.6, direct nine-trope argument.** The pulled-back tensor restricts to zero on any curve that $Z\to X_{\rm reg}$ contracts. That gives the contradiction directly, without the appeal to "impossible on a rational curve".

## Details per claim

### (i) §8.1 — jets through flexes; inverse on the whole nonzero torus: correct

**Charts.**

- A point of $E$ has at most one zero coordinate.
- The cyclic permutation $(X{:}Y{:}Z)\mapsto(Y{:}Z{:}X)$ has no fixed point on $E$: a fixed point is $(\lambda^2{:}\lambda{:}1)$ with $\lambda^3=1$, and $3\ne0$. So it is translation by a 3-torsion point. Directly, with $t'=1/z$, $z'=t/z$ and $t^2dt+z^2dz=0$, one gets $dt'/z'^2=-dz/t^2=dt/z^2$.
- The Jacobian of $(t^3+1+z^3,\ at+b+cz)$ is $3(ct^2-az^2)$. It vanishes only if $(a,b,c)\parallel(t^2,1,z^2)$, because projecting the plane orthogonal to $(t,1,z)$ onto coordinates 1 and 3 is injective. So every transverse intersection is fine, flexes included.

This removes the flex-line divisors from $J$, i.e. finding M1 of the earlier review.

**Scripts.** `atlas.py` reproduces six witnesses with 4–9 distinct values. All have degree-4 rank 35/35. The 4-value and 9-value witnesses each have two lines through a flex. `third_jets.py` (19/20, 35/35, pivot $(0,1,2,3)$) and `jets.py` (16, 31, 52) reproduce. The irreducibility of the isosceles value quadric $h\ell+q_2$ is right: $\ell\nmid q_2$, or equivalently its rank is at least 4.

**Inverse.** The sign argument is complete, including the $S=0$ branch.

- I checked by hand that $S\Sigma\epsilon=S'\Sigma\eta$ and $S\Sigma\eta=S'\Sigma\epsilon$, that odd sums give $S'=\pm S$, and that a plus row forces a zero in the minus column.
- Brute force over 39,088 integer semimagic squares with nonzero entries (2,232 of them with $S=0$), each with all 60 nonconstant sign patterns: no pattern gives a semimagic square.
- The closed immersion on the grid (disjoint kernel translates, finite étale descent) and smoothness of the ordered image on $D\ne0$ (étale base change) are correct.

Note that "shape" in §8.1 means the labelled projective triple, while in §8.4 it means the unordered triple up to monomial equivalence. Each use is applied consistently.

### (ii) §8.2: correct

**No constant projection.** The chain holds step by step:

1. A constant projective triple on the kernel translate gives $(a_l,b_l,c_l)=\varphi\cdot{\rm const}$, so $D=\kappa\varphi^6$ with $\kappa\ne0$. Here $\varphi\in\mathbb C(V)$ in the gauge $c_{00}=1$, through the §8.1 inverse.
2. Every line has the same raw $D$: checked exactly on all 9,000 random and 9,520 exhaustive grids.
3. The marks $X=4bc$, $Y=4(A-B-C)$ for each $\varphi$-normalised line lie on $Y^2=X^3+16\kappa$ with $\sum Y_iY_j=-16\kappa$. They have nonzero abscissae, and $Y_a+Y_b=-8C$. All checked symbolically in GP.
4. A rational map from an abelian translate gives a coset in $Z$, Lemma 3.2 makes it constant, the normalised cubes are constant, so all six lines are constant and the fibres are finite. Contradiction.

The variant after a finite étale isogeny is also fine.

**Collision divisors.**

- $E^2\to\check{\mathbb P}^2$ is the $S_3$-quotient.
- The transpositions are reflections, with fixed curves $P=Q$, $P=-2Q$ and $Q=-2P$, and the sextic is reduced. So the pull-back of the sextic is twice the sum of the three diagonals.
- GP confirms this: along an arc transverse to the diagonal, $\operatorname{ord}D(P_0\times P(\varepsilon))=8$, which is 6 from the cross product plus 2.
- Changing the gauge changes $\operatorname{div}D$ by multiples of 6.
- $Z_l\equiv Z_m\pmod3$ follows from $2(Z_l-Z_m)\in6\operatorname{Div}$.
- The sixth-root étale-cover exclusion is right.

**Surface translates.** Each step holds:

- **$Z_l$ is reduced:** the projection is étale.
- **Three distinct directions:** preimages of distinct subgroups under an isogeny are distinct.
- **$Z_l=Z_{l'}$:** both are reduced and congruent modulo 3.
- **Matching by vertex relabelling:** $S_3$ acts on the edges of a triangle as the full $S_3$.
- **Equal zero fibre implies $g=\alpha\circ f$:** put the origin in the fibre; the kernels agree as group schemes because fibres of a surjective homomorphism are reduced in characteristic 0.
- **$u_0=u_1=u_2$:** $(d_0,d_1)$ is an isogeny, with determinant 3.
- **The automorphism:** $P'=uP+b$ with $3b=0$. Its group $E[3]\rtimes\mu_6$ has order 54, and so do the monomial maps, which act faithfully.

The complex-torus classification also checks:

- For a binary × binary grid the $V_\pi$ take the two values $x^2(x+r+s)$ and $x(x+r)(x+s)$. Their squares agree iff $x(x+r+s)=\pm(x+r)(x+s)$.
- The plus sign forces $rs=0$; the minus sign cuts out a curve.
- So one axis is constant, and the surface lies over a Latin plane.

### (iii) §8.3: correct, but the conclusion needs the hypothesis of m1

**Where rationality is used:** exactly in $\sigma(\lambda_{l,i})=\lambda_{l,\rho_l(\sigma)i}$ for the linear parts $\lambda_{l,i}\in\operatorname{Hom}(H,E)$. This needs $H\subset\prod_lA_{C_l}$ to be defined over $\mathbb Q$. The rational point $U$ is used for positivity and for the line types at $U$.

**Scalars.**

- $\operatorname{Hom}^0(H,E)$ is one-dimensional over $\mathbb Q(\omega)$.
- Galois over $F\ni\omega$ commutes with $\mathbb Q(\omega)$ and has finite image, so it acts through a character $c$ with values in $\mu_6$.
- On a nontrivial line, $\lambda_{r(i)}=c\lambda_i$ gives $c^3=1$, and the sum being zero gives $c\ne1$. No $\lambda_i$ vanishes, otherwise all would, contradicting the finite kernel from §8.2.
- On a trivial line, $\lambda=c\lambda$ forces $\lambda=0$. Contradiction.
- The eigenpattern $(1,\omega^{e},\omega^{2e})$ passes to the cyclic differences.

**Case distinction.** It is complete: if two zero cosets of $K_l$ meet, then the third difference vanishes at the common point and all three cosets coincide.

**$K_l$ coincide.**

- $|W|=3|K_l|$ for every $l$, since $W$ is the common support.
- $K_l+K_m$ stabilises $W$, so it has index 1 or 3 over $K_l$.
- Finite $\mathbb Z[\omega]$-submodules of $E_{\rm tors}\cong\mathbb Q(\omega)/\mathbb Z[\omega]$ are cyclic.
- A cyclic module has a unique submodule of index 3, because $(1-\omega)$ is the only prime of norm 3.
- Hence $K_l=K_m$.

**Two types.** After matching the cosets, the same pattern means difference slopes $\beta_m=u\beta_l$, because $E[\beta_l]=E[\beta_m]$. The constants agree because the zero sets agree. So $P_m=uP_l+b$.

### (iv) §8.4: correct

**Reduction to cubed triples.** Positivity forces the phase ratios to be 1. The positive scale $\kappa''$ satisfies $\kappa''^6=1$, so it is 1. The cubed coefficients of the line of $\pi$ are $V_\tau/M_{\tau\cap\pi}$ over the three opposite-parity transversals $\tau$. Their product is $\prod M/V_\pi$. Verified.

**Inequalities.**

- The rectangle determinant is $(u-u')(v'-v)<0$.
- The two swaps $\mathrm{id}\to(1,0,2)\to(1,2,0)$ need $x_0\ne x_1$, $x_1\ne x_2$, $y_0\ne y_1$ and $y_0\ne y_2$. Both axes being ternary supplies these.
- In the binary case, $V_\pi=(\prod x)\,y_j/x_j$ was verified exactly.
- The sorted diagonal satisfies $M_{01}M_{10}<M_{02}M_{20}<M_{12}M_{21}$ whenever one axis is ternary. Verified.

**Shape counts.**

- Random tests: 3,000 grids of each type (both axes ternary, one binary, binary × binary with four values).
- Exhaustive test: all sorted grids $m+x_i+y_j$ with $x,y\in\{0,\dots,8\}$, $m\in\{1,\dots,5\}$ and at least four values, 9,520 in all.
- Results:

| Axis types | Distinct values seen | Distinct line shapes | Distinct $V_\pi$ |
|---|---|---|---|
| Ternary × ternary | 5–9 | at least 5 | — |
| Binary × ternary | 4–6 | exactly 3 | 3 |
| Binary × binary | 4 | exactly 2 | — |

- In the binary × binary case, the predicted triples land exactly on the predicted permutations: minority to minority gives the non-scalene triple, separating the minorities gives the scalene one.
- Every grid in every type has a scalene line. Zero violations.

**Mordell–Lang step.**

- $(U+H)\cap\Gamma=U+(H\cap\Gamma)$, because $U\in\Gamma$.
- The Zariski closure of a set of $\mathbb Q$-points is defined over $\mathbb Q$, and so is its identity component $H'$.
- $U+H'\subset U+H$.
- If $\dim H=2$, §8.2 excludes it geometrically. If $\dim H=1$, then $H'=H$ and §8.3 with §8.4 excludes it.
- Finite fibres on the nonzero torus finish the argument.

This is correct even when the coset is not defined over $\mathbb Q$.

**Sharpness.** For the line $(1,2,3)$:

- $D=292\equiv2\pmod5$, which is not a square;
- the cubic is irreducible, and the field discriminant has square class $-219=\operatorname{core}(-3\cdot292)$;
- the cubic point on $y^2=x^3-432$ has canonical height about $1.767>0$, so it is not torsion.

The remaining steps also hold:

- recurrence;
- rationality and distinctness of the lines $([n]P_i)_i$;
- the Latin realisation: roots $(1/a,1/b,1/c)$ give lines proportional to $(c,b,a)$, with the square class of $D$ fixed;
- line defects contained in the primes ramified in $N(\omega)$ together with 3 (Kummer theory at $\mathfrak p\nmid3$).

The extra cell-defect remark is plausible. I checked it only in outline; the claim does not need it.

### (v) §8.5: correct, given D1

**Per twist.** Each covering coset that contains an admissible point meets $\Gamma$ in a translate of a finite subgroup, which is torsion. $A_C(\mathbb Q)_{\rm tors}\subset E(N_C)^2$ with $[N_C:\mathbb Q]\le6$. Northcott gives a uniform $\tau$, so the bound is $\tau^{12}$. Degrees over the at most $6^6$ label copies are fixed.

**Active tuples.**

- A nontrivial non-torsion line spans a two-dimensional rational $C_3$-representation inside the $\{\psi,\psi^{-1}\}$-isotypic part of $E(L)\otimes\mathbb Q$.
- Distinct kernels give independent isotypic parts, so there are at most $r/2$ of them.
- Each cubic extension of $F$ has degree at most 12 over $\mathbb Q$ and so a bounded number of cubic subfields.
- The torsion-line and trivial-line algebras form fixed finite lists.
- The product of $(C_1(1+r))^6$ with $C_0^{1+12r}$ is absorbed into $C^{1+r}$.

### (vi) §8.6: correct

**Orbifold fundamental group.**

- $K_{3,3}$ has no triangles, so every rank-2 flat consists of exactly two hyperplanes.
- So a generic plane section is a line arrangement with only double points. By Zariski–Lefschetz and Fulton–Deligne the complement has $\pi_1=\mathbb Z^8$, generated by meridians.
- Killing the cubes of the meridians gives $(\mathbb Z/3)^8$.
- $\pi_1(X_{\rm reg})=1$ by filling the divisors.

**Inf-multiplicities.** Each step holds:

- the Riemann–Hurwitz bound $2g-2\ge n\big(2g(C)-2+\sum(1-1/m_i)\big)$;
- the horizontal-curve version;
- descent to $X_{\rm reg}$ by the rigidity lemma (wording: m3);
- the singular locus has codimension at least 3, since rank-2 flats are normal crossings;
- each component of $D_{01}$ is dominated by a product of three Fermat curves $y^3-x^3=1$, after scaling by $g^{1/3}$. The phases are constant on components, and the generic point has nonzero cells;
- general translates of the coordinate curves avoid the indeterminacy, which has codimension 2, and so are contracted;
- a general complete-intersection surface avoids $\operatorname{Sing}X$, which has dimension at most 1;
- the ampleness contradiction.

The direct nine-trope argument checks in outline: the tensor extends, and $t=x^3$ on $y^3-x^3=1$ has index 3 over $0$, $-1$ and $\infty$. The descriptive paragraphs on ball-quotient orders and cusps rest on `coble/dictionary` and `coble/frey`, which I did not review. No claim (i)–(vi) depends on them.

## Reproduction

All runs used `nice -n 19` and a single process.

- In `etale/`: `python3 -B atlas.py`, `python3 -B third_jets.py` and `python3 -B jets.py` give the outputs quoted above.
- My checks are the two scripts below. They are self-contained; save them anywhere and run them.

```python
# Exact checks for etale/REPORT.md sections 8.1 and 8.4 (python3, no dependencies).
from fractions import Fraction as Fr
from itertools import permutations, product, combinations_with_replacement
from collections import Counter
from random import Random
PERMS = list(permutations(range(3)))
sgn = lambda p: (-1) ** sum(p[i] > p[j] for i in range(3) for j in range(i + 1, 3))
V = lambda M, p: M[0][p[0]] * M[1][p[1]] * M[2][p[2]]
lam = lambda A, B, C: A*A + B*B + C*C - 2*A*B - 2*B*C - 2*C*A
def line(M, pi):  # cubed coefficients of the line of transversal pi: V_tau / M_(tau cap pi), tau of other parity
    return [V(M, t) / M[next(i for i in range(3) if t[i] == pi[i])][next(t[i] for i in range(3) if t[i] == pi[i])]
            for t in PERMS if sgn(t) != sgn(pi)]
def check(M):
    nv = len({v for r in M for v in r}); tr = [tuple(sorted(line(M, p))) for p in PERMS]
    assert len({lam(*line(M, p)) for p in PERMS}) == 1               # six line discriminants agree
    tx = len({M[i][0] for i in range(3)}); ty = len(set(M[0]))
    if nv < 4: return None
    if 3 in (tx, ty):                                                  # some ternary axis
        assert len({V(M, p) for p in PERMS}) >= 3 and len(set(tr)) >= 3
    else:                                                              # binary x binary
        assert len(set(tr)) == 2 and any(len(set(t)) == 3 for t in tr) and not all(len(set(t)) == 3 for t in tr)
    return ('TB'[tx == 2] + 'TB'[ty == 2], nv, len(set(tr)))
stats = Counter()
for xs in combinations_with_replacement(range(9), 2):                   # exhaustive sorted small grids
    for ys in combinations_with_replacement(range(9), 2):
        for m in range(1, 6):
            x, y = (0,) + xs, (0,) + ys
            M = [[Fr(m + x[i] + y[j]) for j in range(3)] for i in range(3)]
            r = check(M)
            if r:
                stats[r] += 1
                d = (M[0][1]*M[1][0], M[0][2]*M[2][0], M[1][2]*M[2][1])  # sorted diagonal line
                if len(set(x)) == 3 or len(set(y)) == 3: assert d[0] < d[1] < d[2]
print('exhaustive (kind, #values, #shapes):', dict(sorted(stats.items())))
rnd = Random(1); q = lambda: Fr(rnd.randrange(1, 300), rnd.randrange(1, 40))
n = 0
while n < 3000:                                                        # random positive grids of each type
    P = [q() for _ in range(3)]; Q = [q() for _ in range(3)]
    k = n % 3
    if k >= 1: P[1] = P[0]
    if k == 2: Q[1] = Q[0]
    c = -min(p - s for p in P for s in Q) + q()
    M = [[p - s + c for s in Q] for p in P]
    if check(M): n += 1
print('random grids checked:', n)
# 8.1: no nonconstant sign pattern eta_i*eps_j keeps a nonzero semimagic square semimagic
pats = [[[e[i]*f[j] for j in range(3)] for i in range(3)] for e in product((1, -1), repeat=3)
        for f in product((1, -1), repeat=3) if len({e[i]*f[j] for i in range(3) for j in range(3)}) > 1]
semi = lambda A: len({sum(r) for r in A} | {sum(A[i][j] for i in range(3)) for j in range(3)}) == 1
cnt = bad = 0
for a, b, c, d, S in product(range(-4, 5), range(-4, 5), range(-4, 5), range(-4, 5), range(-6, 7)):
    A = [[a, b, S-a-b], [c, d, S-c-d], [S-a-c, S-b-d, a+b+c+d-S]]
    if 0 in A[0] + A[1] + A[2]: continue
    cnt += 1; bad += sum(semi([[h[i][j]*A[i][j] for j in range(3)] for i in range(3)]) for h in pats)
print('semimagic squares', cnt, 'sign violations', bad)
```

Output: 9,520 exhaustive grids with at least four values, broken down as follows. BT and TB are the two orientations of a binary × ternary grid.

| Kind | Values | Shapes | Grids |
|---|---|---|---|
| BB | 4 | 2 | 1120 |
| BT and TB, each | 4 | 3 | 40 |
| BT and TB, each | 5 | 3 | 760 |
| BT and TB, each | 6 | 3 | 1440 |
| TT | 5 | 5 | 20 |
| TT | 6 | 5 | 120 |
| TT | 6 | 6 | 40 |
| TT | 7 | 6 | 900 |
| TT | 8 | 6 | 2120 |
| TT | 9 | 6 | 720 |

The random grids passed (3,000), and the sign check found 39,088 squares with 0 violations.

```gp
\\ Exact checks for 8.2 and the 8.4 sharpness example (gp -fq appendix.gp < /dev/null).
\\ Keep each function definition on its own line: gp reads a definition body to the end of the line.
lam(A,B,C)=A^2+B^2+C^2-2*A*B-2*B*C-2*C*A;
dd=lam(a^3,b^3,c^3)/v^6; XX=[4*b*c,4*c*a,4*a*b]/v^2; YY=[4*(a^3-b^3-c^3),4*(b^3-c^3-a^3),4*(c^3-a^3-b^3)]/v^3;
print("marks: ",vector(3,i,YY[i]^2-XX[i]^3-16*dd)," ",YY[1]*YY[2]+YY[1]*YY[3]+YY[2]*YY[3]+16*dd," ",YY[1]+YY[2]+8*c^3/v^3);
E9=ellinit([0,9]); P1=[-2,1]; T1=[0,3]; ff(Q)=(Q[2]+3)/(Q[2]-3);
print("Lemma 3.1 at (-2,1): ",ff(P1)*ff(elladd(E9,P1,T1))*ff(ellsub(E9,P1,T1)));
default(seriesprecision,14); y0=Mod(w,w^3+9);
gs(s)=(1+(12*s+6*s^2+s^3)/9)^(1/3);
Pt(s)=[2+s,y0*gs(s),1];
cr(u1,u2)=[u1[2]*u2[3]-u1[3]*u2[2],u1[3]*u2[1]-u1[1]*u2[3],u1[1]*u2[2]-u1[2]*u2[1]];
L=cr([2,y0,1],Pt(s+O(s^14))); print("ord D along a transverse arc to the diagonal (6+2): ",valuation(lift(lam(L[1]^3,L[2]^3,L[3]^3)),s));
mp=-49*subst((-3-2*y1)^3+y1^3+1,y1,z/7); K=nfinit(mp); Yv=Mod(z/7,mp); uu=3+2*Yv; wv=-Yv;
W=ellinit([0,-432],K); Pw=lift([12/(uu+wv),36*(uu-wv)/(uu+wv)]);
print("line (1,2,3): D=",lam(1,8,27)," D mod 5=",lam(1,8,27)%5," on curve=",ellisoncurve(W,Pw)," height=",ellheight(W,Pw));
quit
```

Output:

- marks: `[0, 0, 0] 0 0`;
- Lemma 3.1 at $(-2,1)$: `-1`;
- order of $D$ along the arc: `8`;
- line $(1,2,3)$: $D=292$, $D\bmod5=2$, on curve `1`, height $1.7668\ldots$

Separately, Lemma 3.1 also holds symbolically: the numerator of $f(P)f(P+T)f(P-T)+1$ reduces to 0 modulo the curve equation.

## Strongest statement proved

1. **Arithmetic.** Fix a nonzero rational square class $d$ and a finite set $T$ of primes. Consider the primitive positive rational cube grids (positive integer roots with gcd 1) such that:
   - at least four cell values are distinct;
   - $D\in d\,\mathbb Q^{\times2}$;
   - all six line classes have valuation divisible by 3 above every prime outside $T$.

   There are finitely many such grids. Their number is at most $C^{1+\operatorname{rk}E(L(d,T))}$ with $C$ absolute; the count, but not the finiteness, depends on the coset-cover form of Gao–Ge–Kühne (D1). With exactly three distinct values the same constraints allow infinitely many grids, so "four" is sharp.
2. **Geometric, over $\mathbb C$.** Let $U+H\subset B$ be a positive-dimensional abelian translate that meets the locus where all cells are nonzero and $D\ne0$. Then:
   - all six projections $H\to E^2$ have finite kernel, so $\dim H\le2$;
   - every two-dimensional such translate lies over a repeated-axis Latin plane, so its grids have at most three values.

   For one-dimensional translates $U+H$ with $U$ a rational positive grid, $H$ defined over $\mathbb Q$, and at least one scalene transversal at $U$:
   - every line character is nontrivial;
   - the difference kernels $K_l$ coincide;
   - the six lines fall into at most two monomial types.

   **Not proved** (and correctly marked OPEN in the report): a classification of arbitrary geometric elliptic translates, and equality of the third-jet rank-drop locus with the Latin planes.
3. **Torus and jets.**
   - On the whole nonzero-cell torus the six labelled projective line triples determine the projective root grid.
   - The third-jet test runs in Fermat charts through transverse flexes, with characteristic-0 witnesses of full rank for every count from 4 to 9 values.
4. **Orbifold.** $\pi_1^{\rm orb}\big(\mathbb P^4,\ \tfrac23\sum_{ij}\{M_{ij}=0\}\big)\cong(\mathbb Z/3)^8$. No smooth projective model of $X$ fibres onto a compact hyperbolic orbicurve, even with Campana inf-multiplicities.
