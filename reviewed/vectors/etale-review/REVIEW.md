# Referee report: `etale/REPORT.md`, sections 1–5

Scope: the main-result paragraph and §§1–5 as they stood on 2026-12-02 (file dated 17:37), together with `jets.py`, `third_jets.py`, `natural.py` and `canonical.py`. I ignored §§6–7 and any later additions. Everything in this folder is my own work. I changed no existing file.

## Verdict

**The main result is proved as worded.** It relies only on standard theorems: Mordell–Weil, Kummer theory over $F=K(\omega)$, finiteness of $S$-units and class groups, generic smoothness in characteristic 0, and Faltings's theorem on subvarieties of abelian varieties. No step is wrong, and I found no gap that affects the theorem.

The step that carries the weight is the F₁₀₁ third-jet certificate together with the claim that it detects abelian translates. I reproduced it with independent code: symbolic in $v$ (no interpolation), roots from the binomial series, points by Newton iteration. The degree-4 Macaulay rank is 35/35 at the certificate point and stays the same under every choice of kept points and pivot rows. A **positive control** shows the test is not vacuous. On the repeated-axis Latin plane, where §3 says the image contains abelian-surface translates, both the author's code and mine give residual forms that vanish exactly on that plane's tangent directions, and the rank drops to 27/35.

The proof chain that the theorem actually uses is short:

1. §1: Cardano's formula puts the three points of each line in $E(K(\omega,\sqrt[3]{\mu}))$.
2. §5: there are finitely many admissible classes $[\mu]$, so all points lie in one $E(L)$.
3. Faltings's theorem applies.
4. §3: fibres on the nonzero torus are finite.
5. §4: jets plus the certificate rule out the translates.

The K3 surface, the general-type argument, $q(Y)\ge 12$ and the twist paragraphs are true or plausible context, but the theorem does not need them.

The main thing to fix is **presentation**, not correctness. The set $J$ in the theorem is larger than its description ("defined by matrices of jets") suggests. Through the "chart boundary" it contains a union of **divisors**: grids where some transversal line passes through a flex of $E$. For rational grids that means two equal pair products on a transversal, i.e. a trivial line class. The theorem stays true, since $J$ only has to be a proper closed set. However, my computation (Finding M1) shows these divisors are not actually exceptional. The definition can be shrunk, and the "next calculation" in §7 should take this into account.

**Strongest statement proved:** exactly the main-result paragraph, with $J=J_{\rm exc}$ as defined in §4, chart boundary included. Finding M1 gives evidence, not a proof in the report, that $J$ can be replaced by a set that meets the flex-line divisors only in a proper closed subset.

## Step-by-step judgement

| # | Step | Judgement |
|---|---|---|
| 1a | §1 substitution $T=((C-A)t-a^2b)/c$ gives $T^3-3nT-\operatorname{Tr}\mu$ | **Correct.** Verified exactly (below). |
| 1b | The oriented double plane needs $\sqrt{-3D}$ over $\mathbb Q$ | **Correct.** $\operatorname{disc}_t=-27c^6D$. |
| 1c | $[\mu]=0$ iff the line has a rational point iff two coefficients agree | **Correct.** The argument as written is convoluted; a two-line proof is given below. |
| 2a | Non-étale locus (1) | **Correct**, both inclusions. |
| 2b | Defect criterion; behaviour at 2 and 3 | **Correct.** At 3 only the ramification reading changes; the theorem uses valuations only. |
| 3a | Lattice: 4 / 3 / six distinct lines | **Correct.** Reproduced, and checked by hand. |
| 3b | The six product triples determine the grid up to scaling | **Correct.** The sign argument checks out. |
| 3c | General type | **Correct.** Discrepancies and flat enumeration reproduced. |
| 4a | Full Macaulay rank excludes abelian translates | **Correct in the form used** (the "precise version"). The pointwise sentence covers only the branch through $z$. |
| 4b | Passage from F₁₀₁ to characteristic 0 | **Correct.** |
| 4c | $J$ independent of ordering and pivots | **Correct.** The report's justification is thin; the full argument is below and numerically confirmed. |
| 4d | Mordell–Lang in the form used | **Correct.** |
| 5a | Finitely many admissible classes; one field $L$ | **Correct.** |
| 5b | Repeated-cell family $2y^2=t(t^3-4)$ | **Correct.** Rank 1, $P$ of infinite order, infinitely many $t>0$, $D\in2\mathbb Q^{\times2}$. Defect claim true but not sharp (m4). |
| 6 | Main statement | **Proved as worded.** |

## Details per step

### 1. Section 1

Exact symbolic checks in GP (`sec1_fix.gp`), with $A=a^3,\ B=b^3,\ C=c^3,\ n=ab^2c,\ D=\lambda(A,B,C)$ and $f(t)=c^3(t^3+1)-(at+b)^3$:

- $\operatorname{Tr}\mu=B(C+A)-(C-A)^2$, $N\mu=n^3$, $\mu-\bar\mu=s(C-A)$.
- $(C-A)^2 f\big((cT+a^2b)/(C-A)\big)=C\,(T^3-3nT-\operatorname{Tr}\mu)$.
- $\operatorname{disc}_t f=-27c^6D$.
- The Cardano identity holds: $T_k=\omega^k\xi+\omega^{-k}n/\xi$ with $\xi^3=\mu$ and $n^3/\mu=\bar\mu$.
- If $A=C$ then $\mu=(ab)^3$.

So the cubic algebra of the line is $\mathbb Q[T]/(T^3-3nT-\operatorname{Tr}\mu)$, as claimed.

Its quadratic resolvent is $\mathbb Q(\sqrt{-3D})$. Over $\mathbb Q$, $S_0=E^2/A_3$ is the normalisation of the dual plane in $k(\check{\mathbb P}^2)(\sqrt{\operatorname{disc}})$, i.e. the $-3$ twist of $s^2=D$. The correction to `ideal/NOTE.md` item 3 is right.

On (1c), the report's argument via the "permutation representation / extension of degree dividing two" is hard to follow. A direct proof:

- If $\mu=\xi^3$ with $\xi\in K$, then $N\xi=n$ (the unique rational cube root of $n^3$), so $\operatorname{Tr}\xi$ is a rational root.
- Conversely, take a rational root $T_0=\xi+n/\xi$. Then $\xi$ is a root of $X^2-T_0X+n$, so $[\mathbb Q(\xi):\mathbb Q]\le2$. If $C\ne A$, then $\mu=\xi^3\notin\mathbb Q$, so $\mathbb Q(\xi)=\mathbb Q(\mu)=K$.
- The case $A=C$ was checked above.

The link to "two equal coefficients" (Euler: the rational points of $E$ are the three flexes with a zero coordinate) is right.

### 2. Section 2

**Non-étale locus.** The set $\{U_i=0,\ U_j^3=U_k^3\}$ is exactly the nine flex tangents, which are the cusps of the dual sextic, e.g. $(0:1:\eta^2)$ at the flex $(0:1:-\eta)$. The base locus $U=0$ lies inside it, and $s=0$ holds automatically there. Both inclusions hold:

- *Upper bound.* $E^2\to S_0$ is étale off the nine points $(P,P,P)$ with $3P=0$. Base change of an étale map is étale whether or not $\widetilde X$ is normal, and an étale cover of a normal scheme is normal, so it equals the normalised cover.
- *Lower bound.* The trope quadric $Sy_1-(S-x_1)(S-y_0)$ has Hessian determinant 1 in GP, so it is smooth and irreducible. On it, $(p_0,\ U_1/U_2-\eta)$ give a submersion to $\check{\mathbb P}^2$. Hence $\widetilde X$ is locally $A_2\times\mathbb A^2$, and normalisation commutes with smooth base change. Going-down for finite flat maps makes every component of the preimage dominate the quadric.

The "equivalently, $D=0$ and some cell zero" for the six-line compositum is also right, since $D=(U_j^3-U_k^3)^2$ on a trope.

**Defect criterion.** For $z=(L+s)/2$ with norm $u^3$:

- At a split prime the two valuations differ iff $2v_p(L)<3v_p(u)$, and then their minimum is $v_p(L)=v_p(s)$. The Newton polygon of $X^2-LX+u^3$ gives this, and also forces splitting.
- At an inert prime the valuation is $3v_p(u)/2=3(v_p(u)/2)$; at a ramified prime it is $3v_p(u)$. Both are divisible by 3.
- The line class is $[\mu]=[z_2]-[z_0]$, because $[\bar z]=-[z]$ when the norm is a cube. Its valuation row is the difference of the two rows, and cancellation can occur, as stated. The class does not depend on which cyclic pair is marked: $[z_0]-[z_1]=[z_2]-[z_0]$ using $[z_0]+[z_1]+[z_2]=0$.
- **At 2:** the criterion applies unchanged. $z$ is integral because $L^2\equiv D\pmod 4$, and Kummer ramification of cube roots at 2 is tame.
- **At 3:** the *valuation* criterion is still meaningful, but a unit can ramify wildly. The main theorem assumes only *valuation* defects supported on $T$, and §5 uses valuations only. So 3 does **not** need to be added to $T$ for the theorem. The remark "include 3 in the fixed set" matters only for the Hermite–Minkowski alternative.
- Wording: "a normalized line specializing away from the flexes" should read "away from the flex **tangents**".

### 3. Section 3

`natural.py` reproduces the ranks 4 (cells), 3 (ratios) and 3 (line classes), with pairwise independence asserted. By hand, with $a=e_0-e_1$, $b=f_0-f_1$ and $t=\sum f=\sum e$ in $L/3L$, the six vectors $a-(f_j-f_l)$ are $a\pm b$, $a\pm b\pm t$, i.e. $a\pm b+jt$. These are six distinct projective lines.

The dimension drop for the ratios is a genuinely mod-3 phenomenon: $(1,1,1)$ lies in the augmentation plane of $\mathbb F_3^3$. Injectivity of $L/3L$ into the cube classes of $k(\widetilde X)$ is correct (units of a Laurent ring are monomials; valuations at $a_i=b_j$).

The cross-cell identity $(m_{P_i}-s)/(m_{Q_j}-s)=M_{ij}(L_{ij}+s)/(2w_j^3)$ and $D=L_{ij}^2-4u_{ij}^3$ check out exactly on 20 random integer grids in GP. All six lines give the same $D$ on random semimagic matrices.

**Generic injectivity.** From $h_{ij}h_{kj}=\lambda_{ik}$ for three rows one gets $r_{0j}=r_{2j}$ and $r_{0j}r_{2j}=1$, so $\varepsilon_j=\pm1$. A sign pattern preserving the semimagic space for generic $A$ must also preserve it on the span, which contains the permutation matrices, so it is constant. The fibres are finite on the whole nonzero torus, and the map to $(E^2)^6$ is quasi-finite on $D\ne0$, where the points on each line are distinct. Correct.

**General type.** `canonical.py` reproduces the flat counts. The only negative discrepancy, $k-(2m+1)/3=-1/3$, occurs at the six $(4,6)$ points. The inertia at the exceptional divisors is the indicator vector modulo $\mathbf 1$. A chain of proper nested sets has independent indicators modulo $\mathbf 1$, so the cover of each normal-crossings chart is smooth. Using only degree-$n$ forms of order $n/3$ at six points avoids any adjunction issue. Correct, and also consistent with Ueno (finite stabiliser).

**$q(Y)\ge12$.** The twelve characters $\pm m_\pi$ are distinct, because the $m_\pi$ lie on six distinct lines and $m\ne-m$ in characteristic 3. The rotation $(P,Q)\mapsto(Q,-P-Q)$ has eigenvalues $\omega,\omega^2$. Correct. The theorem does not use this.

### 4. Section 4

**(a) Validity of the jet argument.** The precise version is sound:

- Let $S$ be the infinite set of images, all in $\Gamma=E(L)^{12}$. By Faltings, $\overline S$ is a finite union of translates. Applying the theorem to $\overline S$ itself gives this for the closure, not just for $B$.
- Pick a positive-dimensional component $x+A$, and let $Z'$ be a component of the closure of the lifts that dominates it. Then $Z'\cap G$ is a nonempty open of $Z'$, since the lifts are dense in $Z'$ and $G$ is open.
- The map $Z'\to x+A$ is quasi-finite, so $\dim Z'=\dim A$. By generic smoothness it is étale at a general point $z\in Z'\cap G$, where $Y$ is smooth (étale over the $x$-chart).
- A constant-velocity arc in $x+A$ lifts to $Z'$ through $z$. Its tangent $v\ne0$ satisfies $[h^2]I=[h^3]I=0$ for all twelve logarithms. With $a$ and $b$ fixed by the pivot rows, $v$ is a common zero of the residual quadrics $q$ and cubics $g$. Full degree-4 Macaulay rank forbids this, over the algebraic closure.

Singularities of $B$ and non-unique lifts play no role, because the argument works at a general point of $Z'$ upstairs, not at a point of $B$.

Wording point (m1): the sentence "Full Macaulay rank rules this out" applies only to translates whose germ at $\varphi(z)$ lies in the branch $\varphi(\text{neighbourhood of }z)$. This is what the report means by "on a sheet mapping locally isomorphically". A translate through $\varphi(z)$ lying in another branch of $B$ is not excluded pointwise. Nothing depends on this.

**(b) F₁₀₁ to characteristic 0.** $101\equiv2\pmod3$, so cubing is bijective and Hensel's lemma lifts the roots ($3r^2$ is a unit). The three distinct affine roots of each line cubic lift as well. Every inverse in the code is a unit: `pow(·,-1,p)` would raise otherwise. The interpolation matrix is asserted invertible.

The lift is a $\mathbb Z_{101}$-point, and the 35×35 minor reduces mod 101 to the computed nonzero minor. The good locus is constructible and defined over $\mathbb Q$, so being nonempty over $\overline{\mathbb Q}_{101}$ implies being nonempty over $\overline{\mathbb Q}$. The rotation group permutes the components of the fibre product, so the result holds on every component.

**(c) Independence of choices.** By definition, $G$ is a union over choices, so $J$ is well defined in any case. The stronger statement, that the rank itself is choice-free, also holds:

- Write $[h^2]I=Ja+Q(v)$. For a pivot set $P$ the residual is $M_PQ(v)$, where $M_P$ has kernel $\operatorname{im}J$ and image the eight non-pivot coordinates. So the span of the $q$ is pivot-invariant.
- $[h^3]I=Jb+\Lambda(v)a+K(v)$ is linear in $a$, and $a_P-a_{P'}$ is a combination of the $q$. So the cubic residuals change only by elements of $\operatorname{span}\{v_iq_k\}$, which leaves the degree-4 Macaulay span unchanged.
- Reordering the three points multiplies the two differentials by a constant matrix, since $P_0+P_1+P_2=0$ with the origin at a flex. Root rotations and the sheet involution act by permutations.

Numerically, `choice_check.py` tries 3 choices of kept points × 12 random pivots at two rank-drop (Latin) points and at the certificate point. All 36 choices give one rank tuple per point: (4, 13, 27, 47) at the Latin points and (6, 19, 35, 56) at the certificate point.

**(d) Independent reproduction.** `indep_jets.py` works symbolically in $\mathbb F_{101}[v_1,\dots,v_4]$ and shares no code with the author's scripts. At $x=(72,73,82,30)$ it finds:

- tangent rank 4;
- 6 independent quadrics, whose multiples have rank 31 in degree 4;
- with the cubics: rank 19/20 in degree 3, 35/35 in degree 4, 56/56 in degree 5.

These match `jets.py` and `third_jets.py`. Three random generic points also give 35/35.

**(e) Positive control** (`latin_control.py`). At three Latin-plane points $x=(\alpha,\beta,1-\alpha-\beta,\alpha)$:

- the residuals vanish identically on $\operatorname{span}\{(1,-1,0,1),(0,1,-1,0)\}$, the tangent plane of the Latin plane, and not at $(1,0,0,0)$;
- the Macaulay ranks are 13/20, 27/35 and 47/56;
- the author's `third_jets.logs` gives the same result.

So the test detects exactly the abelian-surface translates predicted in §3. This is strong evidence that the logarithm jets are computed correctly.

### 5. Section 5

**Finiteness of classes.** If $v_{\mathfrak P}(\mu)\equiv0\pmod3$ above every $p\notin T$, then $[\mu]$ lies in an extension of $\operatorname{Cl}_S(F)[3]$ by $\mathcal O_{F,S}^\times/3$, which is finite. The map $K^\times/K^{\times3}\to F^\times/F^{\times3}$ is injective because the degree is 1 or 2. Real units and non-fundamental discriminants cause no trouble.

**One field $L$.** If $\mu=r\beta^3$ with $r$ a fixed representative, then $\xi=\sqrt[3]{r}\,\beta\in L$. Hence $T_k$, $t_k$ and $P_k$ all lie in $L$. When $A=C$, the line has a rational point and the residual quadratic splits over $\mathbb Q(\sqrt{-3D})\subset F$. All lifts are $L$-points of the fibre product: on the étale locus a fibre point is determined by its $L$-rational image. Correct.

**Repeated-cell family** (checked in GP, `sec1_sec5.gp`):

- $(-4,8)\in Y^2=X^3+128$, with `ellorder` 0, $2P=(17,-71)$, and $4P=(66113/20164,\dots)$ non-integral.
- `ellrank` gives rank exactly 1; torsion is trivial.
- $E(\mathbb R)$ is connected, so the multiples of $P$ are dense. Real points with $t>0$ need $t>4^{1/3}$, i.e. $X_E=-8/t\in(-128^{1/3},0)$, an open arc of $E(\mathbb R)$, which therefore contains infinitely many multiples. Of the first 12 multiples, $k=1,6,8,10$ have $t>0$.
- $D\in2\mathbb Q^{\times2}$ for every multiple: `core` = 2 on the integral model $(M,M,N)$.
- No odd split-prime cell defects for $k\le12$.
- The genus of $d'v^6=t^3(t^3-4)$ is 4.

Remark (m4): the stated defect support is true but not sharp.

- All six **line** classes are trivial in this family. Each line $\propto(1,1,t)$ passes through the flex $(1:-1:0)$. So the line-defect hypothesis holds with $T=\varnothing$.
- The **cell** defects are empty as well, not merely supported on $\{2\}$: 2 is ramified in $\mathbb Q(\sqrt2)$, and at nonsplit primes there is no defect by §2.
- The family lies in $J$, both through the Latin plane and through the chart boundary, as it must. It shows that an exceptional set is necessary; it is not a counterexample.

**Twist paragraphs.** These are not needed for the theorem. The last paragraph of §5 depends on `../genericmw/REPORT.md`, which I did not review. The parts I checked are consistent: $A_C$ as a trace-zero kernel, determinant $\chi_{-3d}$, and $\operatorname{Res}_{k'/\mathbb Q}E\sim E\times E^{(-3d)}$.

## Findings by severity

**Clear defects:** none.

**M1 — $J$ contains removable divisors, and the report does not say so (clarity / strength).** The definition of $J_{\rm exc}$ excludes "the locus where the … charts for all three points on each line fail". Points of $E$ with $Y=0$ or $tz=0$ are exactly the nine flexes. So this locus is $\bigcup_\pi\bigcup_{i<j}\{(U^\pi_i)^3=(U^\pi_j)^3\}$: up to 18 divisor families on $X$. For rational grids this is "two equal pair products on some transversal", i.e. a trivial line class.

The main-result paragraph describes $J$ as "defined by matrices of jets", and §7 proposes factoring the rank-drop locus. Neither mentions that $J$ has three-dimensional components of this type. They are also not needed. Any two of the three points determine the logarithms, so the flex can be the dropped point.

`flexline_check.py` tests this on the component where line 0 has $U_0=U_1$, at four F₁₀₁ points (one with two flex lines). Keeping the two non-flex points gives tangent rank 4 and Macaulay rank 35/35 and 56/56. The lifting argument of §4 applies verbatim, keeping $x_{11}=x_{00}x_{10}/x_{01}$ so the lift stays on the divisor. Grid row and column permutations, the transpose and the root rotations act transitively on these components and preserve the test. So the chart boundary can be dropped from $J$ up to a proper closed subset.

Recommendation: either state plainly that $J$ contains these divisors, or redefine the chart condition as "two of the three points in the chart" and record this certificate.

**m1 — §4, pointwise sentence.** "Full Macaulay rank rules this out" holds only for the branch of $B$ through $\varphi(z)$. The precise version used in the proof is correct. Suggest saying so.

**m2 — §1, triviality of $[\mu]$.** The proof is correct but convoluted; replace it with the two-line argument above.

**m3 — §2 wording and the role of 3.** "Away from the flexes" should be "away from the flex tangents". Also state that the theorem needs no condition at 3, because finiteness in §5 uses valuations only.

**m4 — §5 family.** Say that the line classes are trivial, and that the cell defects are empty, not just supported on $\{2\}$.

**m5 — §4 independence.** The justification for pivot and ordering independence is one sentence. Add the span argument in 4(c). The definition by union does not need it, but the stronger invariance is true and useful.

**m6 — "explicit".** $J$ is explicit in the sense of a computable definition by minors. No equations or dimension bound beyond "proper" are given. That is acceptable, but should be said.

**m7 — dependencies.** The final paragraph of §5 (no trivial character on $\operatorname{Alb}(Y)$) rests on `genericmw`, which was not reviewed here. The main theorem does not use it.

## Reproduction

All runs used `nice -n 19` and a single process, from this folder.

- `python3 -B indep_jets.py`: independent certificate; kept-point and pivot variants.
- `python3 -B latin_control.py`: positive control with my code and the author's `third_jets.logs` (imported read-only), plus random generic points.
- `python3 -B choice_check.py`: rank invariance under 3 kept-point choices × 12 pivots.
- `python3 -B flexline_check.py`: jet test on the flex-line divisor.
- `gp -fq sec1_fix.gp`: §1 identities.
- `gp -fq sec1_sec5.gp`: the trope Hessian, the cross-cell identity, the six-line $D$, the elliptic family and the genus. The §1 lines in this file reduce modulo $s^2-D$ in the wrong main variable and print spurious nonzero differences; `sec1_fix.gp` is the correct version of those lines.
- The author's scripts all reproduce their stated outputs: `jets.py` (ranks 6, 16, 31, 52), `third_jets.py` (19/20, 35/35, pivot (0,1,2,3)), `natural.py` (84, 120, 31 quartics, $D$ six times, ranks 4/3/3) and `canonical.py` (only $(4,6,6)$ violates).
