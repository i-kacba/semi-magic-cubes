# The control curve: a 2-descent with a kernel-checked local half

**Result.** For \(E: y^2=x^3-607500x+1524217500\) (`OnMordellWeilCurve`), Lean 4.33.1 (commit
`819816b2e0a3`) proves

- `ControlOppositeProductLocal.no_point_of_image : DescentImage → ∀ x y, ¬ OnMordellWeilCurve x y`.
  This is stronger than the hypothesis of `excluded_of_curve`, which only needs \(x>7500\).
- `excluded_of_image`: the rectangle \(0,47,53,100\) and the 36-quotient control `shape` are not
  realizable.
- `grid_of_image`: the perpendicular cube-gap ratios \(47/53\) and \(53/47\) are excluded in
  every sorted root grid.
- `four_cubes_of_image`: the four-cube system at offsets \(0,47,53,100\) has only diagonal
  solutions.

Every listed result depends only on `propext`, `Classical.choice` and `Quot.sound`. There is no
`sorry`, no `native_decide` and no new axiom.

The single unproved input is `DescentImage`: the image of the 2-descent map lies in an explicit
8-element group. It is the global half of a 2-descent over \(K=\mathbb Q(\sqrt[3]{60})\). It
depends only on the class group and the \(S\)-units of \(K\), which PARI certifies with
`bnfcertify`. Everything else is kernel-checked, including all local conditions:

- the kernel statement \(x-\theta\in K^{*2}\Rightarrow P\in 2E(\mathbb Q)\);
- the local conditions at 2, 47 and 53;
- termination.

## Proof scope

| Step | Lean | Status |
|---|---|---|
| \(E(\mathbb Q)[2]=0\): the cubic has no root mod 7 | `ControlOppositeProduct.f_ne_zero` | kernel |
| 2-adic termination: no nonzero point is divisible by every \(2^k\) | `val_double`, `divisible_eq_zero` | kernel |
| Kernel of the descent map lies in \(2E(\mathbb Q)\) | `halve` | kernel |
| `DescentTrivial` ⇒ \(E(\mathbb Q)=\{O\}\) ⇒ exclusions | `no_point`, `excluded`, `grid`, `four_cubes` | kernel |
| Seven nontrivial classes fail locally at 47, 53 or 2 | `local_obstruction`, `not_inClass_47`, `not_inClass_53`, `not_inClass_six` | kernel |
| `DescentImage` ⇒ `DescentTrivial` | `descentTrivial_of_image` | kernel |
| `DescentImage` | — | standard theory + PARI, below |

Modules:
- [ControlOppositeProduct.lean](../lean/ControlOppositeProduct.lean) imports `ControlGlobalObstruction`.
- [ControlOppositeProductLocal.lean](../lean/ControlOppositeProductLocal.lean) imports
  `ControlOppositeProduct`.

Evidence:
- Lean: [control_opposite_product_lean.log](../evidence/control_opposite_product_lean.log), the whole
  import chain from fresh oleans, run sequentially with `#print axioms`.
- PARI: [control_opposite_product_pari.log](../evidence/control_opposite_product_pari.log), the script and its
  output.

## Why a 2-descent

- \(E\) has conductor \(2^4 3^5 5^2\cdot 47\cdot 53\) and trivial isogeny class. There is no
  isogeny descent.
- The twist \(w^2=3(1-r)(2500-9r^3)\) of the parent note has the rational root \(r=1\), so it is
  \(E\) itself.
- The 2-division field is \(K=\mathbb Q(\varphi)\), \(\varphi^3=60\). Here
  \(\theta=-45\varphi-75\varphi^2\) is a root of the cubic, so
  \(x-\theta=x+45\varphi+75\varphi^2\).
- \(\mathrm{Cl}(K)\cong\mathbb Z/3\), which is odd, and \(K\) has one fundamental unit.

## The kernel-checked half

**Termination (2-adic depth).** Write a point as \((X/Z^2,Y/Z^3)\) with \(\gcd(X,Z)=1\).

- \(X\) and \(Y\) are odd; this is a check mod 16.
- \(x(2P)=N/(4Y^2Z^2)\) with
  \(N=X^4+1215000X^2Z^4-12193740000XZ^6+369056250000Z^8\), which is odd.

Hence \(v_2(x)\le 0\) and \(v_2(x(2P))=v_2(x)-2\). A point divisible by \(2^k\) has
\(v_2(x)\le-2k\). So `Weak2` (\(E(\mathbb Q)=2E(\mathbb Q)\)) forces \(E(\mathbb Q)=\{O\}\). No
height and no torsion input is needed.

**Halving.** Suppose \(x-\theta=\gamma^2\) with \(\gamma=a+b\varphi+c\varphi^2\). Put
\[
Q=\big(4a^2-60bc,\; 8a^3-360abc-60b^3-3600c^3\big),
\]
that is, \(x_Q=((\operatorname{Tr}\gamma)^2-x)/2\) and
\(y_Q=(\gamma_1+\gamma_2)(\gamma_2+\gamma_3)(\gamma_3+\gamma_1)\).

- \(Q\in E(\mathbb Q)\) and its tangent slope is \(\operatorname{Tr}\gamma=3a\).
- \(x(2Q)=9a^2-2x_Q=x\), so \(2Q=\pm P\).
- Two `linear_combination` certificates check this. The cofactors of the slope identity are
  \(360ac+180b^2\) and \(8100\).

**Local conditions at 47 and 53** (`local_obstruction`, proved for a general prime \(p\)).

Setup:
- \(p\equiv2\pmod3\), so 60 has a unique cube root \(r\in\mathbb Z_p\). It is obtained from
  `hensels_lemma`: \(r\equiv10\pmod{47}\) and \(r\equiv43\pmod{53}\).
- Mod \(p\), the cubic is \((X-e'Z^2)(X-eZ^2)^2\) with \(e=27\), and \(e'=40\) at 47, \(e'=52\)
  at 53. In both cases \(e-e'=9^2\), so the reduction is split multiplicative.
- Evaluate \(\varphi\mapsto r\). Let \(U=X-\theta_pZ^2\) and let \(N_2\) be the norm of
  \(X-\theta Z^2\) to the conjugate pair. Then \(UN_2=Y^2\) in \(\mathbb Z_p\).

Case split mod \(p\):

| Residues | Conclusion |
|---|---|
| \(Z\equiv0\) | \(U\equiv X\equiv(Y/X)^2\) |
| \(X\equiv eZ^2\) | \(U\equiv(9Z)^2\) |
| \(X\equiv e'Z^2\) | \(N_2\equiv((e'-e)Z^2)^2\) |
| otherwise | \(U\equiv(Y/(X-eZ^2))^2\) |

So \(U\) or \(N_2\) is a unit with square residue. From \(U=\delta(r)\,(Z\gamma(r))^2\), the
residue of \(\delta(r)\) is then a nonzero square. The only facts about \(\mathbb Z_p\) used are
norms of units and the residue map.

**Local condition at 2 for class 6** (`not_inClass_six`).

- \(\pi=\varphi^2/2\) satisfies \(\pi^3=450\), which is Eisenstein, so \(\mathbb Z[\pi]\) is
  2-maximal.
- In this basis \(x-\theta=x+150\pi+3\pi^2\), and class 6 is
  \(36+60\varphi+6\varphi^2=4(9+3\pi+\pi^2)\).
- A point in class 6 gives integers \(D\ne0,A,B,C\) with
  \(D^2(X+150Z^2\pi+3Z^2\pi^2)=(9+3\pi+\pi^2)(A+B\pi+C\pi^2)^2\). The curve also gives
  \(X\equiv1\pmod 8\).
- If \(D\) is even, \(A,B,C\) are even by a check mod 4, and all four halve. Induct on \(|D|\).
- If \(D\) is odd, the equation has no solution mod 8.

## The classes and where they fail

`classes` lists representatives of \(\ker\big(N:K(S,2)\to\mathbb Q^*/\mathbb Q^{*2}\big)\),
\(S=\{2,3,5,47,53\}\). Write them as \(u_1^{e_1}u_2^{e_2}u_3^{e_3}\) in PARI's \(S\)-unit basis:

- \(u_1=-\varepsilon\), where \(\varepsilon=-3\varphi^2+12\varphi-1\) is the fundamental unit;
- \(u_2=3s_7\);
- \(u_3=s_5s_7\);
- \(s_5=\varphi^2/2+5\varphi+3\) and \(s_7=-\varphi^2/2+5\varphi+3\).

| class | \(e_1e_2e_3\) | representative | residue at 47 | residue at 53 | excluded by |
|---|---|---|---|---|---|
| 0 | 000 | \(1\) | \(+\) | \(+\) | trivial: `cubicSquare_of_inClass`, then `halve` |
| 1 | 100 | \(4-\varphi\) | \(-\) | \(-\) | 47 |
| 2 | 010 | \(36+60\varphi-6\varphi^2\) | \(+\) | \(-\) | 53 |
| 3 | 110 | \(126+51\varphi-21\varphi^2\) | \(-\) | \(+\) | 47 |
| 4 | 001 | \(9+15\varphi+25\varphi^2\) | \(+\) | \(-\) | 53 |
| 5 | 101 | \(-1464+51\varphi+85\varphi^2\) | \(-\) | \(+\) | 47 |
| 6 | 011 | \(36+60\varphi+6\varphi^2\) | \(+\) | \(+\) | 2 |
| 7 | 111 | \(-54+51\varphi-9\varphi^2\) | \(-\) | \(-\) | 47 |

The three local characters are independent: at 47 the condition is \(e_1\), at 53 it is
\(e_1+e_2+e_3\), and at 2 it is \(e_2\). So no pair of these primes suffices; all three are
needed.

## The remaining input: `DescentImage`

For \(P=(x,y)\in E(\mathbb Q)\):

1. \(N_{K/\mathbb Q}(x-\theta)=y^2\).
2. \(v_{\mathfrak p}(x-\theta)\) is even for every prime \(\mathfrak p\) of \(K\) not above
   \(S\). This is the standard unramified-outside-\(S\) property of the 2-descent map; see
   Silverman, *AEC* X.1, or Schaefer–Stoll.
3. Since \(\mathrm{Cl}(K)\) has odd order, \(x-\theta\in K(S,2)=O_{K,S}^*/O_{K,S}^{*2}\).

[control_opposite_product_pari.log](../evidence/control_opposite_product_pari.log) certifies, with
`bnfcertify = 1` and no GRH:

- \(\mathrm{Cl}(K)=\mathbb Z/3\) and \(\#S_K=7\);
- \(\dim K(S,2)=9\), and the norm-square kernel has dimension 3;
- each of the eight representatives lies in \(K(S,2)\) and has square norm;
- the eight are pairwise distinct modulo squares.

So they are the whole kernel, and `DescentImage` follows.

The certificate is independent of PARI's choice of basis. As a cross-check, `ellrank` gives
`[0,0,0,[]]` and `ell2cover` gives `[]`. Together with the kernel-checked local half, this is
\(\mathrm{Sel}^2(E)=0\).

Formalizing `DescentImage` would need ideal factorization in \(O_K=\mathbb Z[\varphi,\varphi^2/2]\),
the class number \(3\), and the \(S\)-unit group. That is the remaining gap to an unconditional
proof.

## Reproduce

Lean, from `.oma/formal-conjectures` with the pinned toolchain, for each module \(m\) in import
order:

```sh
LEAN_PATH="$OUT:$(lake env printenv LEAN_PATH)" lean -R ../semi-magic-cubes -o "$OUT/$m.olean" "../semi-magic-cubes/$m.lean"
```

The import order is `ResearchClaims`, `RectangleQuotient`, `ShapeTranslate`, `FourRectangles`,
`WitnessSearch`, `CommonBaseProducts`, `ControlGlobalObstruction`, `ControlOppositeProduct`,
`ControlOppositeProductLocal`. The log records the source hashes, per-module exit codes and
timings, and every `#print axioms` line.

PARI: run `gp -q < script.gp` with the script printed at the top of the PARI log. PARI 2.19.1 was
used, via cypari2.
