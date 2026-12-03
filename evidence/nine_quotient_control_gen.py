"""Generate NineQuotientControl.lean from exact data (supplied controls and the 18-curve control).

    python3 -I nine_quotient_control_gen.py   # writes NineQuotientControl.lean
"""
import itertools
from fractions import Fraction as F
from math import gcd

C1 = dict(name="kacperA", H=(3, 228, 231), V=(60, 70, 130),
          pts=[(120, 2360), (7980, 846640), (960, 346240), (1960, 115640), (11172, 4535832),
               (2200, 253000), (6760, 615160), (14725, 7188175), (270400, 246942800)])
C2 = dict(name="kacperB", H=(1, 13, 14), V=(45, 60, 105),
          pts=[(675, 20250), (1404, 168480), (8100, 858600), (360, 16920), (3600, 392400),
               (1800, 99000), (1260, 65520), (441000, 293397300), (1800, 77400)])

# 18-curve control (5,53,34,47): points from ellrank on the unreduced curves, X > 0
S18 = {
    (34, 5): ("166464/529", "-345472912/12167"),
    (34, 53): ("57340645657643235559995100800/149635692942201680920489",
               "14179969367421403899109225123264347092888336/57883235475243412095335003211765013"),
    (34, 58): ("932640/121", "-2323692512/1331"),
    (47, 5): ("14871617565/4813636", "2050133240597005/10561117384"),
    (47, 53): ("14943301824/863041", "3163469335882220/801765089"),
    (47, 58): ("15038872/35721", "-3954942722312/6751269"),
    (81, 5): ("3240", "-257580"),
    (81, 53): ("8161714674765/31651876", "-24508421815308852933/178073454376"),
    (81, 58): ("62507376/25", "497197286424/125"),
    (5, 34): ("9239568/49", "-28849867544/343"),
    (53, 34): ("24413572596523927800/41769500734526161",
               "-3772078979082789896298952873784/8536678511548931271922841"),
    (58, 34): ("17496295330560/7384480489", "449671893304551821408/634570561861237"),
    (5, 47): ("13347972508588300979522773708425/4037618578874666578042206784",
              "130268817849501223458464062671573008157124384325/256559402306592033275884843434474602173952"),
    (53, 47): ("60489/16", "-69524045/64"),
    (58, 47): ("233461228966509648/14335666345009",
               "194920237596417076396832704/54278373691791291223"),
    (5, 81): ("51568435648/40284409", "-82442081033805716/255685143923"),
    (53, 81): ("303809022248324315271833507852702822666518411228096/"
               "299058609039904081998829549674199670167887723225",
               "-189290492669285769180921206567864860443098837045778155950618351876413741935444/"
               "163543942724098655801634684430846522945331278405483478689734226883995875"),
    (58, 81): ("7756301646509824/49352844025", "807522096547168416430768/10963981064373875"),
}


def q(x):
    x = F(x)
    return f"({x.numerator} : ℚ)" if x.denominator == 1 else f"(({x.numerator} : ℚ) / {x.denominator})"


def on_curve(m, n, X, Y):
    return Y * Y == X ** 3 + (3 * n * X + 4 * n * m * m) ** 2


def short(m, n):
    return 24 * n * n * m * m - 27 * n ** 4, 54 * n ** 6 - 72 * n ** 4 * m * m + 16 * n * n * m ** 4


def cells(H, V):
    return [v + h for v in (0, V[0], V[2]) for h in (0, H[0], H[2])]


out = []
w = out.append


def table(C):
    nm, H, V = C["name"], C["H"], C["V"]
    vals = cells(H, V)
    assert len(set(vals)) == 9
    prod = 1
    for x in H + V:
        prod *= x
    split = sorted({p for p in range(2, 100) if prod % p == 0 and p % 3 == 1
                    and all(p % d for d in range(2, p))})
    w(f"/-! ### Control `{nm}`: H = {H}, V = {V} -/\n")
    w(f"def {nm}Cells : List ℕ := {vals}\n")
    w(f"theorem {nm}_distinct : {nm}Cells.Nodup := by decide\n")
    w(f"theorem {nm}_apFree : ∀ a ∈ {nm}Cells, ∀ b ∈ {nm}Cells, ∀ c ∈ {nm}Cells,\n"
      f"    a + c = 2 * b → a = c := by decide\n")
    disj = " ∨ ".join(f"p = {s}" for s in split)
    w(f"/-- Split primes of the axis product `{'·'.join(map(str, H + V))}`. -/")
    w(f"theorem {nm}_split_support (p : ℕ) (hp : p.Prime) (h1 : p % 3 = 1)\n"
      f"    (hd : p ∣ {'*'.join(map(str, H + V))}) : {disj} := by\n"
      f"  have hm := (Nat.mem_primeFactorsList (by norm_num)).mpr ⟨hp, hd⟩\n"
      f"  rw [show ({'*'.join(map(str, H + V))} : ℕ) = {prod} by norm_num] at hm\n"
      f"  simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm\n"
      f"  omega\n")
    faces, nts = [], []
    k = 0
    for v in V:
        for h in H:
            g = gcd(v, h)
            m, n = v // g, h // g
            X, Y = map(F, C["pts"][k])
            k += 1
            assert X > 0 and on_curve(m, n, X, Y) and Y != 0
            faces.append((v, h, m, n, g, X, Y))
    w(f"/-- The supplied points on the nine reduced face curves `m/n = V/H`, row-major. -/")
    w(f"theorem {nm}_points :")
    w("    " + " ∧\n    ".join(
        f"PositivePoint {m} {n}" for (_, _, m, n, _, _, _) in faces) + " := by")
    w("  refine ⟨" + ", ".join("?_" for _ in faces) + "⟩")
    for (_, _, m, n, _, X, Y) in faces:
        w(f"  · exact ⟨{q(X)}, {q(Y)}, by norm_num, by norm_num⟩")
    w("")
    w(f"/-- All nine face curves of the shape, at the actual gaps, have a point with `X > 0`. -/")
    w(f"theorem {nm}_faces :")
    w("    " + " ∧\n    ".join(f"PositivePoint {v} {h}" for (v, h, *_) in faces) + " := by")
    names = ", ".join(f"p{i}" for i in range(9))
    w(f"  obtain ⟨{names}⟩ := {nm}_points")
    w("  refine ⟨" + ", ".join("?_" for _ in faces) + "⟩")
    for i, (v, h, m, n, g, X, Y) in enumerate(faces):
        if g == 1:
            w(f"  · exact p{i}")
        else:
            w(f"  · exact scale (g := {g}) (by norm_num) (by norm_num) (by norm_num) p{i}")
    w("")
    # non-torsion certificates
    for i, (v, h, m, n, g, X, Y) in enumerate(faces):
        A, B = short(m, n)
        x = X + 3 * n * n
        lam = (3 * x * x + A) / (2 * Y)
        x2 = lam * lam - 2 * x
        assert x2.denominator != 1
        w(f"/-- `2P` on the short model of `m/n = {m}/{n}` has `x = {x2}`, not an integer. -/")
        w(f"theorem {nm}_nontorsion_{i} (hNL : NagellLutz ({A}) ({B})) :\n"
          f"    ∃ h, ¬ IsOfFinAddOrder (Point.some ({q(X)} + 3 * ({n} : ℚ) ^ 2) {q(Y)} h :\n"
          f"      (W ({A}) ({B})).toAffine.Point) :=\n"
          f"  nontorsion hNL (m := {m}) (n := {n}) (by norm_num) (by norm_num) (by norm_num)\n"
          f"    (by norm_num) (not_int_of_eq (c := {q(x2)}) (by norm_num) ({x2.numerator})\n"
          f"      {x2.denominator} (by norm_num) (by norm_num))\n")


w("""import RectangleQuotient

/-!
# Controls for the nine rectangle quotients

For positive axis gaps `H = (h₁, h₂, h₁+h₂)` and `V = (v₁, v₂, v₁+v₂)` every rectangle of a grid
gives a point with `X > 0` on `Y² = X³ + (3HX + 4HV²)²` (`RectangleQuotient.grid_ratio_point`,
vertical gap `m = V`, horizontal gap `n = H`).  This file checks explicit points for three shapes,
so the nine-curve test alone cannot exclude them:

* `kacperA` (H = 3, 228, 231; V = 60, 70, 130) and `kacperB` (H = 1, 13, 14; V = 45, 60, 105):
  the supplied points on the nine reduced face curves, nine distinct offsets without a three-term
  progression, the split primes of the axis product, and for every point a doubling certificate:
  on the integral short model `y² = x³ + A x + B` (`x = X + 3n²`) the point has `y ≠ 0` and `2P`
  has non-integral `x`, so under the Nagell–Lutz theorem (`NagellLutz`, a hypothesis here) the
  point has infinite order.
* `shape18` (h = 5, 53; v = 34, 47): explicit points with `X > 0` on all nine face curves and on
  all nine transposed curves (gaps exchanged), nine distinct offsets without a three-term
  progression.

Which supplied points come from rectangles (the lift and common-`t` conditions) is treated
elsewhere.
-/

namespace OMA.SemiMagicCubes.NineQuotientControl

open RectangleQuotient WeierstrassCurve WeierstrassCurve.Affine

/-- The curve only depends on the ratio `m/n`. -/
theorem scale {m n g M N : ℚ} (hg : 0 < g) (hM : g * m = M) (hN : g * n = N)
    (h : PositivePoint m n) : PositivePoint M N := by
  obtain ⟨X, Y, hX, hY⟩ := h
  subst hM hN
  exact ⟨g ^ 2 * X, g ^ 3 * Y, by positivity, by linear_combination g ^ 6 * hY⟩

/-- The integral short model `y² = x³ + A x + B`. -/
def W (A B : ℤ) : WeierstrassCurve ℚ := ⟨0, 0, 0, A, B⟩

/-- The translation `x = X + 3n²` takes the face curve to the short model. -/
theorem short_model (m n X Y : ℚ) : Y ^ 2 = X ^ 3 + (3 * n * X + 4 * n * m ^ 2) ^ 2 ↔
    Y ^ 2 = (X + 3 * n ^ 2) ^ 3 + (24 * n ^ 2 * m ^ 2 - 27 * n ^ 4) * (X + 3 * n ^ 2) +
      (54 * n ^ 6 - 72 * n ^ 4 * m ^ 2 + 16 * n ^ 2 * m ^ 4) := by
  constructor <;> intro h <;> linear_combination h

/-- The Nagell–Lutz theorem for the short model, used as a hypothesis: a point of finite order
has integral `x`. -/
def NagellLutz (A B : ℤ) : Prop :=
  ∀ (x y : ℚ) (h : (W A B).toAffine.Nonsingular x y),
    IsOfFinAddOrder (Point.some x y h) → ∃ k : ℤ, x = k

theorem nonsingular {A B : ℤ} {x y : ℚ} (he : y ^ 2 = x ^ 3 + A * x + B) (hy : y ≠ 0) :
    (W A B).toAffine.Nonsingular x y := by
  rw [nonsingular_iff']
  refine ⟨by rw [equation_iff]; simp only [W]; linear_combination he, Or.inr ?_⟩
  simp only [W]
  intro h
  exact hy (by linarith)

/-- Doubling certificate: `y ≠ 0` and `x(2P)` is not an integer, so `P` has infinite order
under Nagell–Lutz. -/
theorem nontorsion_of_double {A B : ℤ} (hNL : NagellLutz A B) {x y : ℚ}
    (h : (W A B).toAffine.Nonsingular x y) (hy : y ≠ 0)
    (hint : ∀ k : ℤ, ((3 * x ^ 2 + A) / (2 * y)) ^ 2 - 2 * x ≠ k) :
    ¬ IsOfFinAddOrder (Point.some x y h : (W A B).toAffine.Point) := by
  intro hP
  have hne : y ≠ (W A B).toAffine.negY x y := by
    simp only [negY, W]
    intro e
    exact hy (by linarith)
  have h2 := hP.add hP
  rw [Point.add_self_of_Y_ne hne] at h2
  obtain ⟨k, hk⟩ := hNL _ _ _ h2
  apply hint k
  rw [← hk, slope_of_Y_ne rfl hne]
  simp only [addX, negY, W]
  ring

/-- An explicit non-integer: `e = num/den` with `den ∤ num`. -/
theorem not_int_of_eq {e c : ℚ} (he : e = c) (num : ℤ) (den : ℕ) (hc : c * den = num)
    (hnd : ¬ (den : ℤ) ∣ num) : ∀ k : ℤ, e ≠ k := by
  intro k hk
  apply hnd
  refine ⟨k, ?_⟩
  have : (num : ℚ) = (den : ℚ) * k := by rw [← hc, ← he, hk]; ring
  exact_mod_cast this

/-- The certificate from the face-curve point `(X, Y)` of ratio `m/n`. -/
theorem nontorsion {A B : ℤ} (hNL : NagellLutz A B) {X Y m n : ℚ}
    (hA : (A : ℚ) = 24 * n ^ 2 * m ^ 2 - 27 * n ^ 4)
    (hB : (B : ℚ) = 54 * n ^ 6 - 72 * n ^ 4 * m ^ 2 + 16 * n ^ 2 * m ^ 4)
    (he : Y ^ 2 = X ^ 3 + (3 * n * X + 4 * n * m ^ 2) ^ 2) (hy : Y ≠ 0)
    (hint : ∀ k : ℤ, ((3 * (X + 3 * n ^ 2) ^ 2 + A) / (2 * Y)) ^ 2 - 2 * (X + 3 * n ^ 2) ≠ k) :
    ∃ h, ¬ IsOfFinAddOrder (Point.some (X + 3 * n ^ 2) Y h : (W A B).toAffine.Point) := by
  have he' : Y ^ 2 = (X + 3 * n ^ 2) ^ 3 + A * (X + 3 * n ^ 2) + B := by
    rw [hA, hB]
    exact (short_model m n X Y).mp he
  exact ⟨nonsingular he' hy, nontorsion_of_double hNL (nonsingular he' hy) hy hint⟩

/-- A point whose own `x` is not an integer has infinite order under Nagell–Lutz. -/
theorem nontorsion_direct {A B : ℤ} (hNL : NagellLutz A B) {X Y m n : ℚ}
    (hA : (A : ℚ) = 24 * n ^ 2 * m ^ 2 - 27 * n ^ 4)
    (hB : (B : ℚ) = 54 * n ^ 6 - 72 * n ^ 4 * m ^ 2 + 16 * n ^ 2 * m ^ 4)
    (he : Y ^ 2 = X ^ 3 + (3 * n * X + 4 * n * m ^ 2) ^ 2) (hy : Y ≠ 0)
    (hint : ∀ k : ℤ, X + 3 * n ^ 2 ≠ k) :
    ∃ h, ¬ IsOfFinAddOrder (Point.some (X + 3 * n ^ 2) Y h : (W A B).toAffine.Point) := by
  have he' : Y ^ 2 = (X + 3 * n ^ 2) ^ 3 + A * (X + 3 * n ^ 2) + B := by
    rw [hA, hB]
    exact (short_model m n X Y).mp he
  refine ⟨nonsingular he' hy, fun hP => ?_⟩
  obtain ⟨k, hk⟩ := hNL _ _ _ hP
  exact hint k hk

""")


table(C1)
table(C2)

# the 18-curve control
H18, V18 = (5, 53, 58), (34, 47, 81)
vals = cells(H18, V18)
w("/-! ### Control `shape18`: H = (5, 53, 58), V = (34, 47, 81), both orientations -/\n")
w(f"def shape18Cells : List ℕ := {vals}\n")
w("theorem shape18_distinct : shape18Cells.Nodup := by decide\n")
w("theorem shape18_apFree : ∀ a ∈ shape18Cells, ∀ b ∈ shape18Cells, ∀ c ∈ shape18Cells,\n"
  "    a + c = 2 * b → a = c := by decide\n")
w("/-- The axis product `5·53·58·34·47·81` has no prime `≡ 1 (mod 3)`. -/")
w("theorem shape18_no_split (p : ℕ) (hp : p.Prime) (h1 : p % 3 = 1)\n"
  "    (hd : p ∣ 5*53*58*34*47*81) : False := by\n"
  "  have hm := (Nat.mem_primeFactorsList (by norm_num)).mpr ⟨hp, hd⟩\n"
  f"  rw [show (5*53*58*34*47*81 : ℕ) = {5*53*58*34*47*81} by norm_num] at hm\n"
  "  simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm\n"
  "  omega\n")
faces = [(v, h) for v in V18 for h in H18]
pairs = faces + [(h, v) for (v, h) in faces]
w("/-- Points with `X > 0` on the nine face curves and the nine transposed curves. -/")
w("theorem shape18_points :")
w("    " + " ∧\n    ".join(f"PositivePoint {a} {b}" for (a, b) in pairs) + " := by")
w("  refine ⟨" + ", ".join("?_" for _ in pairs) + "⟩")
for (a, b) in pairs:
    X, Y = map(F, S18[(a, b)])
    assert X > 0 and on_curve(a, b, X, Y)
    w(f"  · exact ⟨{q(X)}, {q(Y)}, by norm_num, by norm_num⟩")
w("")
for i, (a, b) in enumerate(pairs):
    X, Y = map(F, S18[(a, b)])
    A, B = short(a, b)
    x = X + 3 * b * b
    if x.denominator != 1:
        w(f"theorem shape18_nontorsion_{i} (hNL : NagellLutz ({A}) ({B})) :\n"
          f"    ∃ h, ¬ IsOfFinAddOrder (Point.some ({q(X)} + 3 * ({b} : ℚ) ^ 2) {q(Y)} h :\n"
          f"      (W ({A}) ({B})).toAffine.Point) :=\n"
          f"  nontorsion_direct hNL (m := {a}) (n := {b}) (by norm_num) (by norm_num) (by norm_num)\n"
          f"    (by norm_num) (not_int_of_eq (c := {q(x)}) (by norm_num) ({x.numerator})\n"
          f"      {x.denominator} (by norm_num) (by norm_num))\n")
    else:
        lam = (3 * x * x + A) / (2 * Y)
        x2 = lam * lam - 2 * x
        assert x2.denominator != 1
        w(f"theorem shape18_nontorsion_{i} (hNL : NagellLutz ({A}) ({B})) :\n"
          f"    ∃ h, ¬ IsOfFinAddOrder (Point.some ({q(X)} + 3 * ({b} : ℚ) ^ 2) {q(Y)} h :\n"
          f"      (W ({A}) ({B})).toAffine.Point) :=\n"
          f"  nontorsion hNL (m := {a}) (n := {b}) (by norm_num) (by norm_num) (by norm_num)\n"
          f"    (by norm_num) (not_int_of_eq (c := {q(x2)}) (by norm_num) ({x2.numerator})\n"
          f"      {x2.denominator} (by norm_num) (by norm_num))\n")
w("""#print axioms kacperA_faces
#print axioms kacperB_faces
#print axioms kacperA_nontorsion_0
#print axioms kacperB_nontorsion_0
#print axioms kacperA_split_support
#print axioms kacperB_split_support
#print axioms shape18_points
#print axioms shape18_nontorsion_0
#print axioms shape18_no_split

end OMA.SemiMagicCubes.NineQuotientControl

/- ## Status (2026-11-30)

Generated by `nine_quotient_control_gen.py`.  Checked with pinned Lean 4.33.1 (formal-conjectures
9097e2f9) in import order `ResearchClaims RectangleQuotient NineQuotientControl`: exit 0, no
warnings; every axiom report lists only `propext`, `Classical.choice` and `Quot.sound`; no
`sorry`, `native_decide` or new axioms.  `NagellLutz A B` is a hypothesis of the non-torsion
theorems, not an axiom.  Ranks, and the rank-zero reciprocal curves of the supplied tables, are
PARI computations (`nine_quotient_control.log`), not checked here.
-/""")
open("NineQuotientControl.lean", "w").write("\n".join(out) + "\n")
print("written", sum(len(x) for x in out))
