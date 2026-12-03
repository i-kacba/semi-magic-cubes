import ExclusiveDiagonal3926HeightArith

/-! # The tripling height bound on `y² = x³ + 31629376`

This is the instance of the generic `ExclusiveDiagonal3926HeightArith.triple_height_of` for the
tripling forms of `y² = x³ + D`, `D = 31629376 = 16·1406²`. Those forms are
`F = a⁹ − 96D a⁶b³ + 48D² a³b⁶ + 64D³ b⁹` and `G = 9a²b(a³ + 4D b³)²`.

The cofactor identities are weighted-homogeneous (`a` of weight 1, `D` of weight 3). So the
cofactors of `y² = x³ + 784` scale by powers of `D`: `R_b = 124416 D⁵`, `R_a = 243`. `ring`
checks them. -/

namespace OMA.SemiMagicCubes.ExclusiveDiagonal1406HeightArith

open ExclusiveDiagonalHeight (H form form_bound)

def Fab6 (a b : ℤ) : ℤ := a ^ 9 - 96 * 31629376 * a ^ 6 * b ^ 3 +
  48 * 31629376 ^ 2 * a ^ 3 * b ^ 6 + 64 * 31629376 ^ 3 * b ^ 9

def Gab6 (a b : ℤ) : ℤ := 9 * a ^ 2 * b * (a ^ 3 + 4 * 31629376 * b ^ 3) ^ 2

/-- `1944D², 1044D, 135` at `b⁸, a³b⁵, a⁶b²`. -/
def Ub6 : List ℤ := [1944811476434386944, 0, 0, 33021068544, 0, 0, 135, 0, 0]
/-- `-1112D², 1444D, -15` at `ab⁷, a⁴b⁴, a⁷b`. -/
def Wb6 : List ℤ := [0, -1112464177878106112, 0, 0, 45672818944, 0, 0, -15, 0]
/-- `3600D², 1836D, 243` at `a²b⁶, a⁵b³, a⁸`. -/
def Ua6 : List ℤ := [0, 0, 3601502734137753600, 0, 0, 58071534336, 0, 0, 243]
/-- `-1600D³, -1216D², 2388D` at `b⁸, a³b⁵, a⁶b²`. -/
def Wa6 : List ℤ :=
  [-50628126285809353071001600, 0, 0, -1216507590197641216, 0, 0, 75530949888, 0, 0]

/-- `R_b = 124416·D⁵`. -/
theorem ident_b6 (a b : ℤ) : form Ub6 a b * Fab6 a b + form Wb6 a b * Gab6 a b =
    3938486441240459314334341997659640001724416 * b ^ 17 := by
  simp only [Ub6, Wb6, form, Fab6, Gab6, List.length_cons, List.length_nil]
  ring

theorem ident_a6 (a b : ℤ) : form Ua6 a b * Fab6 a b + form Wa6 a b * Gab6 a b = 243 * a ^ 17 := by
  simp only [Ua6, Wa6, form, Fab6, Gab6, List.length_cons, List.length_nil]
  ring

/-- The constant of the tripling bound: `S · 243 · R_b`. -/
def C6 : ℤ := 50628131103819811008880883 *
  (243 * 3938486441240459314334341997659640001724416)

/-- **Tripling lower bound on `y² = x³ + 31629376`.** For reduced `a/b` and
`q · G(a,b) = F(a,b)`, `max(|a|, b)⁹ ≤ C₆ · max(|num q|, den q)`. -/
theorem triple_height6 {a b : ℤ} (hb : 0 < b) (cop : IsCoprime a b) {q : ℚ}
    (hq : q * Gab6 a b = Fab6 a b) :
    max |a| b ^ 9 ≤ C6 * max |q.num| q.den :=
  ExclusiveDiagonal3926HeightArith.triple_height_of (F := Fab6) (G := Gab6) (Ub := Ub6)
    (Wb := Wb6) (Ua := Ua6) (Wa := Wa6) (Rb := 3938486441240459314334341997659640001724416)
    (Ra := 243) (S := 50628131103819811008880883) (by norm_num) (by norm_num)
    (by norm_num [Ub6, Wb6]) (by norm_num [Ua6, Wa6]) rfl rfl rfl rfl ident_b6 ident_a6 hb cop hq

end OMA.SemiMagicCubes.ExclusiveDiagonal1406HeightArith

#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal1406HeightArith.ident_b6
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal1406HeightArith.triple_height6
