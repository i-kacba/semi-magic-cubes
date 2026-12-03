import WholeSquareScalarEqualFiniteness

/-! # Independent review: the equal Vandermonde levels `R = ±1`

Review of `WholeSquareScalarRatio.md`, section "Finiteness of all positive
rational grids at R=1,-1". The statements below were derived independently
of the author's text and are proved without new axioms.

Conventions. `X r` (even) and `Y c` (odd) are the centred cubed transversal
products, `X 2 = -X 0 - X 1`, `Y 2 = -Y 0 - Y 1`. The mixed plane is
`L r c : Y c = X r`, and the split cubic is `B₁ : V(Y) = V(X)`. The cyclic
matching `k` is the set of planes with `r = c + k`; they contain the
permutation line `ℓ_k : Y c = X (c + k)`. Score characters are the digit
matrices `u r + v c` over `𝔽₃` with `Σu + Σv = 0`, normalized by `u 0 = 0`.

Proved here.
1. Inertia: score characters have zero charge on every permutation line,
   every residual conic is ramified, and any two distinct conics have
   independent inertia.
2. One extra radical: the three cyclic matchings agree modulo score
   characters, the matching is not a score character, and its charge on
   every permutation line is zero.
3. Centres: every mixed plane section of `B₁` is a permutation line times a
   nondegenerate residual conic; the 27 cross-pencil conic pairs meet at 27
   distinct points, each lying on exactly two of the nine conics.
4. Scores: the author's `configuration` formula makes every cubed transversal
   `κ` times its six-point score, with one common `κ`. Hence the three
   radicands `x(x-1)` differ by explicit cubes of transversal-product
   ratios on every additive grid, and one cube root of `-x₀(x₀-1)` yields
   all three Fermat coordinates over `ℚ(ω)`.
5. Both ties: the three curves `u_j u_k = c`, `u_l = -1/c` (`c³ = 1`) are
   `(t, 1-t, 1/2)`, `(t, t/(t-1), 2)`, `(t, 1/t, -1)`, and on every ordering
   of each both oriented Vandermondes vanish.
6. Real points: every point of `w³ = u³ - 1` with `u ū = 1` is fixed by one
   of the three involutions `(u,w) ↦ (1/ū, -ωᵏ w̄/ū)`.
7. Fixed configuration: the Kummer group over the pole line has 81
   characters, 54 ramified at each of the six marks; Riemann–Hurwitz
   arithmetic gives genus 82.

Not formalized (written arguments using standard results): smoothness of an
abelian cover whose branch curves are smooth with normal crossings and
independent inertia; étaleness of a cyclic cover `t³ = f` with
`div f = 3D` on a smooth surface; `F_i·F_j = 1` and `F_i² = 0` for the
conic pencils; Chevalley–Weil with Hermite–Minkowski; Mordell–Weil and
Faltings' Mordell–Lang; the analytic step that an antiholomorphic involution
with infinitely many fixed points on an irreducible curve preserves it;
Faltings' theorem on the genus-82 fibre; Riemann–Hurwitz itself. -/
namespace OMA.SemiMagicCubes.WholeSquareScalarEqualReview
open WholeSquareScalarMonodromy (evenV oddV)
open WholeSquareVandermondeDirection (alt)

abbrev F := ZMod 3
abbrev I := Fin 3

/- ### 1–2. Characters of the split score cover -/

/-- Score character `u r + v c` on the plane `L r c`, with `u 0 = 0`. -/
def score (a b c d e : F) (r col : I) : F := ![0,a,b] r + ![c,d,e] col
def charge (a b c d e : F) : F := a+b+c+d+e
/-- Digit matrix of the cyclic matching `k`. -/
def cyc (k r col : I) : F := if r = col + k then 1 else 0

/-- Score characters are unramified along every permutation line. -/
theorem score_line_charge : ∀ a b c d e : F, charge a b c d e = 0 → ∀ k : I,
    score a b c d e k 0 + score a b c d e (k+1) 1 + score a b c d e (k+2) 2 = 0 := by
  decide +kernel

/-- Every residual conic is a branch curve of the score cover. -/
theorem conic_ramified : ∀ r col : I, ∃ a b c d e : F,
    charge a b c d e = 0 ∧ score a b c d e r col ≠ 0 := by
  decide +kernel

/-- Two distinct conics have independent inertia, so the normalized score
cover is smooth above each of their crossings. -/
theorem crossing_independent : ∀ r col r' col' : I, (r ≠ r' ∨ col ≠ col') →
    (∃ a b c d e : F, charge a b c d e = 0 ∧
      score a b c d e r col = 1 ∧ score a b c d e r' col' = 0) ∧
    (∃ a b c d e : F, charge a b c d e = 0 ∧
      score a b c d e r col = 0 ∧ score a b c d e r' col' = 1) := by
  decide +kernel

/-- The three Fermat radicands define one class modulo score characters. -/
theorem matchings_agree : ∀ k : I, ∃ a b c d e : F, charge a b c d e = 0 ∧
    ∀ r col : I, cyc k r col - cyc 0 r col = score a b c d e r col := by
  decide +kernel

/-- The matching is a genuine extra cubic character. -/
theorem matching_new (u v : I → F) : ¬ ∀ r col : I, cyc 0 r col = u r + v col := by
  intro h
  have e : cyc 0 0 0 + cyc 0 1 1 = cyc 0 0 1 + cyc 0 1 0 := by
    simp only [h]; ring
  exact absurd e (by decide)

/-- The matching has zero charge on each permutation line. -/
theorem matching_line_charge : ∀ k l : I,
    cyc k l 0 + cyc k (l+1) 1 + cyc k (l+2) 2 = 0 := by
  decide +kernel

/- ### 3. Plane sections and the 27 centres -/

structure P4 (R : Type*) where
  X0 : R
  X1 : R
  Y0 : R
  Y1 : R
deriving DecidableEq

section Sections
variable {R : Type*} [CommRing R]

def Xs (p : P4 R) : I → R := ![p.X0, p.X1, -p.X0-p.X1]
def Ys (p : P4 R) : I → R := ![p.Y0, p.Y1, -p.Y0-p.Y1]
def B1 (p : P4 R) : R := alt p.Y0 p.Y1 (-p.Y0-p.Y1) - alt p.X0 p.X1 (-p.X0-p.X1)
def plane (r col : I) (p : P4 R) : R := Ys p col - Xs p r

/-- Coefficients `(A,B,C,D,E,F)` of `A x²+B y²+C z²+D xy+E xz+F yz` in the
plane coordinates `(X0, X1, z)`; `z` is `Y1` when `col = 0`, else `Y0`. -/
def coeff : I → I → ℤ × ℤ × ℤ × ℤ × ℤ × ℤ :=
  ![![(3,-2,-2,-3,-3,-2), (4,-2,-2,-1,-1,2), (3,-2,-2,-3,-3,-2)],
    ![(2,-4,2,1,-2,1), (2,-3,2,3,2,3), (2,-4,2,1,-2,1)],
    ![(4,3,-2,9,1,3), (3,4,-2,9,3,1), (4,3,-2,9,1,3)]]

def free (col : I) (p : P4 R) : R := if col = 0 then p.Y1 else p.Y0

def ternary (q : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) (x y z : R) : R :=
  (q.1 : R)*x^2 + (q.2.1 : R)*y^2 + (q.2.2.1 : R)*z^2 +
    (q.2.2.2.1 : R)*x*y + (q.2.2.2.2.1 : R)*x*z + (q.2.2.2.2.2 : R)*y*z

def conic (r col : I) (p : P4 R) : R := ternary (coeff r col) p.X0 p.X1 (free col p)

/-- The point of `L r col` with free coordinates `X0, X1, z`. -/
def onPlane (r col : I) (X0 X1 z : R) : P4 R :=
  if col = 0 then ⟨X0, X1, ![X0, X1, -X0-X1] r, z⟩
  else if col = 1 then ⟨X0, X1, z, ![X0, X1, -X0-X1] r⟩
  else ⟨X0, X1, z, -z-![X0, X1, -X0-X1] r⟩

def lineConst : I → I → ℤ := ![![-1,-1,-1],![-1,-1,-1],![-1,1,-1]]

def lineF (r col : I) (p : P4 R) : R :=
  ![![p.X1-p.Y1, p.X0+p.X1+p.Y0, p.X1-p.Y0],
    ![p.X0+p.X1+p.Y1, p.X0-p.Y0, p.X0+p.X1+p.Y0],
    ![p.X0-p.Y1, p.X1-p.Y0, p.X0-p.Y0]] r col

def permPoint (k : I) (s t : R) : P4 R :=
  ⟨s, t, ![s, t, -s-t] (0+k), ![s, t, -s-t] (1+k)⟩

theorem onPlane_mem (r col : I) (X0 X1 z : R) : plane r col (onPlane r col X0 X1 z) = 0 := by
  fin_cases r <;> fin_cases col
  all_goals simp [plane, onPlane, Xs, Ys]

/-- Each mixed plane section is the permutation line times the residual conic. -/
theorem section_factor (r col : I) (X0 X1 z : R) :
    B1 (onPlane r col X0 X1 z) = (lineConst r col : R) *
      lineF r col (onPlane r col X0 X1 z) * conic r col (onPlane r col X0 X1 z) := by
  fin_cases r <;> fin_cases col
  all_goals (try simp [B1, onPlane, lineF, lineConst, conic, ternary, coeff, free, alt])
  all_goals ring

/-- The line factor is the cyclic permutation line of the plane's matching. -/
theorem line_factor_perm (k col : I) (s t : R) :
    lineF (col + k) col (permPoint k s t) = 0 := by
  fin_cases k <;> fin_cases col
  all_goals simp [lineF, permPoint]

theorem perm_line_on_B1 (k : I) (s t : R) : B1 (permPoint k s t) = 0 := by
  fin_cases k
  all_goals (try simp [B1, permPoint, alt])
  all_goals ring

theorem perm_line_in_planes (k col : I) (s t : R) :
    plane (col + k) col (permPoint k s t) = 0 := by
  fin_cases k <;> fin_cases col
  all_goals (try simp [plane, permPoint, Xs, Ys])
  all_goals ring

end Sections

/-- Four times the determinant of the symmetric matrix of `ternary q`. -/
def disc (q : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) : ℤ :=
  let A := q.1; let B := q.2.1; let C := q.2.2.1
  let D := q.2.2.2.1; let E := q.2.2.2.2.1; let G := q.2.2.2.2.2
  4*A*B*C + D*E*G - A*G^2 - B*E^2 - C*D^2

theorem disc_det (A B C D E G : ℚ) :
    4 * Matrix.det !![A, D/2, E/2; D/2, B, G/2; E/2, G/2, C] =
      4*A*B*C + D*E*G - A*G^2 - B*E^2 - C*D^2 := by
  rw [Matrix.det_fin_three]
  (try simp)
  all_goals ring

/-- All nine residual conics are nondegenerate, hence smooth. -/
theorem conics_nondegenerate : ∀ r col : I, disc (coeff r col) ≠ 0 := by decide +kernel

/-- The crossings, scaled to integral projective representatives. -/
def crossings : List (P4 ℤ × (I × I) × (I × I)) :=
  [(⟨4,-2,4,4⟩,(0,0),(0,1)), (⟨4,-2,4,-8⟩,(0,0),(0,2)), (⟨4,4,4,-2⟩,(0,0),(1,0)),
   (⟨4,4,4,-8⟩,(0,0),(1,2)), (⟨4,-8,4,-2⟩,(0,0),(2,0)), (⟨4,-8,4,4⟩,(0,0),(2,1)),
   (⟨4,-2,-8,4⟩,(0,1),(0,2)), (⟨4,4,4,4⟩,(0,1),(1,0)), (⟨4,4,-2,4⟩,(0,1),(1,1)),
   (⟨4,-8,-2,4⟩,(0,1),(2,1)), (⟨4,-8,-8,4⟩,(0,1),(2,2)), (⟨4,4,-8,4⟩,(0,2),(1,1)),
   (⟨4,4,-2,-2⟩,(0,2),(1,2)), (⟨4,-8,4,-8⟩,(0,2),(2,0)), (⟨4,-8,-2,-2⟩,(0,2),(2,2)),
   (⟨4,-8,-8,-8⟩,(1,0),(1,1)), (⟨4,-8,-8,16⟩,(1,0),(1,2)), (⟨4,-2,-2,1⟩,(1,0),(2,0)),
   (⟨4,-2,-2,4⟩,(1,0),(2,2)), (⟨4,-8,16,-8⟩,(1,1),(1,2)), (⟨4,-2,-2,-2⟩,(1,1),(2,0)),
   (⟨4,-2,1,-2⟩,(1,1),(2,1)), (⟨4,-2,4,-2⟩,(1,2),(2,1)), (⟨4,-2,1,1⟩,(1,2),(2,2)),
   (⟨4,4,-8,-8⟩,(2,0),(2,1)), (⟨4,4,-8,16⟩,(2,0),(2,2)), (⟨4,4,16,-8⟩,(2,1),(2,2))]

def idx (a : I × I) : ℕ := 3*a.1.val + a.2.val
def pencil (a : I × I) : I := a.1 - a.2

/-- Each listed point is on `B₁` and on exactly the two listed branch conics. -/
theorem crossing_table : ∀ e ∈ crossings, B1 e.1 = 0 ∧ ∀ r col : I,
    ((plane r col e.1 = 0 ∧ conic r col e.1 = 0) ↔ ((r, col) = e.2.1 ∨ (r, col) = e.2.2)) := by
  decide +kernel

/-- The list has 27 distinct points (common first coordinate 4) and contains
every unordered pair of conics from distinct pencils exactly once. -/
theorem crossing_complete : crossings.length = 27 ∧ (crossings.map (·.1)).Nodup ∧
    (∀ e ∈ crossings, e.1.X0 = 4 ∧ idx e.2.1 < idx e.2.2 ∧ pencil e.2.1 ≠ pencil e.2.2) ∧
    (crossings.map (·.2)).Nodup ∧
    ∀ a b : I × I, idx a < idx b → pencil a ≠ pencil b → (a, b) ∈ crossings.map (·.2) := by
  decide +kernel

/- ### 4. Six-point scores and the single Fermat radical -/

section Scores
variable {K : Type*} [Field K]

def E6 (x : I → K) : I → K := ![x 0*(x 1-1), (x 0-1)*x 2, x 1*(x 2-1)]
def O6 (x : I → K) : I → K := ![x 0*(x 2-1), (x 0-1)*x 1, (x 1-1)*x 2]

/-- The author's `configuration`, written for an array of cube values. -/
def config6 (C : I → I → K) (i : I) : K :=
  C i 0 * ((C 0 0 - C 0 1) - (C 0 0 - C 0 2)) / ((C i 0 - (C 0 0 - C 0 2)) * (C 0 0 - C 0 1))

def kappa (C : I → I → K) (b : I → K) : K :=
  C 0 2 * C 1 2 * C 2 2 * (b 0 - b 1)^2 / ((b 2 - b 1) * (b 2 - b 0))

def evenT (C : I → I → K) (r : I) : K := C 0 r * C 1 (r+1) * C 2 (r+2)
/-- The odd transversal, with `c-1 = c+2` and `c-2 = c+1` in `Fin 3`. -/
def oddT (C : I → I → K) (c : I) : K := C 0 c * C 1 (c+2) * C 2 (c+1)

theorem fin_sub (c : I) : c - 1 = c + 2 ∧ c - 2 = c + 1 := by
  revert c; decide

theorem oddT_eq (C : I → I → K) (c : I) : oddT C c = C 0 c * C 1 (c-1) * C 2 (c-2) := by
  rw [oddT, (fin_sub c).1, (fin_sub c).2]

theorem config6_closed (C : I → I → K) (a b : I → K) (add : ∀ i j, C i j = a i + b j)
    (i : I) : config6 C i = (a i + b 0) * (b 2 - b 1) / ((a i + b 2) * (b 0 - b 1)) := by
  simp only [config6, add]
  congr 1 <;> ring

/-- Every cubed transversal is `κ` times its six-point score, with one `κ`. -/
theorem scores_from_configuration (C : I → I → K) (a b : I → K)
    (add : ∀ i j, C i j = a i + b j) (h01 : b 0 - b 1 ≠ 0) (h21 : b 2 - b 1 ≠ 0)
    (h20 : b 2 - b 0 ≠ 0) (hc : ∀ i, a i + b 2 ≠ 0) :
    (∀ r, evenT C r = kappa C b * E6 (config6 C) r) ∧
    (∀ c, oddT C c = kappa C b * O6 (config6 C) c) := by
  have hx := config6_closed C a b add
  have c0 := hc 0
  have c1 := hc 1
  have c2 := hc 2
  constructor
  · intro r
    fin_cases r
    all_goals simp only [evenT, kappa, E6, hx, add]
    all_goals (try simp)
    all_goals field_simp
    all_goals ring
  · intro c
    fin_cases c
    all_goals simp only [oddT, kappa, O6, hx, add]
    all_goals (try simp)
    all_goals field_simp
    all_goals ring

theorem radicands_agree (x : I → K) :
    x 0*(x 0-1) * (O6 x 1 * O6 x 2^2) = x 1*(x 1-1) * (E6 x 0 * E6 x 1^2) ∧
    x 1*(x 1-1) * (E6 x 1^2 * E6 x 2) = x 2*(x 2-1) * (O6 x 1^2 * O6 x 2) := by
  constructor
  all_goals (try simp [E6, O6])
  all_goals ring

/-- On every additive grid the Fermat radicands of the first two rows differ
by the cube of a ratio of transversal products. -/
theorem grid_radicands (C : I → I → K) (a b : I → K)
    (add : ∀ i j, C i j = a i + b j) (h01 : b 0 - b 1 ≠ 0) (h21 : b 2 - b 1 ≠ 0)
    (h20 : b 2 - b 0 ≠ 0) (hc : ∀ i, a i + b 2 ≠ 0) :
    config6 C 0 * (config6 C 0 - 1) * (oddT C 1 * oddT C 2^2) =
      config6 C 1 * (config6 C 1 - 1) * (evenT C 0 * evenT C 1^2) ∧
    config6 C 1 * (config6 C 1 - 1) * (evenT C 1^2 * evenT C 2) =
      config6 C 2 * (config6 C 2 - 1) * (oddT C 1^2 * oddT C 2) := by
  obtain ⟨he, ho⟩ := scores_from_configuration C a b add h01 h21 h20 hc
  obtain ⟨r1, r2⟩ := radicands_agree (config6 C)
  rw [he 0, he 1, he 2, ho 1, ho 2]
  exact ⟨by linear_combination (kappa C b)^3 * r1, by linear_combination (kappa C b)^3 * r2⟩

theorem cube_values (t : I → I → K) (r c : I) :
    evenT (fun i j => t i j^3) r = (t 0 r * t 1 (r+1) * t 2 (r+2))^3 ∧
    oddT (fun i j => t i j^3) c = (t 0 c * t 1 (c+2) * t 2 (c+1))^3 := by
  constructor <;> simp only [evenT, oddT] <;> ring

theorem eisenstein_cube {ω : K} (p : ω^2+ω+1=0) : 3*(ω-ω^2) = -(ω-ω^2)^3 := by
  linear_combination (ω-ω^2)*(ω^2-3*ω+3)*p

/-- A cube root of `-t(t-1)` gives the Fermat coordinate over `ℚ(ω)`. -/
theorem fermat_single_radical {ω t y : K} (p : ω^2+ω+1=0) (n : t+ω^2 ≠ 0)
    (hy : y^3 = -(t*(t-1))) :
    ((ω-ω^2)*y/(t+ω^2))^3 = ((t+ω)/(t+ω^2))^3 - 1 := by
  have f := WholeSquareScalarEqualFiniteness.fermat_pencil p t
  have c := eisenstein_cube p
  simp only [div_pow, mul_pow]
  rw [hy, div_sub_one (pow_ne_zero 3 n)]
  congr 1
  linear_combination (-1:K)*f - t*(t-1)*c

end Scores

/- ### 5. Elliptic translates with one constant coordinate -/

def bothTie (x y z : ℚ) : Prop := evenV x y z = 0 ∧ oddV x y z = 0

theorem swap01 (x y z : ℚ) : evenV y x z = oddV x y z ∧ oddV y x z = evenV x y z := by
  constructor <;> simp only [evenV, oddV, alt] <;> ring

theorem swap12 (x y z : ℚ) : evenV x z y = oddV x y z ∧ oddV x z y = evenV x y z := by
  constructor <;> simp only [evenV, oddV, alt] <;> ring

theorem tie_swap01 {x y z : ℚ} (h : bothTie x y z) : bothTie y x z := by
  obtain ⟨a, b⟩ := swap01 x y z
  exact ⟨a.trans h.2, b.trans h.1⟩

theorem tie_swap12 {x y z : ℚ} (h : bothTie x y z) : bothTie x z y := by
  obtain ⟨a, b⟩ := swap12 x y z
  exact ⟨a.trans h.2, b.trans h.1⟩

/-- Both ties are invariant under every reordering of the three rows. -/
theorem every_order {x y z : ℚ} (h : bothTie x y z) :
    bothTie x z y ∧ bothTie y x z ∧ bothTie y z x ∧ bothTie z x y ∧ bothTie z y x :=
  ⟨tie_swap12 h, tie_swap01 h, tie_swap12 (tie_swap01 h),
    tie_swap01 (tie_swap12 h), tie_swap12 (tie_swap01 (tie_swap12 h))⟩

theorem ties_c_one (t : ℚ) : bothTie t (1-t) (1/2) := by
  constructor <;> simp only [evenV, oddV, alt] <;> ring

theorem ties_c_omega {t y : ℚ} (h : (t-1)*(y-1) = 1) : bothTie t y 2 := by
  constructor
  · simp only [evenV, alt]
    linear_combination (t*(y-1) - (t-1)*2) * ((t-1)*2 - y*(2-1)) * h
  · simp only [oddV, alt]
    linear_combination -(t*(2-1) - (y-1)*2) * ((t-1)*y - (y-1)*2) * h

theorem ties_c_omega_sq {t y : ℚ} (h : t*y = 1) : bothTie t y (-1) := by
  constructor
  · simp only [evenV, alt]
    linear_combination (t*(y-1) - y*(-1-1)) * ((t-1)*(-1) - y*(-1-1)) * h
  · simp only [oddV, alt]
    linear_combination (t*(-1-1) - (t-1)*y) * (t*(-1-1) - (y-1)*(-1)) * h

section Mobius
variable {K : Type*} [Field K] {ω : K}

/-- In `u = (x+ω)/(x+ω²)`, the three curves are `u(t)u(y)=c`, `c·u(m)=-1`.
For `m = 1/2` the second identity is stated after doubling. -/
theorem curve_c_one (p : ω^2+ω+1=0) (t : K) :
    (t+ω)*((1-t)+ω) = (t+ω^2)*((1-t)+ω^2) ∧ (1+2*ω) = -(1+2*ω^2) := by
  constructor
  · linear_combination ω*(1-ω)*p
  · linear_combination 2*p

theorem curve_c_omega (p : ω^2+ω+1=0) {t y : K} (h : (t-1)*(y-1) = 1) :
    (t+ω)*(y+ω) = ω*((t+ω^2)*(y+ω^2)) ∧ ω*(2+ω) = -(2+ω^2) := by
  constructor
  · linear_combination (1-ω)*h + (1-ω)*(t+y+ω^2)*p
  · linear_combination 2*p

theorem curve_c_omega_sq (p : ω^2+ω+1=0) {t y : K} (h : t*y = 1) :
    (t+ω)*(y+ω) = ω^2*((t+ω^2)*(y+ω^2)) ∧ ω^2*(-1+ω) = -(-1+ω^2) := by
  constructor
  · linear_combination (1-ω^2)*h + (1-ω)*(1+ω^3+(t+y)*ω)*p
  · linear_combination (ω-1)*p

end Mobius

/- ### 6. Each real point is fixed by one of three involutions -/

theorem real_point_fixed {ω u w : ℂ} (p : ω^2+ω+1=0)
    (unit : u * (starRingEnd ℂ) u = 1) (curve : w^3 = u^3-1) :
    ∃ k : ℕ, k < 3 ∧ w = -(ω^k * (starRingEnd ℂ) w * u) := by
  have cw : ((starRingEnd ℂ) w)^3 = ((starRingEnd ℂ) u)^3 - 1 := by
    rw [← map_pow, curve, map_sub, map_pow, map_one]
  have hb : (-((starRingEnd ℂ) w * u))^3 = w^3 := by
    have e : (-((starRingEnd ℂ) w * u))^3 = -(((starRingEnd ℂ) w)^3 * u^3) := by ring
    rw [e, cw, curve]
    linear_combination -((u*(starRingEnd ℂ) u)^2 + u*(starRingEnd ℂ) u + 1) * unit
  have fac : (w - -((starRingEnd ℂ) w * u)) * (w - ω*(-((starRingEnd ℂ) w * u))) *
      (w - ω^2*(-((starRingEnd ℂ) w * u))) = 0 := by
    linear_combination (-w^2*(-((starRingEnd ℂ) w * u)) +
      ω*w*(-((starRingEnd ℂ) w * u))^2 - (ω-1)*(-((starRingEnd ℂ) w * u))^3)*p - hb
  rcases mul_eq_zero.mp fac with h | h
  · rcases mul_eq_zero.mp h with h | h
    · exact ⟨0, by norm_num, by linear_combination h⟩
    · exact ⟨1, by norm_num, by linear_combination h⟩
  · exact ⟨2, by norm_num, by linear_combination h⟩

/- ### 7. The fixed-configuration fibre -/

theorem pole_characters :
    (Finset.univ.filter (fun q : (F × F × F) × (F × F × F) =>
      q.1.1+q.1.2.1+q.1.2.2 = 0 ∧ q.2.1+q.2.2.1+q.2.2.2 = 0)).card = 81 ∧
    (Finset.univ.filter (fun q : (F × F × F) × (F × F × F) =>
      q.1.1+q.1.2.1+q.1.2.2 = 0 ∧ q.2.1+q.2.2.1+q.2.2.2 = 0 ∧ q.1.1 ≠ 0)).card = 54 := by
  decide +kernel

theorem pole_genus : (2*82-2 : ℤ) = 81*(-2) + 6*(81-81/3) := by norm_num

#print axioms score_line_charge
#print axioms conic_ramified
#print axioms crossing_independent
#print axioms matchings_agree
#print axioms matching_new
#print axioms matching_line_charge
#print axioms onPlane_mem
#print axioms section_factor
#print axioms line_factor_perm
#print axioms perm_line_on_B1
#print axioms perm_line_in_planes
#print axioms disc_det
#print axioms conics_nondegenerate
#print axioms crossing_table
#print axioms crossing_complete
#print axioms config6_closed
#print axioms fin_sub
#print axioms oddT_eq
#print axioms scores_from_configuration
#print axioms radicands_agree
#print axioms grid_radicands
#print axioms cube_values
#print axioms eisenstein_cube
#print axioms fermat_single_radical
#print axioms swap01
#print axioms swap12
#print axioms every_order
#print axioms ties_c_one
#print axioms ties_c_omega
#print axioms ties_c_omega_sq
#print axioms curve_c_one
#print axioms curve_c_omega
#print axioms curve_c_omega_sq
#print axioms real_point_fixed
#print axioms pole_characters
#print axioms pole_genus
end OMA.SemiMagicCubes.WholeSquareScalarEqualReview
