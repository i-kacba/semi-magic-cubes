import WholeSquareInertSpacing

/-! Products of common divisors of the horizontal and vertical root increments. -/

namespace OMA.SemiMagicCubes.WholeSquareRootStepProduct

open ResearchClaims PrimitiveRoots

/-- All four edge increments are taken between roots. A prime shared by the two
divisors must be coprime to the last corner. There is no restriction on its residue. -/
theorem rectangle_product {a b c d A B : ℤ} (cube : a^3+d^3=b^3+c^3)
    (hu : A ∣ b-a) (hu' : A ∣ d-c) (hv : B ∣ c-a) (hv' : B ∣ d-b)
    (unit : IsCoprime (Int.gcd A B : ℤ) d) : A*B ∣ b+c-a-d := by
  let m := b+c-a-d
  have ha : A ∣ m := by
    simpa only [m,show b+c-a-d=(b-a)-(d-c) by ring] using dvd_sub hu hu'
  have hb : B ∣ m := by
    simpa only [m,show b+c-a-d=(c-a)-(d-b) by ring] using dvd_sub hv hv'
  have h3 : (3:ℤ) ∣ m := dvd_trans (by decide : (3:ℤ) ∣ 6)
    (six_dvd_mixed_difference _ _ _ _ cube)
  obtain ⟨k,hk⟩ := h3
  have sq : A*B ∣ m*m := mul_dvd_mul ha hb
  have cross := (mul_dvd_mul hu hv).mul_right (b+c)
  have he : d^2*m = (b-a)*(c-a)*(b+c) - (m*m)*(d+k) := by
    have e : (d+m)^3-d^3 = 3*(b-a)*(c-a)*(b+c) := by
      dsimp [m]; linear_combination -cube
    rw [hk] at e ⊢
    linarith only [e]
  have d2 : A*B ∣ d^2*m := he ▸ dvd_sub cross (sq.mul_right _)
  have am : A*B ∣ A*m := mul_dvd_mul (dvd_refl A) hb
  have bm : A*B ∣ B*m := by simpa [mul_comm] using mul_dvd_mul ha (dvd_refl B)
  have g : A*B ∣ (Int.gcd A B : ℤ)*m := by
    rw [Int.gcd_eq_gcd_ab]
    rw [show (A*Int.gcdA A B+B*Int.gcdB A B)*m =
      (A*m)*Int.gcdA A B + (B*m)*Int.gcdB A B by ring]
    exact dvd_add (am.mul_right _) (bm.mul_right _)
  obtain ⟨s,t,bez⟩ := unit.pow_right (n:=2)
  have e : m = ((Int.gcd A B : ℤ)*m)*s + (d^2*m)*t := by linear_combination -m*bez
  change A*B ∣ m
  conv_rhs => rw [e]
  exact dvd_add (g.mul_right _) (d2.mul_right _)

def RowSteps (g : Grid ℤ) (A : ℤ) := ∀ i j l, A ∣ g i l-g i j

def ColSteps (g : Grid ℤ) (B : ℤ) := ∀ j i k, B ∣ g k j-g i j

theorem grid_product {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    {A B : ℤ} (row : RowSteps g A) (col : ColSteps g B) (i k j l : Fin 3) :
    A*B ∣ g i l+g k j-g i j-g k l := by
  refine rectangle_product (by linarith only [AxialSearch.rectangle hg i k j l])
    (row i j l) (row k j l) (col j i k) (col l i k) ?_
  apply RationalGapDenominator.isCoprime_of_primes
  intro p hp pg pd
  have pa : (p:ℤ) ∣ A := pg.trans (Int.gcd_dvd_left A B)
  have pb : (p:ℤ) ∣ B := pg.trans (Int.gcd_dvd_right A B)
  apply prim p hp
  intro x y
  have h := dvd_add (dvd_add (pa.trans (row x l y)) (pb.trans (col l k x))) pd
  simpa only [sub_add_sub_cancel,sub_add_cancel] using h

/-- The four positive mixed differences telescope on the outside rectangle. -/
theorem span {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    {A B : ℤ} (row : RowSteps g A) (col : ColSteps g B) :
    4*A*B < min (g 0 2-g 0 0) (g 2 0-g 0 0) := by
  have step (i k j l : Fin 3) (ik : i<k) (jl : j<l) :
      A*B ≤ g i l+g k j-g i j-g k l := by
    apply Int.le_of_dvd _ (grid_product hg prim row col i k j l)
    exact mixed_difference_pos _ _ _ _ (hg.2.1 i j) (hg.2.2.1 i jl) (hg.2.2.2.1 j ik)
      (by linarith only [AxialSearch.rectangle hg i k j l])
  have whole : 4*A*B ≤ g 0 2+g 2 0-g 0 0-g 2 2 := by
    linarith only [step 0 1 0 1 (by decide) (by decide),step 0 1 1 2 (by decide) (by decide),
      step 1 2 0 1 (by decide) (by decide),step 1 2 1 2 (by decide) (by decide)]
  apply lt_min <;> linarith only [whole,hg.2.2.2.1 2 (show (0:Fin 3)<2 by decide),
    hg.2.2.1 2 (show (0:Fin 3)<2 by decide)]

/-- The horizontal and vertical step divisors enter the height estimate with
different multiplicities. Transposition exchanges their roles. -/
theorem horizontal_height {g : Grid ℤ} (hg : SortedRootGrid g) {A B : ℤ}
    (ha : 0 < A) (hb : 0 < B) (row : RowSteps g A) (col : ColSteps g B)
    (j l : Fin 3) (jl : j < l) :
    A^3*B^2*(g 2 2)^4 < (g 0 l^3-g 0 j^3)^3 := by
  have top := WholeSquareInertSpacing.square_lt_cube_gap (hg.2.1 0 2)
    (hg.2.2.2.1 2 (show (0:Fin 3)<2 by decide)) hb (col 2 0 2)
  have left : B*(g 2 2)^2 < (g 2 l)^3 := by
    linarith only [top,AxialSearch.rectangle hg 0 2 l 2,pow_pos (hg.2.1 0 l) 3]
  have step := WholeSquareInertSpacing.square_lt_cube_gap (hg.2.1 2 j)
    (hg.2.2.1 2 jl) ha (row 2 j l)
  have right : A*(g 2 l)^2 < g 0 l^3-g 0 j^3 := by
    linarith only [step,AxialSearch.rectangle hg 0 2 j l]
  have sq := pow_lt_pow_left₀ left (by positivity : 0 ≤ B*(g 2 2)^2) (by decide : 2 ≠ 0)
  calc
    _ = A^3*(B*(g 2 2)^2)^2 := by ring
    _ < A^3*((g 2 l)^3)^2 := mul_lt_mul_of_pos_left sq (by positivity)
    _ = (A*(g 2 l)^2)^3 := by ring
    _ < _ := (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)) right

/-- Every global root-difference divisor works, including primes congruent to
one modulo three and the full ramified part. -/
theorem quartic_height {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    {T H : ℤ} (ht : 0 < T) (row : RowSteps g T) (col : ColSteps g T)
    (axis : WholeSquarePrimitiveFiniteness.Axial g H) {K : ℤ} (cap : H ≤ K*T^4) :
    4^7*g 2 2 < K^6 := by
  have lower : T^5*(g 2 2)^4 < H^3 := by
    obtain ⟨j,l,jl,rfl|rfl⟩ := axis
    · simpa only [← pow_add] using horizontal_height hg ht ht row col j l jl
    · simpa only [← pow_add] using horizontal_height (AxialSearch.transpose_grid hg)
        ht ht col row j l jl
  have s := (span hg prim row col).trans_le (min_le_left _ _)
  have small : 4*T^2 < g 2 2 := by
    linarith only [s, hg.2.1 0 0,hg.2.2.2.1 2 (show (0:Fin 3)<2 by decide)]
  have ub := (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).monotone cap
  have cmp : (g 2 2)^4 < K^3*T^7 := by
    apply (mul_lt_mul_iff_right₀ (pow_pos ht 5)).mp
    calc
      T^5*(g 2 2)^4 < H^3 := lower
      _ ≤ (K*T^4)^3 := ub
      _ = T^5*(K^3*T^7) := by ring
  have sq := pow_lt_pow_left₀ cmp (by positivity : 0 ≤ (g 2 2)^4) (by decide : 2 ≠ 0)
  have sev := pow_le_pow_left₀ (by positivity : 0≤4*T^2) small.le 7
  apply lt_of_mul_lt_mul_right _ (pow_nonneg (hg.2.1 2 2).le 7)
  calc
    (4^7*g 2 2)*(g 2 2)^7 = 4^7*((g 2 2)^4)^2 := by ring
    _ < 4^7*(K^3*T^7)^2 := mul_lt_mul_of_pos_left sq (by decide)
    _ = K^6*(4*T^2)^7 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left sev (by positivity)

/-- The gaps may be chosen independently, one on each axis. A bound on their
product suffices even when the two root-step divisors differ. -/
theorem two_axis_height {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    {A B C : ℤ} (ha : 0 < A) (hb : 0 < B) (row : RowSteps g A) (col : ColSteps g B)
    {j l i k : Fin 3} (jl : j < l) (ik : i < k)
    (cap : (g 0 l^3-g 0 j^3)*(g k 0^3-g i 0^3) ≤ C*(A*B)^4) :
    4^7*g 2 2 < C^3 := by
  let Z := g 2 2
  let P := A*B
  let H := g 0 l^3-g 0 j^3
  let V := g k 0^3-g i 0^3
  have zp : 0 < Z := hg.2.1 2 2
  have pp : 0 < P := mul_pos ha hb
  have h : A^3*B^2*Z^4 < H^3 := horizontal_height hg ha hb row col j l jl
  have v : B^3*A^2*Z^4 < V^3 := horizontal_height (AxialSearch.transpose_grid hg)
    hb ha col row i k ik
  have hpos : 0 < H^3 := (by positivity : 0 < A^3*B^2*Z^4).trans h
  have mult := (mul_lt_mul_of_pos_left v (by positivity : 0 < A^3*B^2*Z^4)).trans
    (mul_lt_mul_of_pos_right h ((by positivity : 0 < B^3*A^2*Z^4).trans v))
  have upper := (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).monotone cap
  change (H*V)^3 ≤ (C*P^4)^3 at upper
  have cmp : Z^8 < C^3*P^7 := by
    apply (mul_lt_mul_iff_right₀ (pow_pos pp 5)).mp
    calc
      P^5*Z^8 = (A^3*B^2*Z^4)*(B^3*A^2*Z^4) := by dsimp [P]; ring
      _ < H^3*V^3 := mult
      _ = (H*V)^3 := (mul_pow _ _ _).symm
      _ ≤ _ := upper
      _ = P^5*(C^3*P^7) := by ring
  have s := (span hg prim row col).trans_le (min_le_left _ _)
  have small : 4*P < Z := by
    dsimp [P,Z]; linarith only [s, hg.2.1 0 0,hg.2.2.2.1 2 (show (0:Fin 3)<2 by decide)]
  have cp : 0 < C^3 := pos_of_mul_pos_left ((pow_pos zp 8).trans cmp) (pow_pos pp 7).le
  have sev := pow_le_pow_left₀ (by positivity : 0 ≤ 4*P) small.le 7
  apply lt_of_mul_lt_mul_right _ (pow_nonneg zp.le 7)
  change (4^7*Z)*Z^7 < C^3*Z^7
  calc
    _ = 4^7*Z^8 := by ring
    _ < 4^7*(C^3*P^7) := mul_lt_mul_of_pos_left cmp (by decide)
    _ = C^3*(4*P)^7 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left sev cp.le

#print axioms rectangle_product
#print axioms grid_product
#print axioms span
#print axioms horizontal_height
#print axioms quartic_height
#print axioms two_axis_height

end OMA.SemiMagicCubes.WholeSquareRootStepProduct
