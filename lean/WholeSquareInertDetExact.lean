import CompatibleGapDeterminant
import PrimitiveGapContent
import ResidualGapProduct

/-! Exact determinant valuation at a complete unramified unit collision. -/
namespace OMA.SemiMagicCubes.WholeSquareInertDetExact

open Matrix CompatibleGap ResearchClaims
open scoped Matrix

abbrev Mat (R : Type) := Matrix (Fin 3) (Fin 3) R

section Newton

variable {R : Type} [CommRing R]

/-- Evaluation in the basis 1, (x-a₀), (x-a₀)(x-a₁). -/
private def basis (a : Fin 3 → R) : Mat R :=
  !![1, 0, 0; 1, a 1-a 0, 0; 1, a 2-a 0, (a 2-a 0)*(a 2-a 1)]

/-- Multiplication by the coordinate at these three nodes. -/
private def shift (a : Fin 3 → R) : Mat R :=
  !![a 0, 0, 0; 1, a 1, 0; 0, 1, a 2]

private lemma shift_eval (a : Fin 3 → R) : basis a * shift a = diagonal a * basis a := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [basis,shift,Matrix.mul_apply,Fin.sum_univ_three,
    Matrix.diagonal] <;> ring

private def advance (a b : Fin 3 → R) (c : Mat R) := c + shift a * c + c * (shift b)ᵀ

/-- Bivariate Newton coefficients of the powers of 1+x+y on the selected nodes. -/
def jet (a b : Fin 3 → R) : ℕ → Mat R
  | 0 => !![1,0,0; 0,0,0; 0,0,0]
  | e+1 => advance a b (jet a b e)

private lemma jet_eval (a b : Fin 3 → R) (e : ℕ) :
    basis a * jet a b e * (basis b)ᵀ = Matrix.of (fun i j => (1+a i+b j)^e) := by
  induction e with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [jet,basis,Matrix.mul_apply,Fin.sum_univ_three]
  | succ e ih =>
    let C := jet a b e
    have lhs : basis a * (shift a * C) * (basis b)ᵀ = diagonal a * (basis a * C * (basis b)ᵀ) := by
      rw [← Matrix.mul_assoc (basis a),shift_eval]
      simp only [Matrix.mul_assoc]
    have tr := congrArg Matrix.transpose (shift_eval b)
    simp only [Matrix.transpose_mul,Matrix.diagonal_transpose] at tr
    have rhs : basis a * (C * (shift b)ᵀ) * (basis b)ᵀ = (basis a * C * (basis b)ᵀ) * diagonal b := by
      simp only [Matrix.mul_assoc,tr]
    change basis a * advance a b C * (basis b)ᵀ = _
    rw [advance, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,lhs,rhs]
    change basis a * C * (basis b)ᵀ = _ at ih
    rw [ih]
    ext i j
    simp only [Matrix.add_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.of_apply,pow_succ]
    ring

private lemma map_jet {S : Type} [CommRing S] (f : R →+* S) (a b : Fin 3 → R) (e : ℕ) :
    f.mapMatrix (jet a b e) = jet (fun i => f (a i)) (fun j => f (b j)) e := by
  have shiftmap (u : Fin 3 → R) : f.mapMatrix (shift u) = shift (fun i => f (u i)) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [shift]
  induction e with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [jet]
  | succ e ih =>
    simp only [jet,advance,map_add,map_mul,ih,shiftmap]
    rw [show f.mapMatrix (shift b)ᵀ = (f.mapMatrix (shift b))ᵀ from rfl,shiftmap]

end Newton

/-- Exact Vandermonde quotient with no division, including at repeated nodes. -/
theorem power_factor (a b : Fin 3 → ℤ) (e : ℕ) :
    (Matrix.of fun i j => (1+a i+b j)^e).det = (vdm a*vdm b)*(jet a b e).det := by
  have hd (u : Fin 3 → ℤ) : (basis u).det = vdm u := by
    simp [basis,Matrix.det_fin_three,vdm]; ring
  rw [← jet_eval,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,hd,hd]
  ring

/-- Four times the coefficient matrix at coinciding zero offsets. -/
private def closed (z : ℤ) : Mat ℤ :=
  !![4, 4*z, 2*z*(z-1);
     4*z, 4*z*(z-1), 2*z*(z-1)*(z-2);
     2*z*(z-1), 2*z*(z-1)*(z-2), z*(z-1)*(z-2)*(z-3)]

private lemma four_jet (e : ℕ) : (4 : ℤ) • jet 0 0 e = closed e := by
  induction e with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [jet,closed]
  | succ e ih =>
    have step : advance 0 0 (closed e) = closed (e+1) := by
      ext i j
      simp only [advance, Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_three,Matrix.transpose_apply]
      fin_cases i <;> fin_cases j <;> simp [closed,shift] <;> ring
    rw [jet,advance,smul_add,smul_add,← Matrix.mul_smul,← Matrix.smul_mul,ih,Nat.cast_succ]
    exact step

/-- Twice the constant term of the Vandermonde quotient, computed over ℤ
before reduction. This avoids dividing by 2 in characteristic two. -/
theorem confluent (e : ℕ) :
    2*(jet (0 : Fin 3 → ℤ) 0 e).det = -(e:ℤ)^2*((e:ℤ)-1) := by
  have h := congrArg Matrix.det (four_jet e)
  rw [Matrix.det_smul, Fintype.card_fin] at h
  have rhs : (closed (e:ℤ)).det = -32*(e:ℤ)^2*((e:ℤ)-1) := by
    simp [Matrix.det_fin_three,closed]; ring
  rw [rhs] at h
  linarith only [h]

private lemma weighted (T : ℤ) (e : ℕ) (i j : Fin 3) :
    T^(i.val+j.val)*(jet (fun _ => T-1) 0 e i j) =
    T^e*(jet (0 : Fin 3 → ℤ) 0 e i j) := by
  induction e generalizing i j with
  | zero =>
    fin_cases i <;> fin_cases j <;> norm_num [jet]
  | succ e ih =>
    have h00 := ih 0 0
    have h01 := ih 0 1
    have h02 := ih 0 2
    have h10 := ih 1 0
    have h11 := ih 1 1
    have h12 := ih 1 2
    have h20 := ih 2 0
    have h21 := ih 2 1
    have h22 := ih 2 2
    norm_num at h00 h01 h02 h10 h11 h12 h20 h21 h22
    rw [jet,jet,pow_succ T e]
    simp only [advance,Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_three,Matrix.transpose_apply]
    have choices (s : Fin 3) : s = 0 ∨ s = 1 ∨ s = 2 := by fin_cases s <;> decide
    rcases choices i with rfl | rfl | rfl <;> rcases choices j with rfl | rfl | rfl <;>
      norm_num [shift,Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons]
    · linear_combination T * h00
    · linear_combination T * h01 + T * h00
    · linear_combination T * h02 + T * h01
    · linear_combination T * h10 + T * h00
    · linear_combination T * h11 + T * h01 + T * h10
    · linear_combination T * h12 + T * h02 + T * h11
    · linear_combination T * h20 + T * h10
    · linear_combination T * h21 + T * h11 + T * h20
    · linear_combination T * h22 + T * h12 + T * h21

/-- The claimed confluent coefficient at an arbitrary nonzero integer base.
The row nodes T-1 absorb the shift by 1 in the definition of the power grid. -/
theorem confluent_at (T : ℤ) (hT : T ≠ 0) (e : ℕ) (he : 2 ≤ e) :
    2*(jet (fun _ => T-1) 0 e).det = -(e:ℤ)^2*((e:ℤ)-1)*T^(3*e-6) := by
  let d : Fin 3 → ℤ := fun i => T^i.val
  have mat : diagonal d * jet (fun _ => T-1) 0 e * diagonal d =
      T^e • jet (0 : Fin 3 → ℤ) 0 e := by
    ext i j
    simp only [Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.smul_apply,smul_eq_mul,d]
    have w := weighted T e i j
    rw [pow_add] at w
    linear_combination w
  have fact := congrArg Matrix.det mat
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,Matrix.det_smul,Fintype.card_fin] at fact
  simp [d,Fin.prod_univ_three] at fact
  have exp : (T^e)^3 = T^6 * T^(3*e-6) := by
    rw [←pow_mul,←pow_add]; congr 1; omega
  rw [exp] at fact
  apply mul_left_cancel₀ (pow_ne_zero 6 hT)
  linear_combination 2*fact + (T^6*T^(3*e-6))*(confluent e)

#print axioms confluent_at

private theorem prime_jet {p : ℕ} (a b : Fin 3 → ℤ) (e : ℕ) {L : ℤ}
    (hE : 3*(e:ℤ) = 1+2*L) (hL : (p:ℤ) ∣ L)
    (ha : ∀ i, (p:ℤ) ∣ a i) (hb : ∀ j, (p:ℤ) ∣ b j) :
    (p:ℤ) ∣ 27*(jet a b e).det - 1 := by
  let f := Int.castRingHom (ZMod p)
  have zero (u : Fin 3 → ℤ) (hu : ∀ i, (p:ℤ) ∣ u i) : (fun i => f (u i)) = 0 :=
    funext fun i => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hu i)
  have hmap : f.mapMatrix (jet a b e) = f.mapMatrix (jet 0 0 e) := by
    rw [map_jet,map_jet,zero a ha,zero b hb]
    simp; rfl
  have eq := congrArg Matrix.det hmap
  rw [← RingHom.map_det,← RingHom.map_det] at eq
  have same : (p:ℤ) ∣ (jet a b e).det - (jet (0 : Fin 3 → ℤ) 0 e).det := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [Int.cast_sub]; exact sub_eq_zero.mpr eq
  let q := (jet (0 : Fin 3 → ℤ) 0 e).det
  have twice : 2*(27*q-1) = 2*(L*(3-4*L^2)) := calc
    _ = -(3*(e:ℤ))^2*(3*(e:ℤ)-3)-2 := by dsimp [q]; linear_combination 27*confluent e
    _ = _ := by rw [hE]; ring
  have id := mul_left_cancel₀ (by norm_num : (2:ℤ) ≠ 0) twice
  have base : (p:ℤ) ∣ 27*q-1 := id ▸ dvd_mul_of_dvd_left hL _
  rw [show 27*(jet a b e).det-1 = 27*((jet a b e).det-q)+(27*q-1) by ring]
  exact dvd_add (dvd_mul_of_dvd_right same _) base

private theorem unit_pow_sub {p x : ℤ} (h : p ∣ x-1) (k : ℕ) : p ∣ x^k-1 := by
  have e := pow_sub_pow_dd₁ k 1 x
  rw [one_pow] at e
  rw [e]; exact dvd_mul_of_dvd_left h _

/-- At every unramified prime, when the nine roots have the same unit residue r,
the leading unit satisfies 27 r^15 D ≡ Δ modulo one more power than any p^n ∣ Δ. -/
theorem common_residue_congruence {g : Grid ℤ} (hg : SortedRootGrid g)
    {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) {r : ℤ} (hr : ¬ (p:ℤ) ∣ r)
    (same : ∀ i j, (p:ℤ) ∣ g i j-r) (n : ℕ) (hn : (p:ℤ)^n ∣ SixGaps.gapProduct g) :
    (p:ℤ)^(n+1) ∣ 27*r^15*(Matrix.of g).det - SixGaps.gapProduct g := by
  let Δ := SixGaps.gapProduct g
  let D := (Matrix.of g).det
  obtain ⟨t,ht,htu⟩ := inv_mod_p hp hr
  have un (i j : Fin 3) : (p:ℤ) ∣ t*g i j-1 := by
    rw [show t*g i j-1 = t*(g i j-r)+(t*r-1) by ring]
    exact dvd_add (dvd_mul_of_dvd_right (same i j) _) ht
  let A (i : Fin 3) := t^3 * g i 0^3 - 1
  let B (j : Fin 3) := t^3 * (g 0 j^3-g 0 0^3)
  have zeroA (i : Fin 3) : (p:ℤ) ∣ A i := by simpa [A,mul_pow] using unit_pow_sub (un i 0) 3
  have zeroB (j : Fin 3) : (p:ℤ) ∣ B j := by
    have d := dvd_sub (unit_pow_sub (un 0 j) 3) (unit_pow_sub (un 0 0) 3)
    rw [show B j = ((t*g 0 j)^3-1)-((t*g 0 0)^3-1) by dsimp [B]; ring]
    exact d
  have coord (i j : Fin 3) : (t*g i j)^3 = 1+A i+B j := by
    dsimp [A,B]; linear_combination t^3*hg.2.2.2.2 i j
  have hmod : (2*p^(n+1))%3 ≠ 0 := by
    have r0 := pow_mod_three hp hp3 (n+1)
    rcases (by omega : p^(n+1)%3=1 ∨ p^(n+1)%3=2) with h | h <;> rw [Nat.mul_mod,h] <;> decide
  obtain ⟨e,k,he⟩ := exists_inv_three hmod
  have inv : 3*e = 1+p^(n+2-1)*(2*k) := by rw [he]; simp only [show n+2-1=n+1 by omega]; ring
  let L : ℤ := (p:ℤ)^(n+1)*k
  have he' : 3*(e:ℤ) = 1+2*L := by
    dsimp [L]; exact_mod_cast (show 3*e=1+2*(p^(n+1)*k) by rw [he]; ring)
  let q := (jet A B e).det
  have hq : (p:ℤ) ∣ 27*q-1 := prime_jet A B e he'
    (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega : n+1 ≠ 0)) _) zeroA zeroB
  have cells (i j : Fin 3) : (p:ℤ)^(n+2) ∣ t*g i j-(1+A i+B j)^e := by
    have d := one_add_cube_root (p:=p) (N:=n+2) (t:=1) (x:=t*g i j)
      (c:=1+A i+B j) (by omega) inv (by simpa using un i j)
      (by rw [coord,sub_self]; exact dvd_zero _)
    simpa using d
  have hdet := det_congr (n:=p^(n+2)) (X:=Matrix.of g)
    (Y:=Matrix.of fun i j => (1+A i+B j)^e) (c:=t) (d:=1)
    (fun i j => by simpa using cells i j)
  have scale : vdm A*vdm B = t^18*Δ := by
    simp only [A,B,vdm,Δ,SixGaps.gapProduct,SixGaps.gap,SixGaps.transpose,Fin.prod_univ_three,
      indexPair,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,
      Matrix.tail_cons]
    ring
  simp only [Nat.cast_pow,one_pow,one_mul,power_factor,scale] at hdet
  have approx : (p:ℤ)^(n+1) ∣ t^3*D-t^18*Δ*q :=
    (pow_dvd_pow _ (by omega : n+1 ≤ n+2)).trans hdet
  have next {z : ℤ} (hz : (p:ℤ) ∣ z) : (p:ℤ)^(n+1) ∣ Δ*z := by
    rw [pow_succ]; exact mul_dvd_mul hn hz
  have weighted : (p:ℤ)^(n+1) ∣ t^3*(27*D-t^15*Δ) := by
    rw [show t^3*(27*D-t^15*Δ) = 27*(t^3*D-t^18*Δ*q)+t^18*(Δ*(27*q-1)) by ring]
    exact dvd_add (dvd_mul_of_dvd_right approx _) (dvd_mul_of_dvd_right (next hq) _)
  have cop := ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr htu).pow_left (m:=n+1)
  have plain := (cop.pow_right (n:=3)).dvd_of_dvd_mul_left weighted
  change _ ∣ 27*r^15*D-Δ
  rw [show 27*r^15*D-Δ = r^15*(27*D-t^15*Δ) + Δ*((t*r)^15-1) by ring]
  exact dvd_add (dvd_mul_of_dvd_right plain _) (next (unit_pow_sub ht 15))

/-- Exact valuation at a common unit residue, including compatible split primes. -/
theorem common_residue_exact {g : Grid ℤ} (hg : SortedRootGrid g)
    {p : ℕ} [hp : Fact p.Prime] (hp3 : p ≠ 3) {r : ℤ} (hr : ¬ (p:ℤ) ∣ r)
    (same : ∀ i j, (p:ℤ) ∣ g i j-r) :
    padicValInt p (Matrix.of g).det = padicValInt p (SixGaps.gapProduct g) := by
  let Δ := SixGaps.gapProduct g
  let D := (Matrix.of g).det
  let n := padicValInt p Δ
  have hd : (p:ℤ)^n ∣ Δ := padicValInt_dvd _
  have top : ¬ (p:ℤ)^(n+1) ∣ Δ := by
    intro h
    have := ((padicValInt_dvd_iff (p:=p) _ _).mp h).resolve_left
      (ResidualGapProduct.gapProduct_pos hg).ne'
    omega
  have pc := Nat.prime_iff_prime_int.mp hp.out
  have nt : ¬ (p:ℤ) ∣ 3 := by
    intro h
    have d : p ∣ 3 := by exact_mod_cast h
    exact hp3 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three).mp d)
  have cp : IsCoprime ((p:ℤ)^n) (27*r^15) := by
    rw [show (27:ℤ) = 3^3 by decide]
    exact ((pc.coprime_iff_not_dvd.mpr nt).pow_right.mul_right
      (pc.coprime_iff_not_dvd.mpr hr).pow_right).pow_left
  have con : (p:ℤ)^(n+1) ∣ 27*r^15*D-Δ := common_residue_congruence hg hp.out hp3 hr same n hd
  have low : (p:ℤ)^n ∣ D := cp.dvd_of_dvd_mul_left (by
    simpa using dvd_add ((pow_dvd_pow _ (by omega : n ≤ n+1)).trans con) hd)
  have high : ¬ (p:ℤ)^(n+1) ∣ D := by
    intro h
    apply top
    rw [show Δ = 27*r^15*D - (27*r^15*D-Δ) by ring]
    exact dvd_sub (dvd_mul_of_dvd_right h (27*r^15)) con
  have nz : D ≠ 0 := by intro e; exact high (e ▸ dvd_zero _)
  have lo := ((padicValInt_dvd_iff (p:=p) n D).mp low).resolve_left nz
  have up : ¬ n+1 ≤ padicValInt p D := fun h =>
    high ((padicValInt_dvd_iff (p:=p) _ _).mpr (Or.inr h))
  change padicValInt p D = n
  omega

/-- All six axial cube gaps vanish at an inert prime. Primitivity forces all
nine roots to be units, and cubing is injective on their residues. -/
theorem inert_complete {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    {p : ℕ} [hp : Fact p.Prime] (inert : p%3=2)
    (gaps : ∀ s, (p:ℤ) ∣ SixGaps.gap g s ∧ (p:ℤ) ∣ SixGaps.gap (SixGaps.transpose g) s) :
    padicValInt p (Matrix.of g).det = padicValInt p (SixGaps.gapProduct g) := by
  have ar (i : Fin 3) : (p:ℤ) ∣ g i 0^3 - g 0 0^3 := by
    fin_cases i
    · simp
    · exact (gaps 0).1
    · exact (gaps 1).1
  have ac (j : Fin 3) : (p:ℤ) ∣ g 0 j^3 - g 0 0^3 := by
    fin_cases j
    · simp
    · exact (gaps 0).2
    · exact (gaps 1).2
  have u := PrimitiveRoots.primitive_units_of_gap_content hg prim hp.out ar ac 0 0
  apply common_residue_exact hg (by omega) u
  intro i j
  apply RationalGapDenominator.root_congr hp.out inert u
  rw [show g i j^3-g 0 0^3 = (g i 0^3-g 0 0^3)+(g 0 j^3-g 0 0^3) by
    linarith only [hg.2.2.2.2 i j]]
  exact dvd_add (ar i) (ac j)

/-- In the entire inert unit region the established lower bound already removes
this prime from the exact residual Δ / gcd(D, Δ), including partial collisions. -/
theorem inert_not_dvd_residual {g : Grid ℤ} (hg : SortedRootGrid g) {p : ℕ} [hp : Fact p.Prime]
    (inert : p%3=2) (unit : ∀ i j, ¬ (p:ℤ) ∣ g i j) :
    ¬ (p:ℤ) ∣ SixGaps.gapProduct g /
      (Int.gcd (Matrix.of g).det (SixGaps.gapProduct g) : ℤ) := by
  let Δ := SixGaps.gapProduct g
  let D := (Matrix.of g).det
  let m : ℤ := Int.gcd D Δ
  let n := padicValInt p Δ
  have det : (p:ℤ)^n ∣ D := by
    dsimp [n,Δ,D]
    rw [ResidualGapProduct.val_gapProduct hg,ResidualGapProduct.rows_sum,ResidualGapProduct.cols_sum]
    exact inert_credit inert (RootDeterminant.additiveCubes_of_sortedRootGrid hg) unit
  have dm : (p:ℤ)^n ∣ m := Int.dvd_coe_gcd det (padicValInt_dvd _)
  have divides : m ∣ Δ := Int.gcd_dvd_right _ _
  intro h
  have extra : (p:ℤ)^(n+1) ∣ Δ := by
    rw [pow_succ, mul_comm ((p:ℤ)^n) (p:ℤ), ← Int.ediv_mul_cancel divides]
    exact mul_dvd_mul h dm
  have := ((padicValInt_dvd_iff (p:=p) _ _).mp extra).resolve_left
    (ResidualGapProduct.gapProduct_pos hg).ne'
  omega

#print axioms common_residue_exact
#print axioms inert_complete
#print axioms inert_not_dvd_residual
#print axioms common_residue_congruence

#print axioms confluent
#print axioms power_factor

end OMA.SemiMagicCubes.WholeSquareInertDetExact
