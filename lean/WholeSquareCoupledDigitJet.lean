import WholeSquareMixedVandermonde
import WholeSquareInertDetExact

/-! Newton coefficients for the alternating minor of a power grid. -/
namespace OMA.SemiMagicCubes.WholeSquareCoupledDigit

open Matrix CompatibleGap ResearchClaims WholeSquareMixedMinor WholeSquareInertDetExact
open scoped Matrix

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

private lemma jet_succ (a b : Fin 3 → R) (e : ℕ) :
    jet a b (e+1) = advance a b (jet a b e) := rfl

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
    simp only [jet_succ,advance,map_add,map_mul,ih,shiftmap]
    rw [show f.mapMatrix (shift b)ᵀ = (f.mapMatrix (shift b))ᵀ from rfl,shiftmap]

end Newton

/-- Lower-right cofactor after Newton interpolation in both axes. -/
def cofactor {R : Type} [CommRing R] (C : Mat R) : R :=
  C 1 1 * C 2 2 - C 1 2 * C 2 1

private def corner {R : Type} [CommRing R] (C : Mat R) (i j : Fin 3) : R :=
  C i j - C i 0 - C 0 j + C 0 0

/-- The normalized mixed minor is exactly the lower-right cofactor. -/
theorem power_minor (a b : Fin 3 → ℤ) (e : ℕ) :
    minor (fun i j => (1+a i+b j)^e) = (vdm a * vdm b) * cofactor (jet a b e) := by
  let C := jet a b e
  have fac (U : Mat ℤ) :
      minor (fun i j => (basis a * U * (basis b)ᵀ) i j) = vdm a * vdm b * cofactor U := by
    rw [WholeSquareMixedVandermonde.corner_minor]
    let M := basis a * U * (basis b)ᵀ
    change corner M 1 1 * corner M 2 2 - corner M 1 2 * corner M 2 1 = _
    have c (i j : Fin 3) :
        corner M i j =
          (basis a i 1 * U 1 1 + basis a i 2 * U 2 1) * basis b j 1 +
          (basis a i 1 * U 1 2 + basis a i 2 * U 2 2) * basis b j 2 := by
      simp only [corner,M,Matrix.mul_apply,Fin.sum_univ_three,Matrix.transpose_apply]
      fin_cases i <;> fin_cases j <;> simp [basis] <;> ring
    simp only [c]
    simp [basis,cofactor,vdm]
    ring
  simpa only [C,jet_eval,Matrix.of_apply] using fac C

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
    rw [jet_succ,advance,smul_add,smul_add,← Matrix.mul_smul,← Matrix.smul_mul,ih,Nat.cast_succ]
    exact step

/-- Integral computation before reduction, including in residue characteristic two. -/
theorem confluent_minor (e : ℕ) :
    4*cofactor (jet (0 : Fin 3 → ℤ) 0 e) = -(e:ℤ)^2*((e:ℤ)-1)^2*((e:ℤ)-2) := by
  have h := congrArg cofactor (four_jet e)
  have lhs (C : Mat ℤ) : cofactor ((4:ℤ) • C) = 16 * cofactor C := by
    simp [cofactor,Matrix.smul_apply]; ring
  rw [lhs] at h
  have rhs : cofactor (closed (e:ℤ)) = -4*(e:ℤ)^2*((e:ℤ)-1)^2*((e:ℤ)-2) := by
    simp [cofactor,closed]; ring
  rw [rhs] at h
  linarith only [h]

private lemma map_cofactor {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (C : Mat R) :
    cofactor (f.mapMatrix C) = f (cofactor C) := by simp [cofactor]

/-- Joint congruences for the two Newton quotients at nodes vanishing modulo M. -/
theorem jet_residues (M : ℕ) (a b : Fin 3 → ℤ) (e : ℕ) {L : ℤ}
    (hE : 3*(e:ℤ) = 1+2*L) (hL : (M:ℤ) ∣ L)
    (ha : ∀ i, (M:ℤ) ∣ a i) (hb : ∀ j, (M:ℤ) ∣ b j) :
    (M:ℤ) ∣ 27*(jet a b e).det - 1 ∧ (M:ℤ) ∣ 243*cofactor (jet a b e) - 5 := by
  let f := Int.castRingHom (ZMod M)
  have zero (u : Fin 3 → ℤ) (hu : ∀ i, (M:ℤ) ∣ u i) : (fun i => f (u i)) = 0 :=
    funext fun i => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hu i)
  have hmap : f.mapMatrix (jet a b e) = f.mapMatrix (jet 0 0 e) := by
    rw [map_jet,map_jet,zero a ha,zero b hb]
    simp; rfl
  let J := jet (0 : Fin 3 → ℤ) 0 e
  have lift {x y c d : ℤ} (h : f x = f y) (hy : (M:ℤ) ∣ c*y-d) : (M:ℤ) ∣ c*x-d := by
    have s : (M:ℤ) ∣ x-y := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      rw [Int.cast_sub]; exact sub_eq_zero.mpr h
    rw [show c*x-d = c*(x-y)+(c*y-d) by ring]
    exact dvd_add (dvd_mul_of_dvd_right s _) hy
  constructor
  · have eq := congrArg Matrix.det hmap
    rw [← RingHom.map_det,← RingHom.map_det] at eq
    apply lift eq
    have twice : 2*(27*J.det-1) = 2*(L*(3-4*L^2)) := calc
      _ = -(3*(e:ℤ))^2*(3*(e:ℤ)-3)-2 := by dsimp [J]; linear_combination 27*confluent e
      _ = _ := by rw [hE]; ring
    have id := mul_left_cancel₀ (by norm_num : (2:ℤ) ≠ 0) twice
    exact id ▸ dvd_mul_of_dvd_left hL _
  · have eq := congrArg cofactor hmap
    rw [map_cofactor,map_cofactor] at eq
    apply lift eq
    have four : 4*(243*cofactor J-5) = 4*(L*(8-19*L-14*L^2+28*L^3-8*L^4)) := calc
      _ = -(3*(e:ℤ))^2*(3*(e:ℤ)-3)^2*(3*(e:ℤ)-6)-20 := by
        dsimp [J]; linear_combination 243*confluent_minor e
      _ = _ := by rw [hE]; ring
    have id := mul_left_cancel₀ (by norm_num : (4:ℤ) ≠ 0) four
    exact id ▸ dvd_mul_of_dvd_left hL _

section Five

/-- The binomial coefficients of degrees zero through four as polynomials modulo 25.
The inverses of 2!, 3!, 4! are 13, 21, 24 respectively. -/
private def coeff (x : ZMod 25) : Fin 5 → ZMod 25 :=
  ![1, x, 13*x*(x-1), 21*x*(x-1)*(x-2), 24*x*(x-1)*(x-2)*(x-3)]

private def pascal (c : Fin 5 → ZMod 25) : Fin 5 → ZMod 25 :=
  ![c 0, c 0+c 1, c 1+c 2, c 2+c 3, c 3+c 4]

private lemma coeff_succ (x : ZMod 25) : coeff (x+1) = pascal (coeff x) := by
  ext i
  fin_cases i <;> simp [coeff,pascal] <;> apply sub_eq_zero.mp <;> ring_nf <;> reduce_mod_char

/-- The table of Newton coefficients at nodes 5a, 5b. Every product of
two node offsets vanishes mod 25. In the (2,2) entry the linear term also
vanishes, since its coefficient is 5 times binom(5,2). -/
private def table (a b : Fin 3 → ZMod 25) (c : Fin 5 → ZMod 25) : Mat (ZMod 25) :=
  !![c 0 + 5*(a 0+b 0)*c 1,
     c 1 + 5*(2*a 0+b 0+b 1)*c 2,
     c 2 + 5*(3*a 0+b 0+b 1+b 2)*c 3;
     c 1 + 5*(a 0+a 1+2*b 0)*c 2,
     2*c 2 + 15*(a 0+a 1+b 0+b 1)*c 3,
     3*c 3 + 5*(6*(a 0+a 1)+4*(b 0+b 1+b 2))*c 4;
     c 2 + 5*(a 0+a 1+a 2+3*b 0)*c 3,
     3*c 3 + 5*(4*(a 0+a 1+a 2)+6*(b 0+b 1))*c 4,
     6*c 4]

private lemma table_succ (a b : Fin 3 → ZMod 25) (c : Fin 5 → ZMod 25) :
    advance (fun i => 5*a i) (fun j => 5*b j) (table a b c) = table a b (pascal c) := by
  ext i j
  simp only [advance,Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_three,Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;> simp [shift,table,pascal] <;>
    apply sub_eq_zero.mp <;> ring_nf <;> reduce_mod_char

private lemma jet_five (a b : Fin 3 → ZMod 25) (e : ℕ) :
    jet (fun i => 5*a i) (fun j => 5*b j) e = table a b (coeff e) := by
  induction e with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [jet,table,coeff,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,
        Matrix.head_cons,Matrix.tail_cons]
  | succ e ih => rw [jet_succ,ih,Nat.cast_succ,coeff_succ,table_succ]

/-- At five, congruence of the nodes modulo 5 already fixes the scaled
cofactor modulo 25. This gives an exact first nonzero five-adic digit. -/
theorem five_jet_residue (a b : Fin 3 → ℤ) (e : ℕ) {L : ℤ}
    (hE : 3*(e:ℤ) = 1+2*L) (hL : (25:ℤ) ∣ L)
    (ha : ∀ i, (5:ℤ) ∣ a i) (hb : ∀ j, (5:ℤ) ∣ b j) :
    (25:ℤ) ∣ 243*cofactor (jet a b e)-5 := by
  let f := Int.castRingHom (ZMod 25)
  obtain ⟨l,hl⟩ := hL
  have he : (e : ZMod 25) = 17 := by
    have d : (25:ℤ) ∣ (e:ℤ)-17 := ⟨34*l-2*e, by rw [hl] at hE; linarith⟩
    exact ((ZMod.intCast_eq_intCast_iff_dvd_sub 17 (e:ℤ) 25).mpr d).symm
  choose aa haa using ha
  choose bb hbb using hb
  have am : (fun i => f (a i)) = fun i => 5*f (aa i) := by
    funext i; rw [haa i,map_mul]; rfl
  have bm : (fun j => f (b j)) = fun j => 5*f (bb j) := by
    funext j; rw [hbb j,map_mul]; rfl
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 25).mp
  change f (243*cofactor (jet a b e)-5) = 0
  rw [map_sub,map_mul,←map_cofactor,map_jet,am,bm,jet_five,he]
  change 243 * cofactor (table (fun i => f (aa i)) (fun j => f (bb j)) (coeff 17))-5 = 0
  simp [cofactor,table,coeff]
  ring_nf
  reduce_mod_char

end Five

#print axioms five_jet_residue
#print axioms power_minor
#print axioms confluent_minor
#print axioms jet_residues

end OMA.SemiMagicCubes.WholeSquareCoupledDigit
