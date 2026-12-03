import ThreeGapDeterminant
import SixGapSharpness
import RootDeterminantPositive

/-! A sharp 3-adic determinant bound for nine unit cube roots. -/

namespace OMA.SemiMagicCubes.ThreeUnitDeterminant

noncomputable section

open Matrix Polynomial RootDeterminant ResearchClaims ThreeGapDeterminant

abbrev Mat (R : Type*) := Matrix (Fin 3) (Fin 3) R
variable {R : Type*} [CommRing R]

def vand (a : Fin 3 → R) : R := (a 1-a 0)*(a 2-a 0)*(a 2-a 1)
private def coeff (a : Fin 3 → R) : Fin 3 → R :=
  ![a 0*a 1*a 2, -(a 0*a 1+a 0*a 2+a 1*a 2), a 0+a 1+a 2]

private def lin (v : Fin 3 → R) (x : R) := v 0 + v 1*x + v 2*x^2

private theorem cubic (a : Fin 3 → R) (i : Fin 3) : (a i)^3 = lin (coeff a) (a i) := by
  obtain rfl | rfl | rfl : i=0 ∨ i=1 ∨ i=2 := by omega
  all_goals simp [lin,coeff]; ring

private theorem reduce_pow (a : Fin 3 → R) (n : ℕ) :
    ∃ v : Fin 3 → R, ∀ i, (a i)^n = lin v (a i) := by
  induction n with
  | zero => exact ⟨![1,0,0],by simp [lin]⟩
  | succ n ih =>
    obtain ⟨v,h⟩ := ih
    let b := coeff a
    refine ⟨![v 2*b 0,v 0+v 2*b 1,v 1+v 2*b 2],fun i => ?_⟩
    rw [pow_succ,h]
    have e := cubic a i
    simp only [lin] at e
    simp [lin,b]
    linear_combination v 2 * e

private def V (a : Fin 3 → R) : Mat R := of fun i => ![1,a i,(a i)^2]

private theorem det_V (a : Fin 3 → R) : (V a).det = vand a := by
  simp [V,vand,det_fin_three]; ring

private theorem reduce_poly (w s : Fin 3 → R) (P : Polynomial R) :
    ∃ K : Mat R, (of fun i j => P.eval (w i*s j)) = V w * K * (V s)ᵀ := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    obtain ⟨K,hK⟩ := hP
    obtain ⟨L,hL⟩ := hQ
    refine ⟨K+L, ?_⟩
    rw [Matrix.mul_add,Matrix.add_mul,←hK,←hL]
    ext; simp
  | monomial n c =>
    obtain ⟨a,ha⟩ := reduce_pow w n
    obtain ⟨b,hb⟩ := reduce_pow s n
    refine ⟨of fun k l => c*a k*b l, ?_⟩
    ext i j
    simp [eval_monomial,mul_pow,ha,hb,V,lin,Matrix.mul_apply,Fin.sum_univ_three]
    ring

private theorem formula (w s : Fin 3 → R) (K : Mat R) :
    ∃ N : Mat R,
      (of fun i j => 1 + 3*(w i*s j) - 9*(w i*s j)^2 - 9*(w i*s j)^3 +
        27*(V w*K*(V s)ᵀ) i j) = V w * diagonal ![1,3,9] * N * (V s)ᵀ ∧
      (3 : R) ∣ N.det - (-1-(coeff w 2)*(coeff s 2)) := by
  let a := coeff w
  let b := coeff s
  let N : Mat R := of fun i j => (![![1,0,0],![0,1,0],![0,0,-1]] : Mat R) i j +
    (![(-9 : R),-3,-1] : Fin 3 → R) i*a i*b j +
    (![(27 : R),9,3] : Fin 3 → R) i*K i j
  refine ⟨N, ?_, ?_⟩
  · ext i j
    have hw : w i^3 = lin a (w i) := cubic w i
    have hs : s j^3 = lin b (s j) := cubic s j
    simp [N,V,Matrix.mul_apply,Fin.sum_univ_three,mul_pow,hw,hs,lin]
    ring
  · let f := Ideal.Quotient.mk (Ideal.span {(3 : R)})
    have z : f 3 = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    apply Ideal.mem_span_singleton.mp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change f (N.det - (-1-a 2*b 2)) = 0
    have n9 : f 9 = 0 := by calc f 9 = f (3*3) := by norm_num
                                  _ = 0 := by rw [map_mul,z,zero_mul]
    have n27 : f 27 = 0 := by calc f 27 = f (3*9) := by norm_num
                                    _ = 0 := by rw [map_mul,z,zero_mul]
    simp only [det_fin_three,N,of_apply,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail,map_add,map_neg,map_mul,map_sub,map_one,map_zero,n27,n9,z]
    simp [Function.comp_apply,z]

/-- Normalized determinant of the polynomial obtained after two lifting steps.
The formula retains the residue of the quotient after division by both Vandermondes. -/
theorem polynomial_residue (w s : Fin 3 → R) (P : Polynomial R) :
    ∃ d : R, (of fun i j => 1+3*(w i*s j)-9*(w i*s j)^2-9*(w i*s j)^3 +
      27*P.eval (w i*s j)).det =
      27*vand w*vand s*(-1-(w 0+w 1+w 2)*(s 0+s 1+s 2)+3*d) := by
  obtain ⟨K,hK⟩ := reduce_poly w s P
  obtain ⟨N,hN,d,hd⟩ := formula w s K
  have E (i j) := congrFun (congrFun hK i) j
  simp only [of_apply] at E
  simp only [E,hN,Matrix.det_mul,det_diagonal,Fin.prod_univ_three,det_transpose,det_V]
  refine ⟨d,?_⟩
  have eq : N.det = -1-(w 0+w 1+w 2)*(s 0+s 1+s 2)+3*d := by
    simpa [coeff] using (sub_eq_iff_eq_add.mp hd).trans (add_comm ..)
  rw [eq]
  simp
  ring

private def approx (R : Type*) [CommRing R] : ℕ → Polynomial R
  | 0 => X
  | n+1 => X - 3*(approx R n)^2 - 3*(approx R n)^3

private theorem approximation {z y : R} (h : z+3*z^2+3*z^3=y) (n : ℕ) :
    (3 : R)^n ∣ z-(approx R n).eval y := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨t,ht⟩ := ih
    let a := (approx R n).eval y
    refine ⟨-t*(z+a+z^2+z*a+a^2), ?_⟩
    simp only [approx,eval_sub,eval_mul,eval_X,eval_ofNat,eval_pow,pow_succ (3 : R) n]
    change z-(y-3*a^2-3*a^3)=_
    change z-a=3^n*t at ht
    linear_combination h - 3*(z+a+z^2+z*a+a^2)*ht

private theorem det_dvd_sub {d : R} {A B : Mat R} (h : ∀ i j, d ∣ A i j-B i j) : d ∣ A.det-B.det := by
  let I : Ideal R := Ideal.span {d}
  let f := Ideal.Quotient.mk I
  have e : f.mapMatrix A = f.mapMatrix B := by
    ext i j
    exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr (Ideal.mem_span_singleton.mpr (h i j))
  exact Ideal.mem_span_singleton.mp ((Ideal.Quotient.mk_eq_mk_iff_sub_mem (I := I) _ _).mp
    (by simpa only [RingHom.map_det] using congrArg Matrix.det e))

/-- The error in the normalized model to every finite 3-adic precision. -/
theorem model_residue (z : Mat R) (w s : Fin 3 → R)
    (h : ∀ i j, z i j+3*(z i j)^2+3*(z i j)^3=w i*s j) (n : ℕ) :
    ∃ d : R, (3 : R)^n ∣ (of fun i j => 1+3*z i j).det -
      27*vand w*vand s*(-1-(w 0+w 1+w 2)*(s 0+s 1+s 2)+3*d) := by
  let F := approx R n
  have form : ∃ T : Polynomial R, F=X+3*T := by
    cases n with
    | zero => exact ⟨0,by simp [F,approx]⟩
    | succ n => exact ⟨-(approx R n)^2-(approx R n)^3,by dsimp [F,approx]; ring⟩
  obtain ⟨T,hT⟩ := form
  let P : Polynomial R :=
    -(2*X*T+3*T^2) - (3*X^2*T+9*X*T^2+9*T^3)
  obtain ⟨d,hd⟩ := polynomial_residue w s P
  refine ⟨d, ?_⟩
  rw [←hd]
  apply det_dvd_sub
  intro i j
  let y := w i*s j
  have close := (pow_dvd_pow (3 : R) (Nat.le_succ n)).trans (approximation (h i j) (n+1))
  let a := F.eval y
  have e : a=y+3*T.eval y := by simp [a,hT]
  have value : 1+3*y-9*y^2-9*y^3+27*P.eval y=1+3*(approx R (n+1)).eval y := by
    simp only [approx,eval_sub,eval_mul,eval_X,eval_ofNat,eval_pow]
    change _ = 1+3*(y-3*a^2-3*a^3)
    rw [e]
    simp [P]; ring
  change _ ∣ (1+3*z i j)-(1+3*y-9*y^2-9*y^3+27*P.eval y)
  rw [value,show (1+3*z i j)-(1+3*(approx R (n+1)).eval y)=3*(z i j-(approx R (n+1)).eval y) by ring]
  exact dvd_mul_of_dvd_right close _

#print axioms polynomial_residue
#print axioms model_residue

/-- Product of the six cube differences in the two boundary lines. -/
def delta (G : Mat R) : R := vand (fun i => G i 0^3)*vand (fun j => G 0 j^3)

private theorem vdiff (t : Fin 3 → Rˣ) :
    (∏ j, (t j : R))^6 * vand (fun j => ((t j)⁻¹ : Rˣ).val^3) =
      -vand (fun j => (t j : R)^3) := by
  let u (j : Fin 3) := ((t j)⁻¹ : Rˣ).val^3
  have e (i j : Fin 3) : (t i : R)^3*(t j : R)^3*(u j-u i) = (t i : R)^3-(t j : R)^3 := by
    have cancel (q : Fin 3) : (t q : R)^3 * u q = 1 := by simp [u,←mul_pow]
    linear_combination (t i : R)^3 * cancel j - (t j : R)^3 * cancel i
  simp only [Fin.prod_univ_three,vand]
  change _ * ((u 1-u 0)*(u 2-u 0)*(u 2-u 1)) = _
  calc _ = ((t 0 : R)^3*(t 1 : R)^3*(u 1-u 0)) *
          ((t 0 : R)^3*(t 2 : R)^3*(u 2-u 0)) *
          ((t 1 : R)^3*(t 2 : R)^3*(u 2-u 1)) := by ring
       _ = _ := by rw [e,e,e]; ring

/-- The relative leading coefficient for a constant row residue, valid at
arbitrary precision. Both the horizontal and vertical gap sizes remain free. -/
theorem boundary_model [IsDomain R] [CharZero R] (G : Mat R) (t : Fin 3 → Rˣ)
    (ht : ∀ j, (t j : R) = G 0 j) (add : ∀ i j, G i j^3+G 0 0^3=G i 0^3+G 0 j^3)
    (rows : ∀ i j, (3 : R) ∣ G i j-G 0 j) :
    ∃ w : Fin 3 → R, (∀ i, G i 0^3=G 0 0^3+9*w i) ∧
    ∀ n : ℕ, ∃ d : R, (3 : R)^n ∣
      27*(∏ j, (t j : R))^5*G.det - delta G*(1+(w 0+w 1+w 2)*
      (((t 0)⁻¹ : Rˣ).val^3+((t 1)⁻¹ : Rˣ).val^3+((t 2)⁻¹ : Rˣ).val^3)+3*d) := by
  choose z' hz' using rows
  let z : Mat R := of fun i j => z' i j*((t j)⁻¹ : Rˣ).val
  let f (x : R) := x+3*x^2+3*x^3
  let w (i : Fin 3) := (t 0 : R)^3*f (z i 0)
  let s (j : Fin 3) := ((t j)⁻¹ : Rˣ).val^3
  let B := ∏ j, (t j : R)
  have eq (i j : Fin 3) : G i j=(1+3*z i j)*(t j : R) := by
    have h := hz' i j
    rw [←ht] at h
    rw [add_mul,one_mul,show 3*z i j*(t j : R)=3*z' i j by simp [z,mul_assoc]]
    linear_combination h
  have cube (i j : Fin 3) : G i j^3 = G 0 j^3+9*(t j : R)^3*f (z i j) := by
    rw [eq i j,←ht]
    unfold f; ring
  have a (i) : G i 0^3 = G 0 0^3+9*w i := by rw [cube i 0]; dsimp [w]; ring
  have model (i j) : f (z i j) = w i*s j := by
    have nine : (9 : R)*((t j : R)^3*f (z i j)) = 9*w i := by
      linear_combination (add i j) - cube i j + a i
    have e := mul_left_cancel₀ (show (9 : R) ≠ 0 by norm_num) nine
    have cancel : s j*(t j : R)^3=1 := by simp [s,←mul_pow]
    linear_combination s j*e - f (z i j)*cancel
  let Z : Mat R := of fun i j => 1+3*z i j
  have grid : G = Z*diagonal (fun j => (t j : R)) := by ext i j; simpa [Z] using eq i j
  have detG : G.det=Z.det*B := by rw [grid,Matrix.det_mul,det_diagonal]
  have dif (i j : Fin 3) : G i 0^3-G j 0^3=9*(w i-w j) := by linear_combination a i - a j
  have aV : vand (fun i => G i 0^3) = 729*vand w := by simp only [vand,dif]; ring
  have bV : B^6*vand s = -vand (fun j => G 0 j^3) := by simpa only [B,s,ht] using vdiff t
  refine ⟨w,a, fun n => ?_⟩
  obtain ⟨d,y,hy⟩ := model_residue z w s model n
  refine ⟨-d,27*B^6*y, ?_⟩
  rw [detG,delta,aV]
  change Z.det-27*vand w*vand s*(-1-(w 0+w 1+w 2)*(s 0+s 1+s 2)+3*d)=3^n*y at hy
  change 27*B^5*(Z.det*B)- _*(1+(w 0+w 1+w 2)*(s 0+s 1+s 2)+3*(-d))=_
  linear_combination 27*B^6*hy - 729*vand w*(1+(w 0+w 1+w 2)*(s 0+s 1+s 2)-3*d)*bV

#print axioms boundary_model

abbrev Local := ℤ_[3]
private abbrev red : Local →+* ZMod 3 := PadicInt.toZModPow 1

private theorem dvd_red {x y : Local} : (3 : Local) ∣ x-y ↔ red x=red y := by
  rw [←sub_eq_zero,←map_sub]
  change (3 : Local) ∣ x-y ↔ PadicInt.toZModPow 1 (x-y)=0
  rw [←RingHom.mem_ker,PadicInt.ker_toZModPow,Ideal.mem_span_singleton,pow_one]
  norm_num

private theorem unit_of_red {x : Local} (h : red x ≠ 0) : IsUnit x := by
  by_contra bad
  have d := (PadicInt.norm_lt_one_iff_dvd x).mp (PadicInt.not_isUnit_iff.mp bad)
  exact h (by simpa using (dvd_red (x := x) (y := 0)).mp (by simpa using d))

set_option maxHeartbeats 2500000 in
/-- The unit-root residue grid is constant on at least one axis. -/
private theorem axis_constant {G : Mat Local} (hu : ∀ i j, IsUnit (G i j))
    (h : ∀ i j, G i j^3+G 0 0^3=G i 0^3+G 0 j^3) :
    (∀ i j, red (G i j)=red (G 0 j)) ∨ (∀ i j, red (G i j)=red (G i 0)) := by
  have cub (t : ZMod 3) : t^3=t := by revert t; decide
  have rect (i j) : red (G i j)+red (G 0 0)=red (G i 0)+red (G 0 j) := by
    simpa only [map_add,map_pow,cub] using congrArg red (h i j)
  have test : ∀ a b c d : ZMod 9, (a.cast : ZMod 3)≠0 → (b.cast : ZMod 3)≠0 →
      (c.cast : ZMod 3)≠0 → (d.cast : ZMod 3)≠0 → d^3+a^3=b^3+c^3 →
      (a.cast : ZMod 3)=(b.cast : ZMod 3) ∨ (a.cast : ZMod 3)=(c.cast : ZMod 3) := by decide +kernel
  let f := PadicInt.toZModPow (p := 3) 2
  have cast (x : Local) : (f x).cast = red x := PadicInt.cast_toZModPow 1 2 (by decide) x
  have pair (i j) : red (G 0 0)=red (G i 0) ∨ red (G 0 0)=red (G 0 j) := by
    have nz (i j) : ((f (G i j)).cast : ZMod 3)≠0 := cast _ ▸ ((hu i j).map red).ne_zero
    simpa only [cast] using test _ _ _ _ (nz 0 0) (nz i 0) (nz 0 j) (nz i j)
      (by simpa only [map_add,map_pow] using congrArg f (h i j))
  by_cases rows : ∀ i, red (G 0 0)=red (G i 0)
  · left; intro i j; linear_combination rect i j - rows i
  · push Not at rows
    obtain ⟨i,hi⟩ := rows
    right; intro k j; linear_combination rect k j - ((pair i j).resolve_left hi)

private theorem trans_delta (G : Mat R) : delta Gᵀ = delta G := by
  simp only [delta,transpose_apply,mul_comm]

private theorem relative_rows {G : Mat Local} (hu : ∀ i j, IsUnit (G i j))
    (h : ∀ i j, G i j^3+G 0 0^3=G i 0^3+G 0 j^3) (rows : ∀ i j, red (G i j)=red (G 0 j))
    (n : ℕ) : ((3 : Local)^n ∣ delta G → (3 : Local)^n ∣ 27*G.det) ∧
    ((∀ j, red (G 0 j)=red (G 0 0)) → ((3 : Local)^n ∣ 27*G.det → (3 : Local)^n ∣ delta G)) := by
  let t (j : Fin 3) := (hu 0 j).unit
  obtain ⟨w,_,res⟩ := boundary_model G t (fun j => (hu 0 j).unit_spec) h (fun i j => dvd_red.mpr (rows i j))
  obtain ⟨d,hd⟩ := res n
  let b := ∏ j, (t j : Local)
  have bu : IsUnit (b^5) := by
    apply IsUnit.pow
    simp [b,Fin.prod_univ_three]
  let s (j : Fin 3) : Local := ((t j)⁻¹ : Localˣ).val^3
  let c := 1+(w 0+w 1+w 2)*(s 0+s 1+s 2)+3*d
  change (3 : Local)^n ∣ 27*b^5*G.det - delta G*c at hd
  rw [mul_right_comm 27] at hd
  constructor
  · intro div
    apply bu.dvd_mul_right.mp
    simpa only [sub_add_cancel] using dvd_add hd (dvd_mul_of_dvd_left div c)
  · intro all div
    have rs (j : Fin 3) : red (s j) = red (s 0) := by
      have et : Units.map (red : Local →* ZMod 3) (t j) = Units.map (red : Local →* ZMod 3) (t 0) :=
        Units.ext (by simpa [t] using all j)
      have e := congrArg (fun u : (ZMod 3)ˣ => (u⁻¹ : (ZMod 3)ˣ).val^3) et
      simpa [s,←map_inv] using e
    have sum : red (s 0+s 1+s 2)=0 := by
      rw [map_add,map_add,rs 1,rs 2]
      generalize red (s 0)=v
      revert v; decide
    have zr : red 3 = 0 := by rw [map_ofNat]; decide
    have cu : IsUnit c := unit_of_red (by simp [c,map_mul,sum,zr])
    apply cu.dvd_mul_right.mp
    convert dvd_sub (dvd_mul_of_dvd_left div (b^5)) hd using 1
    ring

/-- For every additive unit cube grid over the 3-adic integers, the 3-part
of the six-gap product divides 27 times the root determinant. -/
theorem local_gap_bound {G : Mat Local} (hu : ∀ i j, IsUnit (G i j))
    (h : ∀ i j, G i j^3+G 0 0^3=G i 0^3+G 0 j^3) (n : ℕ) :
    (3 : Local)^n ∣ delta G → (3 : Local)^n ∣ 27*G.det := by
  rcases axis_constant hu h with rows | cols
  · exact (relative_rows hu h rows n).1
  · have ht (i j : Fin 3) : Gᵀ i j^3+Gᵀ 0 0^3=Gᵀ i 0^3+Gᵀ 0 j^3 := (h j i).trans (add_comm ..)
    simpa only [det_transpose,trans_delta] using
      (relative_rows (G := Gᵀ) (fun i j => hu j i) ht (fun i j => cols j i) n).1

/-- For nine roots of the same nonzero residue, equality of the 3-parts
persists at arbitrary depth, captured without a nonzero determinant hypothesis. -/
theorem local_single_residue {G : Mat Local} (hu : ∀ i j, IsUnit (G i j))
    (h : ∀ i j, G i j^3+G 0 0^3=G i 0^3+G 0 j^3)
    (same : ∀ i j, PadicInt.toZModPow 1 (G i j)=PadicInt.toZModPow 1 (G 0 0)) (n : ℕ) :
    (3 : Local)^n ∣ 27*G.det ↔ (3 : Local)^n ∣ delta G :=
  let rel := relative_rows hu h (fun i j => (same i j).trans (same 0 j).symm) n
  ⟨rel.2 (same 0),rel.1⟩

#print axioms local_gap_bound
#print axioms local_single_residue

/-- The first digit after the six-gap valuation is determined by boundary cube
values alone. Orient the grid so that each column has a fixed root residue. -/
theorem local_next_power {G : Mat Local} (hu : ∀ i j, IsUnit (G i j))
    (h : ∀ i j, G i j^3+G 0 0^3=G i 0^3+G 0 j^3)
    (rows : ∀ i j, (3 : Local) ∣ G i j-G 0 j) :
    ∃ w : Fin 3 → Local, (∀ i, G i 0^3=G 0 0^3+9*w i) ∧
    ∀ n : ℕ, (3 : Local)^n ∣ delta G → ¬ (3 : Local)^(n+1) ∣ delta G →
      ((3 : Local)^(n+1) ∣ 27*G.det ↔
        (3 : Local) ∣ 1+(w 0+w 1+w 2)*(G 0 0^3+G 0 1^3+G 0 2^3)) := by
  let t (j : Fin 3) := (hu 0 j).unit
  obtain ⟨w,hw,res⟩ := boundary_model G t (fun j => (hu 0 j).unit_spec) h rows
  refine ⟨w,hw,?_⟩
  intro n div exactn
  obtain ⟨q,hq⟩ := div
  let B := ∏ j, (t j : Local)
  let s (j : Fin 3) := ((t j)⁻¹ : Localˣ).val^3
  let C := 1+(w 0+w 1+w 2)*(s 0+s 1+s 2)
  have bu : IsUnit (B^5) := by apply IsUnit.pow; simp [B,Fin.prod_univ_three]
  obtain ⟨d,hd⟩ := res (n+1)
  change (3 : Local)^(n+1) ∣ 27*B^5*G.det-delta G*(C+3*d) at hd
  rw [mul_right_comm 27,hq, mul_assoc ((3 : Local)^n)] at hd
  have nz : (3 : Local)^n ≠ 0 := pow_ne_zero _ (by norm_num)
  have nq : ¬ (3 : Local) ∣ q := by
    simpa only [hq,pow_succ,mul_dvd_mul_iff_left nz] using exactn
  have prime : Prime (3 : Local) := PadicInt.prime_p (p := 3)
  have coeff : (3 : Local) ∣ C+3*d ↔ (3 : Local) ∣ C :=
    dvd_iff_dvd_of_dvd_sub (by simp)
  have units (j : Fin 3) : red (s j) = red (G 0 j^3) := by
    have eq : ∀ u : (ZMod 3)ˣ, (u⁻¹ : (ZMod 3)ˣ).val^3=u.val^3 := by decide
    have e := eq (Units.map (red : Local →* ZMod 3) (t j))
    simpa [s,t,←map_inv] using e
  have replace : (3 : Local) ∣ C ↔ (3 : Local) ∣ 1+(w 0+w 1+w 2)*(G 0 0^3+G 0 1^3+G 0 2^3) := by
    apply dvd_iff_dvd_of_dvd_sub
    apply dvd_red.mpr
    simp only [C,map_add,map_mul,map_one,units]
  calc
    _ ↔ (3 : Local)^(n+1) ∣ (27*G.det)*B^5 := bu.dvd_mul_right.symm
    _ ↔ (3 : Local)^(n+1) ∣ (3 : Local)^n*(q*(C+3*d)) := dvd_iff_dvd_of_dvd_sub hd
    _ ↔ (3 : Local) ∣ q*(C+3*d) := by rw [pow_succ,mul_dvd_mul_iff_left nz]
    _ ↔ (3 : Local) ∣ C+3*d := by rw [prime.dvd_mul]; simp [nq]
    _ ↔ _ := coeff.trans replace

#print axioms local_next_power

private theorem nine_gap {x y : Local} (eq : red x=red y) : (9 : Local) ∣ x^3-y^3 := by
  obtain ⟨d,hd⟩ := dvd_red.mpr eq
  have e : x=y+3*d := by linear_combination hd
  exact ⟨y^2*d+3*y*d^2+3*d^3,by rw [e]; ring⟩

private theorem mul_27_level (m : ℕ) (x : Local) :
    (3 : Local)^(m+3) ∣ 27*x ↔ (3 : Local)^m ∣ x := by
  rw [pow_add,mul_comm ((3 : Local)^m),show (3 : Local)^3=27 by norm_num,
    mul_dvd_mul_iff_left (by norm_num : (27 : Local) ≠ 0)]

/-- A common nonzero residue forces all six cube differences to be multiples of nine. -/
theorem local_single_residue_bound {G : Mat Local} (hu : ∀ i j, IsUnit (G i j))
    (h : ∀ i j, G i j^3+G 0 0^3=G i 0^3+G 0 j^3)
    (same : ∀ i j, PadicInt.toZModPow 1 (G i j)=PadicInt.toZModPow 1 (G 0 0)) :
    (3 : Local)^9 ∣ G.det := by
  have ax (a : Fin 3 → Local) (r : ∀ i, red (a i)=red (G 0 0)) : (9 : Local)^3 ∣ vand (fun i => a i^3) := by
    have q (i j : Fin 3) := nine_gap ((r i).trans (r j).symm)
    simpa only [vand,pow_succ,pow_zero,one_mul] using mul_dvd_mul (mul_dvd_mul (q 1 0) (q 2 0)) (q 2 1)
  apply (mul_27_level _ _).mp
  apply (local_single_residue hu h same _).mpr
  convert mul_dvd_mul (ax (fun i => G i 0) (fun i => same i 0)) (ax (fun j => G 0 j) (same 0)) using 1 <;> norm_num [delta]

#print axioms local_single_residue_bound

private theorem delta_lower_rows {G : Mat Local} (hu : ∀ i j, IsUnit (G i j))
    (rows : ∀ i j, red (G i j)=red (G 0 j)) : (3 : Local)^8 ∣ delta G := by
  have dv (i j) : (9 : Local) ∣ G i 0^3-G j 0^3 := nine_gap ((rows i 0).trans (rows j 0).symm)
  have va := mul_dvd_mul (mul_dvd_mul (dv 1 0) (dv 2 0)) (dv 2 1)
  have pigeon : ∀ a b c : ZMod 3, a≠0 → b≠0 → c≠0 → b=a ∨ c=a ∨ c=b := by decide
  have nz (j) := ((hu 0 j).map red).ne_zero
  have vb : (9 : Local) ∣ vand (fun j => G 0 j^3) := by
    unfold vand
    rcases pigeon _ _ _ (nz 0) (nz 1) (nz 2) with eq|eq|eq
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (nine_gap eq) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (nine_gap eq) _) _
    · exact dvd_mul_of_dvd_right (nine_gap eq) _
  convert mul_dvd_mul va vb using 1 <;> norm_num [delta,vand]

/-- The universal 3-adic bound, also valid for repeated roots. -/
theorem local_243 {G : Mat Local} (hu : ∀ i j, IsUnit (G i j))
    (h : ∀ i j, G i j^3+G 0 0^3=G i 0^3+G 0 j^3) : (3 : Local)^5 ∣ G.det := by
  have div : (3 : Local)^8 ∣ delta G := by
    rcases axis_constant hu h with rows | cols
    · exact delta_lower_rows hu rows
    · rw [←trans_delta]
      exact delta_lower_rows (G := Gᵀ) (fun i j => hu j i) (fun i j => cols j i)
  obtain ⟨d,hd⟩ := local_gap_bound hu h 8 div
  refine ⟨d,?_⟩
  apply mul_left_cancel₀ (show (27 : Local) ≠ 0 by norm_num)
  linear_combination hd

private theorem cast_delta (G : Mat ℤ) :
    delta ((Int.castRingHom Local).mapMatrix G) = ((delta G : ℤ) : Local) := by
  simp [delta,vand]

private theorem cast_units (G : Mat ℤ) (hu : ∀ i j, ¬3 ∣ G i j) (i j : Fin 3) :
    IsUnit (((Int.castRingHom Local).mapMatrix G) i j) := by
  rw [PadicInt.isUnit_iff]
  exact SixGapSharpness.norm_int_eq_one (p := 3) (hu i j)

private theorem cast_add (G : Mat ℤ) (h : AdditiveCubes G) (i j : Fin 3) :
    let Y := (Int.castRingHom Local).mapMatrix G
    Y i j^3+Y 0 0^3=Y i 0^3+Y 0 j^3 := by
  change (G i j : Local)^3+(G 0 0 : Local)^3=(G i 0 : Local)^3+(G 0 j : Local)^3
  exact_mod_cast h i j

private theorem delta_sorted (g : Grid ℤ) : delta (of g) = SixGaps.gapProduct g := by
  simp [delta,vand,SixGaps.gapProduct,SixGaps.gap,SixGaps.transpose,indexPair,Fin.prod_univ_three]

/-- Depth-sensitive integer bound using the existing six-gap product, with no
restriction on which nonzero residue occurs on which axis. -/
theorem sorted_bound {g : Grid ℤ} (hg : SortedRootGrid g) (hu : ∀ i j, ¬3 ∣ g i j) (n : ℕ) :
    (3 : ℤ)^n ∣ SixGaps.gapProduct g → (3 : ℤ)^n ∣ 27*(of g).det := by
  intro div
  have h := additiveCubes_of_sortedRootGrid hg
  have z := local_gap_bound (cast_units (of g) hu) (cast_add _ h) n
  rw [cast_delta,delta_sorted] at z
  have d := z (by simpa only [Nat.cast_ofNat] using (PadicInt.pow_p_dvd_int_iff n _).mpr div)
  apply (PadicInt.pow_p_dvd_int_iff n _).mp
  simpa only [←RingHom.map_det,Int.coe_castRingHom,Int.cast_mul,Int.cast_ofNat,Nat.cast_ofNat] using d

theorem sorted_243 {g : Grid ℤ} (hg : SortedRootGrid g) (hu : ∀ i j, ¬3 ∣ g i j) :
    (243 : ℤ) ∣ (of g).det := by
  have d := local_243 (cast_units (of g) hu) (cast_add _ (additiveCubes_of_sortedRootGrid hg))
  have eq := PadicInt.pow_p_dvd_int_iff (p := 3) 5 (of g).det
  rw [←RingHom.map_det] at d
  norm_num at eq d ⊢
  exact eq.mp d

#print axioms local_243
#print axioms sorted_bound
#print axioms sorted_243

private def count (a : Fin 3 → ℤ) : ℕ :=
  (if 3 ∣ a 1-a 0 then 1 else 0)+(if 3 ∣ a 2-a 0 then 1 else 0)+(if 3 ∣ a 2-a 1 then 1 else 0)

private theorem account (a : Fin 3 → ℤ) (mono : StrictMono a) :
    vand (fun i => a i^3) ≠ 0 ∧
    padicValInt 3 (vand (fun i => a i^3)) = axisExponent a + count a := by
  have nz {i j : Fin 3} (h : j < i) : a i^3-a j^3 ≠ 0 :=
    sub_ne_zero.mpr ((Odd.pow_lt_pow (by decide : Odd 3)).mpr (mono h)).ne'
  have edge {i j : Fin 3} (h : j < i) :
      padicValInt 3 (a i^3-a j^3) =
      (padicValInt 3 (a i^3-a j^3)-1)+(if 3 ∣ a i-a j then 1 else 0) := by
    have ai := three_dvd_cube_sub (a i)
    have aj := three_dvd_cube_sub (a j)
    split_ifs with yes
    · have dvd : (3 : ℤ)^1 ∣ a i^3-a j^3 := by rw [pow_one]; omega
      have := le_val_of_dvd (nz h) dvd
      omega
    · have dv : ¬(3 : ℤ) ∣ a i^3-a j^3 := by omega
      simp [padicValInt.eq_zero_of_not_dvd dv]
  have e1 := nz (by decide : (0 : Fin 3)<1)
  have e2 := nz (by decide : (0 : Fin 3)<2)
  have e3 := nz (by decide : (1 : Fin 3)<2)
  exact ⟨mul_ne_zero (mul_ne_zero e1 e2) e3, by
    simp only [vand,axisExponent,count,padicValInt.mul (mul_ne_zero e1 e2) e3,padicValInt.mul e1 e2]
    have h1 := edge (by decide : (0 : Fin 3)<1)
    have h2 := edge (by decide : (0 : Fin 3)<2)
    have h3 := edge (by decide : (1 : Fin 3)<2)
    omega⟩

private theorem count_pos (a : Fin 3 → ℤ) (hu : ∀ i, ¬3 ∣ a i) : 0<count a := by
  have h0 := hu 0
  have h1 := hu 1
  have h2 := hu 2
  unfold count
  split_ifs <;> omega

private theorem count_same (a : Fin 3 → ℤ) (h : ∀ i, 3 ∣ a i-a 0) : count a=3 := by
  have d1 := h 1
  have d2 := h 2
  have d3 : 3 ∣ a 2-a 1 := by omega
  simp [count,d1,d2,d3]

private theorem int_cast_dvd (n : ℕ) (z : ℤ) :
    (3 : Local)^n ∣ (z : Local) ↔ (3 : ℤ)^n ∣ z := by
  simpa only [Nat.cast_ofNat] using PadicInt.pow_p_dvd_int_iff (p := 3) n z

private theorem sorted_reverse {g : Grid ℤ} (hg : SortedRootGrid g) (hu : ∀ i j, ¬3 ∣ g i j)
    (same : ∀ i j, 3 ∣ g i j-g 0 0) (n : ℕ) :
    (3 : ℤ)^n ∣ 27*(of g).det → (3 : ℤ)^n ∣ SixGaps.gapProduct g := by
  let G := (Int.castRingHom Local).mapMatrix (of g)
  have s (i j : Fin 3) : red (G i j)=red (G 0 0) := by
    apply dvd_red.mp
    obtain ⟨k,hk⟩ := same i j
    refine ⟨(k : Local),?_⟩
    change (g i j : Local)-(g 0 0 : Local)=3*k
    exact_mod_cast hk
  intro div
  have E := local_single_residue (cast_units (of g) hu) (cast_add _ (additiveCubes_of_sortedRootGrid hg)) s n
  have d := (int_cast_dvd n _).mpr div
  rw [Int.cast_mul,Int.cast_ofNat] at d
  rw [←RingHom.map_det,cast_delta,delta_sorted] at E
  exact (int_cast_dvd _ _).mp (E.mp d)

/-- Relative to the six previously credited exponents the excess is always
at least one, and is exactly three if all nine roots have a common residue. -/
theorem sorted_discrepancy {g : Grid ℤ} (hg : SortedRootGrid g) (hu : ∀ i j, ¬3 ∣ g i j) :
    let e := axisExponent (fun i => g i 0)+axisExponent (fun j => g 0 j)
    e+1 ≤ padicValInt 3 (of g).det ∧
    ((∀ i j, 3 ∣ g i j-g 0 0) → padicValInt 3 (of g).det=e+3) := by
  let a (i : Fin 3) := g i 0
  let b (j : Fin 3) := g 0 j
  obtain ⟨na,va⟩ := account a (hg.2.2.2.1 0)
  obtain ⟨nb,vb⟩ := account b (hg.2.2.1 0)
  have gap : SixGaps.gapProduct g=vand (fun i => a i^3)*vand (fun j => b j^3) := (delta_sorted g).symm
  have vd := padicValInt.mul (p := 3) na nb
  rw [←gap,va,vb] at vd
  have detnz := (det_pos_int hg).ne'
  have scale : padicValInt 3 (27*(of g).det)=3+padicValInt 3 (of g).det := by
    rw [padicValInt.mul (by decide : (27:ℤ)≠0) detnz,show padicValInt 3 27=3 by decide +kernel]
  have bound := le_val_of_dvd (mul_ne_zero (by decide : (27 : ℤ)≠0) detnz)
    (sorted_bound hg hu _ (pow_val_dvd _))
  change axisExponent a+axisExponent b+1 ≤ _ ∧ _
  have col := count_pos a (fun i => hu i 0)
  have row := count_pos b (fun j => hu 0 j)
  have orient : (∀ i, 3 ∣ a i-a 0) ∨ (∀ j, 3 ∣ b j-b 0) := by
    by_cases ha : ∀ i, 3 ∣ a i-a 0
    · exact Or.inl ha
    push Not at ha
    obtain ⟨i,hi⟩ := ha
    right
    intro j
    by_contra hj
    exact unit_square (hg.2.2.2.2 i j) (hu 0 0) (hu i 0) (hu 0 j) (hu i j) hi hj
  constructor
  · rcases orient with c|c
    · have := count_same a c; omega
    · have := count_same b c; omega
  · intro same
    have r := count_same a (fun i => same i 0)
    have c := count_same b (same 0)
    have nΔ : SixGaps.gapProduct g ≠ 0 := gap ▸ mul_ne_zero na nb
    have rev := le_val_of_dvd nΔ (sorted_reverse hg hu same _ (pow_val_dvd _))
    change padicValInt 3 (of g).det=axisExponent a+axisExponent b+3
    omega

#print axioms sorted_discrepancy

/-- A positive additive grid of nine distinct local cube values. -/
def control : Grid ℤ := !![1,17,53; 10,26,62; 19,35,71]

theorem control_grid : SixGapSharpness.IsAdditive control ∧ (∀ i j, 0<control i j) ∧
    control.Injective2 ∧ (∀ i, StrictMono (control i)) ∧ (∀ j, StrictMono (fun i => control i j)) := by
  unfold SixGapSharpness.IsAdditive Function.Injective2 StrictMono
  decide +kernel

private def residues : Mat (ZMod 729) := !![1,590,584;13,575,695;466,146,95]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem control_table : ∀ (i j : Fin 3) (u : ZMod 2187), u^3=(control i j : ZMod 2187) →
    (u.cast : ZMod 729)=residues i j := by decide +kernel

theorem sharp_local : ∃ G : Mat Local, (∀ i j, G i j^3=(control i j : Local)) ∧
    (∀ i j, IsUnit (G i j)) ∧ PadicInt.toZModPow 6 G.det = 486 ∧
    (3 : Local)^5 ∣ G.det ∧ ¬ (3 : Local)^6 ∣ G.det := by
  let a : Mat ℤ := !![1,5,8;4,8,2;7,2,5]
  have cubes (i j : Fin 3) : ∃ x : Local, x^3=(control i j : Local) := by
    apply SixGapSharpness.cube_of_mod_27 (a := a i j)
    · fin_cases i <;> fin_cases j <;> norm_num [a]
    · fin_cases i <;> fin_cases j <;> norm_num [a,control]
  choose root cube using cubes
  let G : Mat Local := of root
  have un (i j : Fin 3) : IsUnit (G i j) := by
    apply unit_of_red
    intro zero
    have v := congrArg red (cube i j)
    change red (G i j^3)=_ at v
    rw [map_pow,zero] at v
    have c : red (control i j : Local) = (control i j : ZMod 3) := map_intCast ..
    rw [c] at v
    have check : ∀ i j : Fin 3, (control i j : ZMod 3)≠0 := by decide +kernel
    exact check i j (by simpa using v.symm)
  let f : Local →+* ZMod 729 := PadicInt.toZModPow 6
  have grid : f.mapMatrix G=residues := by
    ext i j
    have eq := control_table i j (PadicInt.toZModPow 7 (root i j)) (by
      simpa using congrArg (PadicInt.toZModPow 7) (cube i j))
    change PadicInt.toZModPow 6 (root i j) = residues i j
    simpa only [PadicInt.cast_toZModPow 6 7 (by decide)] using eq
  have det : f G.det=486 := by rw [f.map_det,grid,Matrix.det_fin_three]; decide +kernel
  refine ⟨G,cube,un,det,?_,?_⟩
  · exact local_243 un (fun i j => by
      change root i j^3 + root 0 0^3 = root i 0^3 + root 0 j^3
      simp only [cube]; exact_mod_cast (control_grid.1 i j))
  · rintro ⟨k,hk⟩
    have e := congrArg f hk
    rw [det,map_mul,map_pow,map_ofNat] at e
    have z : (3 : ZMod 729)^6=0 := by decide
    rw [z,zero_mul] at e
    exact (by decide : (486 : ZMod 729) ≠ 0) e

#print axioms control_grid
#print axioms sharp_local

/-- A positive injective additive family of unit cube values, with arbitrarily deep gaps. -/
def uniformValues (k : ℕ) : Grid ℤ := fun i j => 1+9*3^k*((i : ℤ)+4*(j : ℤ))

theorem uniform_grid (k : ℕ) : SixGapSharpness.IsAdditive (uniformValues k) ∧
    (∀ i j, 0 < uniformValues k i j) ∧ (uniformValues k).Injective2 ∧
    (∀ i, StrictMono (uniformValues k i)) ∧
    (∀ j, StrictMono (fun i => uniformValues k i j)) := by
  have step : 0 < (9 : ℤ)*3^k := by positivity
  refine ⟨fun i j => ?_,fun i j => ?_,?_,?_,?_⟩
  · dsimp [uniformValues]; ring
  · dsimp [uniformValues]; positivity
  · intro i u j v eq
    have e := mul_left_cancel₀ step.ne' (add_left_cancel eq)
    change (i : ℤ)+4*(j : ℤ)=(u : ℤ)+4*(v : ℤ) at e
    constructor <;> apply Fin.ext <;> omega
  · intro i j l hjl
    dsimp [uniformValues]
    gcongr
    exact_mod_cast hjl
  · intro j i l hil
    dsimp [uniformValues]
    gcongr
    exact_mod_cast hil

/-- With common residue the minimum exponent is nine, and the determinants
of this family have exact exponents 6k+9. -/
theorem uniform_sharp (k : ℕ) : ∃ G : Mat Local,
    (∀ i j, G i j^3=(uniformValues k i j : Local)) ∧
    (∀ i j, PadicInt.toZModPow 1 (G i j)=1) ∧
    delta G=3^(6*k+12)*256 ∧
    (3 : Local)^(6*k+9) ∣ G.det ∧ ¬ (3 : Local)^(6*k+10) ∣ G.det := by
  have roots (i j : Fin 3) : ∃ x : Local, x^3=(uniformValues k i j : Local) := by
    let u : ℤ := 3^k*((i : ℤ)+4*(j : ℤ))
    have e : uniformValues k i j=1+9*u := by dsimp [uniformValues,u]; ring
    apply SixGapSharpness.cube_of_mod_27 (a := 1+3*u)
    · omega
    · exact ⟨u^2+u^3, by rw [e]; ring⟩
  choose f hf using roots
  let G : Mat Local := of f
  have cube (i j : Fin 3) : G i j^3=(uniformValues k i j : Local) := hf i j
  have one (i j : Fin 3) : red (G i j)=1 := by
    have e := congrArg red (cube i j)
    have mod3 (x : ZMod 3) : x^3=x := by revert x; decide
    have z : red 9 = 0 := by rw [map_ofNat]; decide
    simpa [uniformValues,map_pow,mod3,z] using e
  have add (i j : Fin 3) : G i j^3+G 0 0^3=G i 0^3+G 0 j^3 := by
    simp only [cube]
    exact_mod_cast (uniform_grid k).1 i j
  have U (i j : Fin 3) : IsUnit (G i j) := unit_of_red (by rw [one]; decide)
  have sharp := local_single_residue U add (fun i j => (one i j).trans (one 0 0).symm)
  have Δ : delta G=(3 : Local)^(6*k+12)*256 := by
    simp only [delta,vand,cube,uniformValues]
    push_cast
    norm_num [show 6*k=k*6 by omega,pow_add,pow_mul]
    ring
  refine ⟨G,cube,one,Δ,?_,?_⟩
  · apply (mul_27_level _ _).mp
    apply (sharp _).mpr
    rw [Δ]
    exact dvd_mul_right _ _
  · intro bad
    have d := (sharp _).mp ((mul_27_level _ _).mpr bad)
    rw [Δ,show 6*k+10+3=6*k+12+1 by omega,pow_succ,
      mul_dvd_mul_iff_left (pow_ne_zero _ (by norm_num : (3 : Local) ≠ 0))] at d
    have no : ¬(3 : Local)^1 ∣ (256 : ℤ) := by
      rw [int_cast_dvd]
      norm_num
    exact no (by simpa using d)

#print axioms uniform_grid
#print axioms uniform_sharp

end
end OMA.SemiMagicCubes.ThreeUnitDeterminant
