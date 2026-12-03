import Mathlib

/-! Quadratic resultants at the nine intersections of two cubic
factorizations of a common root-support polynomial. -/
namespace OMA.SemiMagicCubes.WholeSquareSupportResultant

open scoped BigOperators

abbrev Grid (R : Type) := Fin 3 → Fin 3 → R

def pairResultant {R : Type} [Ring R] (a b c d : R) :=
  (a-c)*(a-d)*(b-c)*(b-d)

def normForm {R : Type} [Ring R] (x y : R) := x^2-x*y+y^2

def reducedDelta (u v : ℤ) := u/(Int.gcd u v : ℤ)-v/(Int.gcd u v : ℤ)

theorem resultant_formula {R : Type} [CommRing R] (a b c d : R) :
    pairResultant a b c d = (a*b-c*d)^2-(a+b)*(a+b-(c+d))*(a*b-c*d)
      + a*b*(a+b-(c+d))^2 := by
  unfold pairResultant
  ring

private theorem residue_three :
    ∀ u v g k : ZMod 3, (u ≠ 0 ∨ v ≠ 0) →
      v*k=g^2*u^2 → u*k=g^2*v^2 → g^2*u=k ∧ g^2*v=k := by
  decide +kernel

/-- At one intersection, the common sum of cubes removes the cross
term from the quadratic resultant after dividing the ordinary sums by
their common gcd. The norm coordinates are integral also at three. -/
theorem reduced_resultant {a b c d : ℤ} (ap : 0 < a+b) (bp : 0 < c+d)
    (cube : a^3+b^3=c^3+d^3) :
    let U := a+b
    let V := c+d
    let G : ℤ := Int.gcd U V
    let u := U/G
    let v := V/G
    ∃ k x y : ℤ, a^3+b^3=G*u*v*k ∧ 3*x=G*U-k ∧ 3*y=G*V-k ∧
      pairResultant a b c d=(reducedDelta U V)^2*normForm x y := by
  dsimp only
  let U := a+b
  let V := c+d
  let G : ℤ := Int.gcd U V
  let u := U/G
  let v := V/G
  let A := G*U
  let B := G*V
  let δ := u-v
  let W := a*b-c*d
  have gn := Int.gcd_pos_of_ne_zero_left V (show U≠0 from ap.ne')
  have gp : 0 < G := by dsimp [G]; exact_mod_cast gn
  have eu : G*u=U := Int.mul_ediv_cancel' (Int.gcd_dvd_left ..)
  have ev : G*v=V := Int.mul_ediv_cancel' (Int.gcd_dvd_right ..)
  have vp : 0 < v := pos_of_mul_pos_right (by rw [ev]; exact bp) gp.le
  have cop : IsCoprime u v := Int.isCoprime_iff_gcd_eq_one.mpr (Int.gcd_div_gcd_div_gcd gn)
  have eq : u*(U^2-3*a*b)=v*(V^2-3*c*d) := by
    apply mul_left_cancel₀ gp.ne'
    calc
      _ = a^3+b^3 := by rw [←mul_assoc,eu]; dsimp [U]; ring
      _ = c^3+d^3 := cube
      _ = _ := by rw [←mul_assoc,ev]; dsimp [V]; ring
  have dvd : v∣U^2-3*a*b := cop.symm.dvd_of_dvd_mul_left ⟨V^2-3*c*d,eq⟩
  obtain ⟨k,ek⟩ := dvd
  have lk : V^2-3*c*d=u*k := by
    apply mul_left_cancel₀ vp.ne'
    rw [ek] at eq
    linear_combination -eq
  have hD : a^3+b^3=G*u*v*k := calc
    _ = U*(U^2-3*a*b) := by dsimp [U]; ring
    _ = _ := by rw [ek,eu]; ring
  have rm : (u:ZMod 3)≠0 ∨ (v:ZMod 3)≠0 := by
    by_contra! h
    obtain ⟨r,s,e⟩ := cop
    have q := congrArg (Int.castRingHom (ZMod 3)) e
    simp [h.1,h.2] at q
  have z3 : (3:ZMod 3)=0 := by decide
  have e3 : (v:ZMod 3)*(k:ZMod 3)=(G:ZMod 3)^2*(u:ZMod 3)^2 := by
    have e : v*k=(G*u)^2-3*a*b := by rw [eu,ek]
    have q := congrArg (Int.castRingHom (ZMod 3)) e
    simpa [mul_pow,z3] using q
  have f3 : (u:ZMod 3)*(k:ZMod 3)=(G:ZMod 3)^2*(v:ZMod 3)^2 := by
    have e : u*k=(G*v)^2-3*c*d := by rw [ev,lk]
    have q := congrArg (Int.castRingHom (ZMod 3)) e
    simpa [mul_pow,z3] using q
  obtain ⟨x,hx⟩ : (3:ℤ) ∣ A-k := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
    unfold A
    rw [←eu]
    push_cast
    rw [←mul_assoc,←sq,(residue_three _ _ _ _ rm e3 f3).1,sub_self]
  obtain ⟨y,hy⟩ : (3:ℤ) ∣ B-k := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
    unfold B
    rw [←ev]
    push_cast
    rw [←mul_assoc,←sq,(residue_three _ _ _ _ rm e3 f3).2,sub_self]
  have step : U-V=G*δ := by dsimp [δ]; linear_combination -eu+ev
  have w : 3*W=δ*(A+B+k) := by
    have q : 3*W=(U-V)*(U+V)+(u-v)*k := by
      dsimp [W]
      linear_combination lk-ek
    rw [q,step]
    dsimp [A,B,δ]
    ring
  have aa : 3*G^2*(a*b)=A^2-B*k := by
    dsimp [A,B]
    rw [←ev]
    linear_combination -G^2*ek
  have result : 9*pairResultant a b c d=δ^2*9*normForm x y := calc
    _ = (3*W)^2-3*A*δ*(3*W)+(3*(3*G^2*(a*b)))*δ^2 := by
      rw [resultant_formula]
      change 9*(W^2-U*(U-V)*W+a*b*(U-V)^2)=_
      rw [step]
      dsimp [A]
      ring
    _ = δ^2*((A-k)^2-(A-k)*(B-k)+(B-k)^2) := by rw [w,aa]; ring
    _ = _ := by rw [hx,hy]; unfold normForm; ring
  refine ⟨k,x,y,hD,hx.symm,hy.symm,?_⟩
  apply mul_left_cancel₀ (by decide : (9:ℤ)≠0)
  change 9*pairResultant a b c d=9*(δ^2*normForm x y)
  linear_combination result

def crossResultant {R : Type} [Ring R] (g : Grid R) (i j : Fin 3) :=
  pairResultant (g i (j+1)) (g i (j+2)) (g (i+1) j) (g (i+2) j)

def diag {R : Type} [Ring R] (g : Grid R) (i j : Fin 3) := g i j-g (i+1) (j+1)
def anti {R : Type} [Ring R] (g : Grid R) (i j : Fin 3) := g i (j+1)-g (i+1) j

def crossProduct {R : Type} [CommRing R] (g : Grid R) : R :=
  (∏ i, ∏ j, diag g i j)*(∏ i, ∏ j, anti g i j)

private theorem local_cross {R : Type} [CommRing R] (g : Grid R) (i j : Fin 3) :
    crossResultant g i j = anti g i j*diag g (i+2) j*diag g i (j+2)*anti g (i+2) (j+2) := by
  have e (k : Fin 3) : k+2+1=k := by fin_cases k <;> decide
  simp only [crossResultant,pairResultant,diag,anti,e]
  ring

private theorem shift_two {M : Type} [CommMonoid M] (f : Fin 3 → M) :
    (∏ i, f (i+2))=∏ i, f i :=
  Equiv.prod_comp (Equiv.addRight (2:Fin 3)) f

theorem product_resultants {R : Type} [CommRing R] (g : Grid R) :
    (∏ i, ∏ j, crossResultant g i j)=(crossProduct g)^2 := by
  simp only [local_cross,Finset.prod_mul_distrib,shift_two,crossProduct]
  rw [shift_two (fun i => ∏ j, diag g i j),shift_two (fun i => ∏ j, anti g i j)]
  ring

def leftSum (g : Grid ℤ) (i j : Fin 3) := g i (j+1)+g i (j+2)
def rightSum (g : Grid ℤ) (i j : Fin 3) := g (i+1) j+g (i+2) j

def deltaProduct (g : Grid ℤ) :=
  ∏ i, ∏ j, reducedDelta (leftSum g i j) (rightSum g i j)

private theorem three_cycle_sum {R : Type} [AddCommMonoid R] (f : Fin 3 → R) (i : Fin 3) :
    f i+f (i+1)+f (i+2)=∑ j, f j := by
  rw [Fin.sum_univ_three]
  fin_cases i
  · change f 0+f 1+f 2=f 0+f 1+f 2
    rfl
  · change f 1+f 2+f 0=f 0+f 1+f 2
    ac_rfl
  · change f 2+f 0+f 1=f 0+f 1+f 2
    ac_rfl

/-- The product from all nine intersections is a square. In particular
the product of the nine reduced ordinary-sum differences divides the
cross factor of the support Vandermonde, with no factor at three. -/
theorem support_factorization {g : Grid ℤ} {S : ℤ}
    (gp : ∀ i j, 0 < g i j) (inj : g.Injective2)
    (rows : ∀ i, ∑ j, (g i j)^3=S) (cols : ∀ j, ∑ i, (g i j)^3=S) :
    ∃ x y : Grid ℤ, ∃ w : ℤ,
      (∀ i j, crossResultant g i j =
        (reducedDelta (leftSum g i j) (rightSum g i j))^2*normForm (x i j) (y i j)) ∧
      crossProduct g=deltaProduct g*w ∧
      (∏ i, ∏ j, normForm (x i j) (y i j))=w^2 := by
  have pair_eq (i j : Fin 3) :
      (g i (j+1))^3+(g i (j+2))^3=(g (i+1) j)^3+(g (i+2) j)^3 := by
    linear_combination three_cycle_sum (fun j => (g i j)^3) j -
      three_cycle_sum (fun i => (g i j)^3) i+rows i-cols j
  have witness (i j : Fin 3) : ∃ x y : ℤ, crossResultant g i j =
        (reducedDelta (leftSum g i j) (rightSum g i j))^2*normForm x y := by
    obtain ⟨_,x,y,_,_,_,h⟩ :=
      reduced_resultant (add_pos (gp i (j+1)) (gp i (j+2)))
        (add_pos (gp (i+1) j) (gp (i+2) j)) (pair_eq i j)
    exact ⟨x,y,h⟩
  choose x y h using witness
  have hn : ∀ i j, crossResultant g i j≠0 := by
    intro i j
    have ne (k : Fin 3) (hk : k≠i) (l : Fin 3) : g i l≠g k j :=
      fun q => hk (inj q).1.symm
    have a (k : Fin 3) : k+1≠k ∧ k+2≠k := by fin_cases k <;> decide
    unfold crossResultant pairResultant
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero
      (sub_ne_zero.mpr (ne (i+1) (a i).1 _))
      (sub_ne_zero.mpr (ne (i+2) (a i).2 _)))
      (sub_ne_zero.mpr (ne (i+1) (a i).1 _)))
      (sub_ne_zero.mpr (ne (i+2) (a i).2 _))
  have dn : deltaProduct g≠0 := by
    unfold deltaProduct
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    apply Finset.prod_ne_zero_iff.mpr
    intro j _ hz
    exact hn i j (by rw [h,hz]; ring)
  have hp : (crossProduct g)^2=(deltaProduct g)^2*(∏ i, ∏ j, normForm (x i j) (y i j)) := by
    rw [←product_resultants]
    simp only [h,Finset.prod_mul_distrib,Finset.prod_pow,deltaProduct]
  have d : deltaProduct g∣crossProduct g :=
    (Int.pow_dvd_pow_iff (by decide : (2:ℕ)≠0)).mp ⟨_,hp⟩
  obtain ⟨w,hw⟩ := d
  refine ⟨x,y,w,h,hw,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 dn)
  rw [hw,mul_pow] at hp
  exact hp.symm

#print axioms resultant_formula
#print axioms reduced_resultant
#print axioms product_resultants
#print axioms support_factorization

end OMA.SemiMagicCubes.WholeSquareSupportResultant
