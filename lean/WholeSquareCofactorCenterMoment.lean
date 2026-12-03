import WholeSquareCofactorCenterCRT

/-! A quadratic moment shared by every split phase center, independently
of its location in the physical grid. -/
namespace OMA.SemiMagicCubes.WholeSquareCofactorCenterMoment

open ResearchClaims
open WholeSquareCofactorStepPhase (phase centerSum square_zero_cancellation)
open WholeSquareCofactorCenterCRT (total modulus)
open scoped BigOperators

abbrev Cell := Fin 3 × Fin 3

def squareTotal (g : Grid ℤ) := ∑ i, ∑ j, (g i j)^2

def defect (g : Grid ℤ) (r : ℤ) := 3*r^2-squareTotal g

def reindex {R : Type} (g : Grid R) (c : Cell) : Grid R :=
  fun i j => g (i+c.1) (j+c.2)

private theorem sum_reindex {R : Type} [AddCommMonoid R] (g : Grid R) (c : Cell) :
    (∑ i, ∑ j, reindex g c i j)=(∑ i, ∑ j, g i j) := by
  calc
    _ = ∑ i, ∑ j, g (i+c.1) j := by
      apply Finset.sum_congr rfl
      intro i _
      exact Equiv.sum_comp (Equiv.addRight c.2) (g (i+c.1))
    _ = _ := Equiv.sum_comp (Equiv.addRight c.1) (fun i => ∑ j, g i j)

private theorem phase_cube {R : Type} [CommRing R] {w : R} (h : w^2+w+1=0) (i j : Fin 3) :
    (phase w i j)^3=1 := by
  have h3 : w^3=1 := by linear_combination (w-1)*h
  have h6 : (w^2)^3=1 := by rw [←pow_mul,show (2:ℕ)*3=3*2 by decide,pow_mul,h3,one_pow]
  fin_cases i <;> fin_cases j <;> simp [phase,h3,h6]

private theorem phase_square {R : Type} [CommRing R] (w : R) (i j : Fin 3) :
    phase (w^2) i j=(phase w i j)^2 := by
  fin_cases i <;> fin_cases j <;> simp [phase]

/-- At square-zero precision, the square of a phase grid has additive
cubes too. Apply the established cancellation to that conjugate frame. -/
theorem conjugate_moments {R : Type} [CommRing R] {w : R} {f : Grid R}
    (hw : w^2+w+1=0) (three : IsUnit (3:R)) (aUnit : IsUnit (f 0 0))
    (add : ∀ i j, f i j^3+f 0 0^3=f i 0^3+f 0 j^3)
    (line : ∀ i j, (f i j-phase w i j*f 0 0)^2=0) :
    (∑ i, ∑ j, f i j)=3*f 0 0 ∧ (∑ i, ∑ j, (f i j)^2)=3*(f 0 0)^2 := by
  have first := square_zero_cancellation hw (three.mul (aUnit.pow 2)) add line
  have cube (i j : Fin 3) :
      (f i j^2)^3=2*(f 0 0)^3*(f i j)^3-(f 0 0)^6 := by
    let a := f 0 0
    let t := phase w i j*a
    have tc : t^3=a^3 := by rw [show t=phase w i j*a by rfl,mul_pow,phase_cube hw i j,one_mul]
    have factor : (f i j)^3-a^3=(f i j-t)*((f i j)^2+f i j*t+t^2) := by
      linear_combination tc
    have nil : ((f i j)^3-a^3)^2=0 := by
      rw [factor,mul_pow,show (f i j-t)^2=0 from line i j,zero_mul]
    linear_combination nil
  let ff : Grid R := fun i j => (f i j)^2
  have add' (i j : Fin 3) : ff i j^3+ff 0 0^3=ff i 0^3+ff 0 j^3 := by
    dsimp [ff]
    rw [cube i j,cube 0 0,cube i 0,cube 0 j]
    linear_combination (2*(f 0 0)^3)*add i j
  have small' (i j : Fin 3) : (ff i j-phase (w^2) i j*ff 0 0)^2=0 := by
    dsimp [ff]
    rw [phase_square,←mul_pow]
    rw [show (f i j)^2-(phase w i j*f 0 0)^2 =
      (f i j-phase w i j*f 0 0)*(f i j+phase w i j*f 0 0) by ring,mul_pow,line i j,zero_mul]
  have hw' : (w^2)^2+w^2+1=0 := by linear_combination (w^2-w+1)*hw
  have unit' : IsUnit (3*ff 0 0^2) := three.mul ((aUnit.pow 2).pow 2)
  have second := square_zero_cancellation hw' unit' add' small'
  exact ⟨sub_eq_zero.mp first,sub_eq_zero.mp second⟩

private theorem unit_cast {p n : ℕ} (hp : p.Prime) {a : ℤ} (au : ¬ (p:ℤ) ∣ a) :
    IsUnit (a:ZMod (p^n)) := by
  obtain ⟨x,y,e⟩ := (((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr au).pow_left (m:=n))
  have ee := congrArg (fun t : ℤ => (t:ZMod (p^n))) e
  have zero : (p:ZMod (p^n))^n=0 := by simpa only [Nat.cast_pow] using ZMod.natCast_self (p^n)
  push_cast at ee
  rw [zero,mul_zero,zero_add] at ee
  exact isUnit_iff_exists_inv.mpr ⟨(y:ZMod (p^n)),by simpa only [mul_comm] using ee⟩

private theorem cast_dvd {p s : ℕ} {a : ℤ} (h : (p:ℤ)^s∣a) :
    (p:ZMod (p^(2*s)))^s∣(a:ZMod (p^(2*s))) := by
  obtain ⟨v,hv⟩ := h
  exact ⟨v,by push_cast [hv]; rfl⟩

/-- The same quadratic defect is divisible at a phase center anywhere in
the grid. The witness is at the original precision, with no lifted input. -/
theorem phase_defect_dvd {g : Grid ℤ} (hg : SortedRootGrid g) {r : ℤ} (hr : total g=3*r)
    {p s : ℕ} (hp : p.Prime) (p3 : p≠3) (c : Cell)
    (unit : ¬ (p:ℤ) ∣ g c.1 c.2) {w : ℤ}
    (cyclo : (p:ℤ)^s∣w^2+w+1)
    (pattern : ∀ i j, (p:ℤ)^s∣reindex g c i j-phase w i j*g c.1 c.2) :
    (p:ℤ)^(2*s)∣defect g r := by
  let N := p^(2*s)
  let R := ZMod N
  let I : R := (p:R)^s
  have I2 : I^2=0 := by
    change ((p:ZMod N)^s)^2=0
    rw [←pow_mul,mul_comm s 2,←Nat.cast_pow]
    exact ZMod.natCast_self N
  let f : Grid R := reindex (fun i j => (g i j:R)) c
  have fc : f 0 0=(g c.1 c.2:R) := by simp [f,reindex]
  have ua : IsUnit (f 0 0) := by rw [fc]; exact unit_cast hp unit
  have q3 : ¬ (p:ℤ)∣3 := by
    intro d
    exact p3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (by exact_mod_cast d))
  have u3 : IsUnit (3:R) := by simpa only [Int.cast_ofNat] using unit_cast (n:=2*s) hp q3
  obtain ⟨v,hv⟩ := isUnit_iff_exists_inv.mp u3
  let b : R := w
  let S := b^2+b+1
  have dS : I∣S := by
    simpa only [I,S,b,Int.cast_add,Int.cast_pow,Int.cast_one] using cast_dvd cyclo
  obtain ⟨h,hS⟩ := dS
  have S2 : S^2=0 := by rw [hS,mul_pow,I2,zero_mul]
  let z := b+v*(2*b+1)*S
  have hz : z^2+z+1=0 := by
    dsimp [z]
    linear_combination (v^2*(2*b+1)^2+4*v)*S2-S*hv
  have zz : I∣z-b := by
    refine ⟨v*(2*b+1)*h,?_⟩
    dsimp [z]
    rw [hS]
    ring
  have zz2 : I∣z^2-b^2 := by
    rw [show z^2-b^2=(z-b)*(z+b) by ring]
    exact zz.mul_right _
  have adjust (i j : Fin 3) : I∣phase z i j-phase b i j := by
    fin_cases i <;> fin_cases j <;> simp [phase] <;> first | exact zz | exact zz2
  have cast_phase (i j : Fin 3) : ((phase (A:=ℤ) w i j : ℤ):R)=phase b i j := by
    fin_cases i <;> fin_cases j <;> simp [phase,b]
  have small (i j : Fin 3) : (f i j-phase z i j*f 0 0)^2=0 := by
    have near : I∣f i j-phase b i j*f 0 0 := by
      simpa only [f,reindex,zero_add,Int.cast_sub,Int.cast_mul,cast_phase,I] using cast_dvd (pattern i j)
    have e : f i j-phase z i j*f 0 0 =
        (f i j-phase b i j*f 0 0)-(phase z i j-phase b i j)*f 0 0 := by ring
    have d : I∣f i j-phase z i j*f 0 0 := by rw [e]; exact dvd_sub near ((adjust i j).mul_right _)
    obtain ⟨k,hk⟩ := d
    rw [hk,mul_pow,I2,zero_mul]
  have add (i j : Fin 3) : f i j^3+f 0 0^3=f i 0^3+f 0 j^3 := by
    simpa only [f,reindex,zero_add,Int.cast_add,Int.cast_pow] using
      congrArg (Int.cast : ℤ → R)
        ((AxialSearch.rectangle hg (i+c.1) c.1 (j+c.2) c.2).trans (add_comm _ _))
  obtain ⟨first,second⟩ := conjugate_moments hz u3 ua add small
  have aSum : (total g:R)=3*f 0 0 := by
    rw [←first,sum_reindex]
    change (Int.castRingHom (ZMod N)) (∑ i, ∑ j, g i j) = _
    simp only [map_sum,Int.coe_castRingHom]
  have aSquareSum : (squareTotal g:R)=3*(f 0 0)^2 := by
    rw [←second]
    change (squareTotal g:R)=(∑ i, ∑ j, reindex (fun i j => (g i j:R)^2) c i j)
    rw [sum_reindex]
    change (Int.castRingHom (ZMod N)) (∑ i, ∑ j, (g i j)^2) = _
    simp only [map_sum,map_pow,Int.coe_castRingHom]
  have ar : (r:R)=f 0 0 := by
    apply u3.mul_left_cancel
    have eq : ((3*r:ℤ):ZMod N)=3*f 0 0 := by rwa [←hr]
    push_cast at eq
    exact eq
  have eq : (defect g r:R)=0 := by
    change ((3*r^2-squareTotal g:ℤ):ZMod N)=0
    push_cast
    rw [aSquareSum,ar,sub_self]
  exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd (defect g r) N).mp eq

private theorem root_le {g : Grid ℤ} (hg : SortedRootGrid g) (i j : Fin 3) : g i j≤g 2 2 :=
  ((hg.2.2.1 i).monotone (by omega)).trans ((hg.2.2.2.1 2).monotone (by omega))

theorem defect_height {g : Grid ℤ} (hg : SortedRootGrid g) {r : ℤ} (hr : total g=3*r)
    (lo : g 2 2<r) (hi : r≤3*g 2 2) : 0<defect g r ∧ defect g r≤18*(g 2 2)^2 := by
  have positive (i j : Fin 3) : 0<g i j*(r-g i j) :=
    mul_pos (hg.2.1 _ _) (sub_pos.mpr ((root_le hg i j).trans_lt lo))
  have sums : (∑ i, ∑ j, g i j*(r-g i j))=defect g r := by
    simp only [Fin.sum_univ_three,defect,squareTotal,total] at hr ⊢
    linear_combination r*hr
  have hpos : 0<∑ i, ∑ j, g i j*(r-g i j) :=
    Finset.sum_pos (fun i _ => Finset.sum_pos (fun j _ => positive i j) Finset.univ_nonempty)
      Finset.univ_nonempty
  have sq : (∑ i, ∑ j, (3*g i j-r)^2)=9*(squareTotal g-r^2) := by
    simp only [Fin.sum_univ_three,squareTotal,total] at hr ⊢
    linear_combination -(6*r)*hr
  have sn : 0≤ ∑ i, ∑ j, (3*g i j-r)^2 :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have rp : 0<r := (hg.2.1 2 2).trans lo
  rw [sq] at sn
  refine ⟨sums ▸ hpos,?_⟩
  unfold defect
  nlinarith only [sn,pow_le_pow_left₀ rp.le hi 2]

/-- Every selected center uses the same positive integer divisor. No
factor for the number of different centers appears in the height bound. -/
theorem all_centers_bound {g : Grid ℤ} (hg : SortedRootGrid g) (T : Finset ℕ)
    (s : ℕ → ℕ) (c : ℕ → Cell) (w : ℕ → ℤ) (prime : ∀ p∈T, p.Prime)
    (away : ∀ p∈T, p≠3) (unit : ∀ p∈T, ¬ (p:ℤ)∣g (c p).1 (c p).2)
    (cyclo : ∀ p∈T, (p:ℤ)^(s p)∣(w p)^2+w p+1)
    (pattern : ∀ p∈T, ∀ i j, (p:ℤ)^(s p)∣reindex g (c p) i j-phase (w p) i j*g (c p).1 (c p).2) :
    ∃ r : ℤ, total g=3*r ∧ modulus T s∣defect g r ∧ modulus T s≤18*(g 2 2)^2 := by
  obtain ⟨r,hr,lo,hi⟩ := WholeSquareCofactorCenterCRT.zero_representative hg
  have d : modulus T s∣defect g r := by
    apply DeterminantCredit.combine_primes _ prime
    intro p pm
    exact phase_defect_dvd hg hr (prime p pm) (away p pm) (c p) (unit p pm) (cyclo p pm) (pattern p pm)
  obtain ⟨pos,upper⟩ := defect_height hg hr lo hi
  exact ⟨r,hr,d,(Int.le_of_dvd pos d).trans upper⟩

private def perturb (i j : Fin 3) : ZMod 343 :=
  (if i=1 then 1 else 0)+(if j=1 then 1 else 0)

private def atSeven (i j : Fin 3) : ZMod 343 :=
  let x := 7*perturb i j
  phase (18:ZMod 343) i j*(1+229*x-305*x^2)

/-- The quadratic moment is not automatically zero one level higher.
All six sums of cubes come from the same additive value table. -/
theorem sharp_depth_seven :
    (∀ i j, atSeven i j^3=1+7*perturb i j) ∧
    (∑ i, ∑ j, atSeven i j)^2-3*(∑ i, ∑ j, (atSeven i j)^2)=(147:ZMod 343) := by
  decide +kernel

#print axioms conjugate_moments
#print axioms phase_defect_dvd
#print axioms defect_height
#print axioms all_centers_bound
#print axioms sharp_depth_seven

end OMA.SemiMagicCubes.WholeSquareCofactorCenterMoment
