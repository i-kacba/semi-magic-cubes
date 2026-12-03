import WholeSquareQuarticReadingDenominators
import WholeSquareQuarticUnitSupport

/-! Local cube controls for the exact numerator and the nine mark budget. -/
namespace OMA.SemiMagicCubes.WholeSquareQuarticOverlapLocal

open ResearchClaims WholeSquareMixedMinor
open SixGapSharpness (indexPair)
open scoped BigOperators

local instance : Fact (Nat.Prime 31) := ⟨by decide⟩

private abbrev R := ℤ_[31]
private abbrev F := ZMod 31
private abbrev table : Grid F := WholeSquareCofactorPivotLocal.phase 5
private noncomputable abbrev red : R →+* F := PadicInt.toZMod

private theorem residue_blind :
    ∀ i j, (∑ k, ∑ l, table k l) - 3*table i j ≠ 0 := by
  decide +kernel

private theorem residue_unit : ∀ i j, table i j≠0 := by decide +kernel

private theorem residue_axial :
    (∀ i j k, j≠k → table i j-table i k≠0) ∧
    (∀ i k j, i≠k → table i j-table k j≠0) := by
  decide +kernel

private theorem residue_det :
    (Matrix.of table).det≠0 ∧ minor table≠0 := by
  simp only [Matrix.det_fin_three,Matrix.of_apply]
  decide +kernel

private theorem valuation_zero_of_red {x : R} (h : red x≠0) : x.valuation=0 := by
  have x0 : x≠0 := fun e => h (by rw [e,map_zero])
  by_contra v
  have d := (PadicInt.mem_span_pow_iff_le_valuation x x0 1).2 (by omega)
  rw [pow_one,Ideal.mem_span_singleton] at d
  obtain ⟨q,hq⟩ := d
  exact h (by rw [hq,map_mul,map_natCast,ZMod.natCast_self,zero_mul])

noncomputable def steps (g : Grid R) : R :=
  (∏ i : Fin 3, ∏ j : Fin 3, (g (indexPair i).2 j-g (indexPair i).1 j))*
    (∏ j : Fin 3, ∏ i : Fin 3, (g i (indexPair j).2-g i (indexPair j).1))

/-- The entire local depth of the exact numerator is outside the product
of the nine centered readings at 31. -/
theorem whole_depth_outside {s : ℕ} (sp : 0<s) :
    ∃ g : Grid R,
      (∀ i j,g i j^3=(WholeSquareCofactorPivotLocal.values (31^s) i j:R)) ∧
      (∀ i j, red (g i j)≠0) ∧
      (∀ i j, (∑ k, ∑ l, g k l)-3*g i j ≠ 0 ∧
        ((∑ k, ∑ l, g k l)-3*g i j).valuation=0) ∧
      2*WholeSquareCofactorPivotLocal.totalDepth s -
        ((minor g*(Matrix.of g).det)^2*steps g).valuation=4*s := by
  let V := WholeSquareCofactorPivotLocal.values (31^s)
  have ep : (((31:ℤ)^s:ℤ):F)=0 := by
    rw [Int.cast_pow,show ((31:ℤ):F)=0 by decide,zero_pow sp.ne']
  have v0 (i j : Fin 3) : (V i j:F) = (WholeSquareCofactorPivotLocal.values 0 i j:F) := by
    fin_cases i <;> fin_cases j <;> simp [V,WholeSquareCofactorPivotLocal.values,
      WholeSquareCofactorPivotLocal.rows,WholeSquareCofactorPivotLocal.cols,ep] <;> norm_num
  have c0 : ∀ i j, table i j^3=(WholeSquareCofactorPivotLocal.values 0 i j:F) := by decide +kernel
  obtain ⟨g,cubes,res⟩ := WholeSquareQuarticUnitSupport.phase_lift
    (p:=31) (V:=V) (F:=table) (by decide) residue_unit
    (fun i j => (c0 i j).trans (v0 i j).symm)
  refine ⟨g,cubes,fun i j => by simpa only [res] using residue_unit i j,?_,?_⟩
  · intro i j
    have d : red ((∑ k, ∑ l, g k l)-3*g i j)≠0 := by
      simpa only [map_sub,map_sum,map_mul,map_ofNat,res] using residue_blind i j
    exact ⟨fun e => d (by rw [e,map_zero]),valuation_zero_of_red d⟩
  · have ne (i : Fin 3) : (indexPair i).2≠(indexPair i).1 := by fin_cases i <;> decide
    have hs : red (steps g)≠0 := by
      simp only [steps,map_mul,map_prod,map_sub,res,ne_eq]
      refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ =>
        Finset.prod_ne_zero_iff.mpr fun j _ => residue_axial.2 _ _ _ (ne i))
        (Finset.prod_ne_zero_iff.mpr fun j _ =>
          Finset.prod_ne_zero_iff.mpr fun i _ => residue_axial.1 _ _ _ (ne j))
    have hm : red (minor g)≠0 := by
      simp only [minor,m,map_sub,map_mul,map_add,res]
      exact residue_det.2
    have hd : red (Matrix.of g).det≠0 := by
      have mat : red.mapMatrix (Matrix.of g)=Matrix.of table := by
        ext i j
        exact res i j
      rw [red.map_det,mat]
      exact residue_det.1
    have weight : red ((minor g*(Matrix.of g).det)^2*steps g)≠0 := by
      simp only [map_mul,map_pow]
      exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero hm hd)) hs
    rw [valuation_zero_of_red weight,Nat.sub_zero,(WholeSquareCofactorPivotLocal.omitted_depth_obstruction sp).1]
    omega

/-- One marked cell at the center in a different local pattern. -/
def thin {A : Type} [Ring A] (w : A) : Grid A :=
  ![![1,2,3],![w,2*w^2,3*w],![w,2,3*w^2]]

theorem thin_identities {A : Type} [CommRing A] {w : A} (cyc : w^2+w+1=0) :
    (∑ i, ∑ j, thin w i j)=3 ∧
    (Matrix.of (thin w)).det=6*(w^2-w)^2 ∧
    minor (thin w)=(w-2)*(w-1)^2 ∧
    ∀ i j, (thin w i j)^3=(![1,8,27]:Fin 3→A) j := by
  have cube : w^3=1 := by linear_combination (w-1)*cyc
  have sixth : (w^2)^3=1 := by rw [←pow_mul,show (2:ℕ)*3=3*2 by decide,pow_mul,cube,one_pow]
  refine ⟨?_,?_,?_,?_⟩
  · simp [thin,Fin.sum_univ_three]
    linear_combination 5*cyc
  · simp [thin,Matrix.det_fin_three]
    ring
  · change (2+w-1-2*w^2)*(3*w+2-2*w^2-3*w^2)-
      (3+2*w^2-2-3*w)*(2*w^2+w-w-2)=_
    linear_combination 6*(w-1)^2*cyc
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [thin,cube,sixth,mul_pow] <;> norm_num

/-- The square-zero first correction enforces the center reading,
while the nine cubes have a common additive row perturbation. -/
theorem corrected_thin {A : Type} [CommRing A] {w h a b : A}
    (cyc : w^2+w+1=0) (hh : h^2=0) (units : 3*a=1) (units8 : 24*b=1)
    {c : A} (c_unit : c*(b*(∑ i, thin w i 1))=1) :
    ∃ t : A, ∃ f : Grid A, (∑ i, ∑ j, f i j)=3*f 0 0 ∧
      (∀ i j, f i j^3=(![1,8,27]:Fin 3→A) j+
         h*((i.val:A)+(if j=1 then t else 0))) ∧
      ∀ i j, h ∣ f i j-thin w i j := by
  -- The inverse 81 is a cube of the inverse of 3 times another inverse of 3.
  let factor : Fin 3→A := ![a,b,a^4]
  let q (i j : Fin 3) := thin w i j*factor j
  let U := ∑ i, ∑ j, q i j*(i.val:A)
  let V := ∑ i, q i 1
  let t := -U*c
  let f : Grid A := fun i j => thin w i j+h*(q i j*((i.val:A)+(if j=1 then t else 0)))
  have cv : c*V=1 := by
    rw [Finset.mul_sum] at c_unit
    simpa [V,q,factor,mul_comm] using c_unit
  have f00 : f 0 0=1 := by simp [f,thin]
  have add : ∑ i, ∑ j, q i j*((i.val:A)+(if j=1 then t else 0))=U+t*V := by
    simp only [mul_add,Finset.sum_add_distrib,U,V]
    congr 1
    calc
      _ = ∑ i : Fin 3, q i 1*t := by
        apply Finset.sum_congr rfl
        intro i _
        simp
      _ = _ := by rw [←Finset.sum_mul]; ring
  have balance : U+t*V=0 := by dsimp [t]; linear_combination -U*cv
  refine ⟨t,f,?_,?_,?_⟩
  · rw [f00,mul_one]
    change (∑ i, ∑ j, (thin w i j+h*(q i j*((i.val:A)+(if j=1 then t else 0)))))=3
    simp only [Finset.sum_add_distrib,←Finset.mul_sum,(thin_identities cyc).1,add,balance,mul_zero,
      add_zero]
  · intro i j
    have base := (thin_identities cyc).2.2.2 i j
    have mul_unit : 3*((![1,8,27]:Fin 3→A) j)*factor j=1 := by
      have a4 : 81*a^4=1 := by
        have e := congrArg (fun x : A => x^4) units
        linear_combination e
      fin_cases j <;> norm_num [factor]
      · exact units
      · exact units8
      · exact a4
    let d := ((i.val:A)+(if j=1 then t else 0))
    change (thin w i j+h*(q i j*d))^3 = (![1,8,27]:Fin 3→A) j+h*d
    calc
      _ = (thin w i j)^3+h*(3*(thin w i j)^3*factor j)*d := by
        dsimp only [q]
        linear_combination (3*thin w i j*(thin w i j*factor j*d)^2+
          h*(thin w i j*factor j*d)^3)*hh
      _ = _ := by rw [base,mul_unit,mul_one]
  · intro i j
    exact ⟨q i j*((i.val:A)+(if j=1 then t else 0)), by dsimp [f]; ring⟩

theorem same_residue_depth {p : ℕ} [Fact p.Prime] {x y : ℤ_[p]}
    (three : (3:ZMod p)≠0) (unit : PadicInt.toZMod x≠0)
    (same : PadicInt.toZMod x=PadicInt.toZMod y) (n : ℕ) :
    (p:ℤ_[p])^n ∣ x^3-y^3 ↔ (p:ℤ_[p])^n ∣ x-y := by
  let q := x^2+x*y+y^2
  have res : PadicInt.toZMod q=(3:ZMod p)*(PadicInt.toZMod x)^2 := by
    simp only [q,map_add,map_mul,map_pow,←same]
    ring
  have qu : IsUnit q := by
    by_contra no
    obtain ⟨a,ha⟩ := (PadicInt.norm_lt_one_iff_dvd q).mp (PadicInt.not_isUnit_iff.mp no)
    have dz := congrArg PadicInt.toZMod ha
    rw [res,map_mul,map_natCast,ZMod.natCast_self,zero_mul] at dz
    exact (mul_ne_zero three (pow_ne_zero _ unit)) dz
  have e : x^3-y^3=(x-y)*q := by dsimp [q]; ring
  rw [e]
  exact qu.dvd_mul_right

/-- Two determinants credit an additive perturbation of a separable phase
at different orders. -/
theorem rank_one_credits {A : Type} [CommRing A] (a b : Fin 3 → A)
    (e : Grid A) (t : A) :
    t^2 ∣ (Matrix.of (fun i j => a i*b j+t*e i j)).det ∧
    t ∣ minor (fun i j => a i*b j+t*e i j) := by
  let base : Grid A := fun i j => a i*b j
  let f (k : Fin 3) : Grid A := fun i j => if i=k then base i j else e i j
  constructor
  · refine ⟨(Matrix.of (f 0)).det+(Matrix.of (f 1)).det+(Matrix.of (f 2)).det+
      t*(Matrix.of e).det,?_⟩
    simp [Matrix.det_fin_three,f,base]
    ring
  · refine ⟨m base 0 0*m e 1 1+m e 0 0*m base 1 1-
      m base 0 1*m e 1 0-m e 0 1*m base 1 0+t*minor e,?_⟩
    simp [minor,m,base]
    ring

#print axioms whole_depth_outside
#print axioms thin_identities
#print axioms corrected_thin
#print axioms same_residue_depth
#print axioms rank_one_credits

end OMA.SemiMagicCubes.WholeSquareQuarticOverlapLocal
