import WholeSquareCofactorStepPhase
import RowPrimePatternControl
import WholeSquareBlackboard

/-! One positive additive value table realizes different centers at two
split places, with arbitrarily high, independently prescribed precision. -/
namespace OMA.SemiMagicCubes.WholeSquareCofactorCenterLocal

open ResearchClaims
open WholeSquareCofactorStepPhase (phase)
open WholeSquareMixedMinor (minor m)

def values (n : ℤ) : Grid ℤ :=
  fun i j => 1+n*(3*(i.val:ℤ)+j.val)

theorem values_additive (n : ℤ) : SixGapSharpness.IsAdditive (values n) := by
  intro i j
  simp [values]
  ring

theorem values_shape {n : ℤ} (np : 0<n) :
    (values n).Injective2 ∧ (∀ i j, 0<values n i j ∧ values n i j≤1+8*n) := by
  constructor
  · intro i k j l e
    change 1+n*(3*(i.val:ℤ)+j.val)=1+n*(3*(k.val:ℤ)+l.val) at e
    have t := mul_left_cancel₀ np.ne' (add_left_cancel e)
    have a := i.isLt
    have b := j.isLt
    have c := k.isLt
    have d := l.isLt
    exact ⟨Fin.ext (by omega),Fin.ext (by omega)⟩
  · intro i j
    have hi := i.isLt
    have hj := j.isLt
    have lo : 0≤3*(i.val:ℤ)+j.val := by positivity
    have hi' : 3*(i.val:ℤ)+j.val≤8 := by omega
    have up := mul_le_mul_of_nonneg_left hi' np.le
    unfold values
    exact ⟨by have := mul_nonneg np.le lo; omega, by linarith only [up]⟩

theorem value_gap_product (n : ℤ) : SixGapSharpness.gapProduct (values n)=108*n^6 := by
  simp only [SixGapSharpness.gapProduct, SixGapSharpness.indexPair, Fin.prod_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    values, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  ring

theorem value_gap_valuations (s t : ℕ) :
    let n : ℤ := 7^s*13^t
    padicValInt 7 (SixGapSharpness.gapProduct (values n))=6*s ∧
      padicValInt 13 (SixGapSharpness.gapProduct (values n))=6*t := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  let _ : Fact (Nat.Prime 13) := ⟨by decide⟩
  dsimp only
  rw [value_gap_product]
  have seven : (7:ℤ)≠0 := by decide
  have thirteen : (13:ℤ)≠0 := by decide
  have n0 := mul_ne_zero (pow_ne_zero s seven) (pow_ne_zero t thirteen)
  have e (p : ℕ) [Fact p.Prime] :
      padicValInt p (108*(7^s*13^t:ℤ)^6)=padicValInt p 108+
        6*(s*padicValInt p 7+t*padicValInt p 13) := by
    rw [padicValInt.mul (by decide : (108:ℤ)≠0) (pow_ne_zero _ n0),
      WholeSquareBlackboard.padicValInt_pow n0,
      padicValInt.mul (pow_ne_zero s seven) (pow_ne_zero t thirteen),
      WholeSquareBlackboard.padicValInt_pow seven,WholeSquareBlackboard.padicValInt_pow thirteen]
  constructor
  · rw [e 7,show padicValInt 7 (108:ℤ)=0 by decide +kernel,
      show padicValInt 7 (7:ℤ)=1 by decide +kernel,show padicValInt 7 (13:ℤ)=0 by decide +kernel]
    omega
  · rw [e 13,show padicValInt 13 (108:ℤ)=0 by decide +kernel,
      show padicValInt 13 (7:ℤ)=0 by decide +kernel,show padicValInt 13 (13:ℤ)=1 by decide +kernel]
    omega

def atCenter {R : Type} [CommRing R] (z : R) (r c : Fin 3) : Grid R :=
  fun i j => phase z (i-r) (j-c)

def FlatCenter {R : Type} (f : Grid R) (r c : Fin 3) : Prop :=
  (∀ j, f r j=f r c) ∧ (∀ i, f i c=f r c)

private theorem units_near_one {p : ℕ} [Fact p.Prime] (three : (3:ZMod p)≠0)
    {n : ℤ} {s : ℕ} (sp : 0<s) (d : (p:ℤ)^s∣n) :
    ∃ f : Grid ℤ_[p], ∀ i j, f i j^3=(values n i j:ℤ) ∧
      PadicInt.toZMod (f i j)=1 ∧ (p:ℤ_[p])^s∣f i j-1 := by
  have hz : (n:ZMod p)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    ((dvd_pow_self _ sp.ne').trans d)
  have val (i j : Fin 3) : (values n i j:ZMod p)=1 := by simp [values,hz]
  have all (i j : Fin 3) : ∃ f : ℤ_[p], f^3=(values n i j:ℤ) ∧
      PadicInt.toZMod f=1 ∧ (p:ℤ_[p])^s∣f-1 := by
    obtain ⟨x,cube,res⟩ := RowPrimePatternControl.root_near (p := p) (u := values n i j) (A := 1)
      (by simpa using three) (by simp [val i j])
    have res1 : PadicInt.toZMod x=1 := by simpa using res
    let q := x^2+x+1
    have hq : PadicInt.toZMod q=3 := by
      simp only [q,map_add,map_pow,map_one,res1,one_pow]
      norm_num
    have unit : IsUnit q := by
      by_contra no
      obtain ⟨z,hz'⟩ := (PadicInt.norm_lt_one_iff_dvd q).mp (PadicInt.not_isUnit_iff.mp no)
      have e := congrArg PadicInt.toZMod hz'
      rw [hq,map_mul,map_natCast,ZMod.natCast_self,zero_mul] at e
      exact three e
    have np : (p:ℤ_[p])^s∣(n:ℤ_[p]) := by
      obtain ⟨k,hk⟩ := d
      refine ⟨(k:ℤ_[p]),?_⟩
      simpa only [Int.cast_mul,Int.cast_pow,Int.cast_natCast] using
        congrArg (Int.cast : ℤ → ℤ_[p]) hk
    have fact : (x-1)*q=(n:ℤ_[p])*(3*(i.val:ℤ_[p])+j.val) := by
      unfold q
      rw [show (x-1)*(x^2+x+1)=x^3-1 by ring,cube]
      simp [values]
    have prod := np.mul_right (3*(i.val:ℤ_[p])+j.val)
    rw [←fact] at prod
    exact ⟨x,cube,res1,unit.dvd_mul_right.mp prod⟩
  choose f hf using all
  exact ⟨f,hf⟩

private theorem cube_phase {R : Type} [CommRing R] {w : R} (h : w^3=1) (i j : Fin 3) :
    (phase w i j)^3=1 := by
  have e : (w^2)^3=1 := by rw [←pow_mul,show (2:ℕ)*3=3*2 by decide,pow_mul,h,one_pow]
  fin_cases i <;> fin_cases j <;> simp [phase,h,e]

structure LocalPhase (p s : ℕ) [Fact p.Prime] (n w : ℤ) (r c : Fin 3)
    (z : ℤ_[p]) (f : Grid ℤ_[p]) : Prop where
  cyclotomic : z^2+z+1=0
  cubes : ∀ i j, f i j^3=(values n i j:ℤ)
  residues : ∀ i j, PadicInt.toZMod (f i j)=atCenter (w:ZMod p) r c i j
  precision : ∀ i j, (p:ℤ_[p])^s ∣ f i j-atCenter z r c i j*f r c

theorem realize {p : ℕ} [Fact p.Prime] (three : (3:ZMod p)≠0)
    {n w : ℤ} {s : ℕ} (sp : 0<s) (d : (p:ℤ)^s∣n)
    (w3 : (w:ZMod p)^3=1) (w1 : (w:ZMod p)≠1) (r c : Fin 3) :
    ∃ z f, LocalPhase p s n w r c z f := by
  have w0 : (w:ZMod p)≠0 := by
    intro e
    rw [e,zero_pow (by decide : 3≠0)] at w3
    exact zero_ne_one w3
  obtain ⟨z,z3,zr⟩ := RowPrimePatternControl.root_near (p := p) (u := 1) (A := w)
    (by simpa only [Int.cast_mul,Int.cast_pow,Int.cast_ofNat] using mul_ne_zero three (pow_ne_zero 2 w0))
    (by simp [w3])
  have cube : z^3=1 := by simpa using z3
  have z1 : z≠1 := by
    intro e
    rw [e,map_one] at zr
    exact w1 zr.symm
  have cyc : z^2+z+1=0 := by
    have eq : (z-1)*(z^2+z+1)=0 := by linear_combination cube
    exact (mul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr z1)
  obtain ⟨x,hx⟩ := units_near_one three sp d
  let f : Grid ℤ_[p] := fun i j => atCenter z r c i j*x i j
  have cast_phase (i j : Fin 3) : PadicInt.toZMod (phase z i j)=phase (w:ZMod p) i j := by
    fin_cases i <;> fin_cases j <;> simp [phase,zr]
  refine ⟨z,f,cyc,?_,?_,?_⟩
  · intro i j
    simp only [f,atCenter,mul_pow,cube_phase cube,one_mul,(hx i j).1]
  · intro i j
    simp only [f,atCenter,map_mul,cast_phase,(hx i j).2.1,mul_one]
  · intro i j
    have e : f r c=x r c := by simp [f,atCenter,phase]
    rw [e]
    change (p:ℤ_[p])^s∣atCenter z r c i j*x i j-atCenter z r c i j*x r c
    rw [←mul_sub]
    have d : (p:ℤ_[p])^s∣x i j-x r c := by
      simpa only [sub_sub_sub_cancel_right] using dvd_sub (hx i j).2.2 (hx r c).2.2
    exact d.mul_left _

theorem flat_at_seven :
    ∀ i j, FlatCenter (atCenter (2:ZMod 7) 0 0) i j ↔ (i,j)=((0,0):Fin 3×Fin 3) := by
  unfold FlatCenter
  decide +kernel

theorem flat_at_thirteen :
    ∀ i j, FlatCenter (atCenter (3:ZMod 13) 1 1) i j ↔ (i,j)=((1,1):Fin 3×Fin 3) := by
  unfold FlatCenter
  decide +kernel

theorem determinants_at_seven :
    (Matrix.of (atCenter (2:ZMod 7) 0 0)).det≠0 ∧ minor (atCenter (2:ZMod 7) 0 0)≠0 := by
  simp only [Matrix.det_fin_three,Matrix.of_apply]
  decide +kernel

theorem determinants_at_thirteen :
    (Matrix.of (atCenter (3:ZMod 13) 1 1)).det≠0 ∧ minor (atCenter (3:ZMod 13) 1 1)≠0 := by
  simp only [Matrix.det_fin_three,Matrix.of_apply]
  decide +kernel

/-- The two places use the same positive additive integer values. Their
unit root tables are local and have different unique residue centers. -/
theorem simultaneous {s t : ℕ} (sp : 0<s) (tp : 0<t) :
    letI : Fact (Nat.Prime 7) := ⟨by decide⟩
    letI : Fact (Nat.Prime 13) := ⟨by decide⟩
    let n : ℤ := 7^s*13^t
    (∃ z f, LocalPhase 7 s n 2 0 0 z f) ∧
      (∃ z f, LocalPhase 13 t n 3 1 1 z f) := by
  dsimp only
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  let _ : Fact (Nat.Prime 13) := ⟨by decide⟩
  refine ⟨?_,?_⟩
  · exact realize (p := 7) (by decide) sp (by simpa only [Nat.cast_ofNat] using dvd_mul_right (7^s:ℤ) (13^t))
      (by decide) (by decide) 0 0
  · exact realize (p := 13) (by decide) tp (by simpa only [Nat.cast_ofNat] using dvd_mul_left (13^t:ℤ) (7^s))
      (by decide) (by decide) 1 1

#print axioms values_additive
#print axioms values_shape
#print axioms value_gap_product
#print axioms value_gap_valuations
#print axioms realize
#print axioms flat_at_seven
#print axioms flat_at_thirteen
#print axioms determinants_at_seven
#print axioms determinants_at_thirteen
#print axioms simultaneous

end OMA.SemiMagicCubes.WholeSquareCofactorCenterLocal
