import RowPrimePatternControl

/-! A complete local grid with an arbitrarily deep center and no slope or span credit. -/
namespace OMA.SemiMagicCubes.WholeSquareOuterSlopeCenterLocal

open RowPrimePatternControl

abbrev I := Fin 3

instance prime_eleven : Fact (Nat.Prime 11) := ⟨by norm_num⟩

def rowOffset : I → ℤ := ![-1,0,1]
def colOffset : I → ℤ := ![-3,0,3]
def tag (i j : I) := rowOffset i+colOffset j

def rootResidueInt : I → I → ℤ := ![![6,10,7],![2,0,9],![4,1,5]]
def rootResidue (i j : I) : ZMod 11 := rootResidueInt i j

private theorem residue_cube : ∀ i j : I, rootResidue i j^3=(tag i j:ZMod 11) := by
  decide +kernel

private theorem residue_derivative : ∀ i j : I, (i,j)≠(1,1) →
    (3:ZMod 11)*(rootResidue i j)^2≠0 := by
  decide +kernel

theorem residue_distinct : ∀ i j k l : I, (i,j)≠(k,l) → rootResidue i j≠rootResidue k l := by
  decide +kernel

def ratio (x y z : ZMod 11) := (y-x)/(z-x)

theorem residue_slopes :
    (∀ i k : I, i≠k → ∀ e : I ≃ I,
      ratio (rootResidue i (e 0)) (rootResidue i (e 1)) (rootResidue i (e 2)) ≠
      ratio (rootResidue k (e 0)) (rootResidue k (e 1)) (rootResidue k (e 2))) ∧
    (∀ j l : I, j≠l → ∀ e : I ≃ I,
      ratio (rootResidue (e 0) j) (rootResidue (e 1) j) (rootResidue (e 2) j) ≠
      ratio (rootResidue (e 0) l) (rootResidue (e 1) l) (rootResidue (e 2) l)) := by
  decide +kernel

def heightScale (n : ℕ) : ℤ := 11^n

def values (n : ℕ) (i j : I) : ℤ :=
  8*(heightScale n)^3+((heightScale n)^3+1)*tag i j

theorem values_additive (n : ℕ) (i k j l : I) :
    values n i j+values n k l=values n i l+values n k j := by
  unfold values tag
  ring

theorem values_center (n : ℕ) : values n 1 1=(2*heightScale n)^3 := by
  have t : tag 1 1=0 := by decide
  unfold values
  rw [t]
  ring

private theorem values_mod (n : ℕ) (np : 0<n) (i j : I) :
    (values n i j:ZMod 11)=(tag i j:ZMod 11) := by
  unfold values heightScale
  push_cast
  rw [show (11:ZMod 11)=0 by decide,zero_pow np.ne']
  ring

/-- All nine equations lift, with an exact center chosen before lifting
the other eight cells. No root difference is zero modulo 11. -/
theorem full_local_control (n : ℕ) (np : 0<n) :
    ∃ x : I → I → ℤ_[11], x 1 1=((2*heightScale n:ℤ):ℤ_[11]) ∧
      (∀ i j, x i j^3=(values n i j:ℤ_[11])) ∧
      (∀ i j, PadicInt.toZMod (x i j)=rootResidue i j) := by
  have noncenter (i j : I) (h : (i,j)≠(1,1)) :
      ∃ x : ℤ_[11], x^3=(values n i j:ℤ_[11]) ∧ PadicInt.toZMod x=rootResidue i j := by
    apply root_near (p:=11) (A:=rootResidueInt i j)
    · push_cast
      exact residue_derivative i j h
    · push_cast
      change rootResidue i j^3-(values n i j:ZMod 11)=0
      rw [values_mod n np,residue_cube,sub_self]
  classical
  let x (i j : I) : ℤ_[11] := if h : (i,j)=(1,1) then
    ((2*heightScale n:ℤ):ℤ_[11]) else Classical.choose (noncenter i j h)
  refine ⟨x,by simp [x],?_,?_⟩
  · intro i j
    by_cases h : (i,j)=(1,1)
    · have a : i=1 := congrArg Prod.fst h
      have b : j=1 := congrArg Prod.snd h
      subst i
      subst j
      simp only [x,dif_pos rfl,values_center,Int.cast_pow]
    · simpa only [x,dif_neg h] using (Classical.choose_spec (noncenter i j h)).1
  · intro i j
    by_cases h : (i,j)=(1,1)
    · have a : i=1 := congrArg Prod.fst h
      have b : j=1 := congrArg Prod.snd h
      subst i
      subst j
      simp only [x,dif_pos rfl]
      rw [map_intCast]
      unfold heightScale
      push_cast
      rw [show (11:ZMod 11)=0 by decide,zero_pow np.ne',mul_zero]
      decide +kernel
    · simpa only [x,dif_neg h] using (Classical.choose_spec (noncenter i j h)).2

private theorem tags_range : ∀ i j : I, -4≤tag i j ∧ tag i j≤4 := by decide +kernel
private theorem tag_row : ∀ i j l : I, j<l → 1≤tag i l-tag i j := by decide +kernel
private theorem tag_col : ∀ i k j : I, i<k → 1≤tag k j-tag i j := by decide +kernel

/-- The same prescribed values have real cube-root spans uniformly
comparable to their maximum, so a separate real small-span test also fails. -/
theorem values_spacing (n : ℕ) (np : 0<n) :
    (∀ i j, (heightScale n)^3≤values n i j ∧ values n i j≤(3*heightScale n)^3) ∧
    (∀ i j l : I, j<l → (heightScale n)^3≤values n i l-values n i j) ∧
    (∀ i k j : I, i<k → (heightScale n)^3≤values n k j-values n i j) := by
  let u := heightScale n
  have e : (11:ℤ)≤u := by
    unfold u heightScale
    simpa only [pow_one] using pow_le_pow_right₀ (show (1:ℤ)≤11 by decide) (Nat.succ_le_iff.mpr np)
  have ep : 0≤u^3 := pow_nonneg (by omega) _
  constructor
  · intro i j
    obtain ⟨a,b⟩ := tags_range i j
    have low := mul_le_mul_of_nonneg_left a (show 0≤u^3+1 by positivity)
    have high := mul_le_mul_of_nonneg_left b (show 0≤u^3+1 by positivity)
    have t : (4:ℤ)≤u^3 :=
      (show (4:ℤ)≤(11:ℤ)^3 by decide).trans (pow_le_pow_left₀ (by decide) e 3)
    change u^3≤8*u^3+(u^3+1)*tag i j ∧ 8*u^3+(u^3+1)*tag i j≤(3*u)^3
    constructor <;> nlinarith only [low,high,t]
  have span {a b : ℤ} (h : 1≤b-a) :
      u^3≤(8*u^3+(u^3+1)*b)-(8*u^3+(u^3+1)*a) := by
    have t := mul_le_mul_of_nonneg_left h (show 0≤u^3+1 by positivity)
    nlinarith only [t]
  exact ⟨fun i j l hl => span (tag_row i j l hl),fun i k j hi => span (tag_col i k j hi)⟩

#print axioms residue_distinct
#print axioms residue_slopes
#print axioms values_additive
#print axioms full_local_control
#print axioms values_spacing

end OMA.SemiMagicCubes.WholeSquareOuterSlopeCenterLocal
