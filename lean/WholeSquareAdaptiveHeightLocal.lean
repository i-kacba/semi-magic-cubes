import WholeSquareSplitPhaseLocal

/-! A shared pivot denominator removes the entire colliding power in a
31-adic full cube table whose ninth root is a prescribed integer. -/
namespace OMA.SemiMagicCubes.WholeSquareAdaptiveHeight

open ResearchClaims WholeSquareMixedMinor

local instance : Fact (Nat.Prime 31) := ⟨by decide⟩
local notation "R" => ℤ_[31]
local notation "red" => PadicInt.toZMod

def rowBase (q : ℤ) : Fin 3 → ℤ := ![q^3-3*q-30,q^3-2*q-30,q^3]

def colBase (q : ℤ) : Fin 3 → ℤ := ![q^3-5*q-30,q^3-5*q-16,q^3]

def pivotValues (q : ℤ) : Grid ℤ := fun i j => rowBase q i + colBase q j - q^3

private def pivotSeed : Grid ℤ := ![![4,8,1],![4,9,25],![1,17,0]]

def lineProduct {F : Type} [CommRing F] (g : Grid F) (i : Fin 3) : F :=
  g i 0 * g i 1 * g i 2

def rootProduct {F : Type} [CommRing F] (g : Grid F) : F :=
  lineProduct g 0 * lineProduct g 1 * lineProduct g 2

/-- At column zero this is the signed row-product determinant. -/
def secantAt {F : Type} [CommRing F] (g : Grid F) (j : Fin 3) : F :=
  (g 2 j^3-g 0 j^3)*(lineProduct g 1-lineProduct g 0) -
    (g 1 j^3-g 0 j^3)*(lineProduct g 2-lineProduct g 0)

private theorem unit_of_red {x : R} (h : red x ≠ 0) : IsUnit x := by
  by_contra hn
  obtain ⟨y,hy⟩ := (PadicInt.norm_lt_one_iff_dvd x).mp (PadicInt.not_isUnit_iff.mp hn)
  exact h (by rw [hy, map_mul, map_natCast, ZMod.natCast_self, zero_mul])

private theorem valuation_of_unit {x : R} (hx : IsUnit x) : x.valuation = 0 := by
  by_contra hn
  have dv := (PadicInt.mem_span_pow_iff_le_valuation x hx.ne_zero 1).2 (by omega)
  rw [pow_one,Ideal.mem_span_singleton] at dv
  have zero : red x = 0 := by
    rwa [← RingHom.mem_ker,PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,Ideal.mem_span_singleton]
  exact (hx.map red).ne_zero zero

private theorem gap_depth {s : ℕ} (hs : 0 < s) :
    padicValInt 31 (SixGapSharpness.gapProduct (pivotValues ((31 : ℤ)^s))) = s := by
  let q : ℤ := 31^s
  let c := (3*q+30)*(2*q+30)*14*(5*q+30)*(5*q+16)
  have prod : SixGapSharpness.gapProduct (pivotValues q) = q*c := by
    unfold SixGapSharpness.gapProduct
    rw [Fin.prod_univ_three,Fin.prod_univ_three]
    change ((pivotValues q 1 0-pivotValues q 0 0) *
      (pivotValues q 2 0-pivotValues q 0 0) * (pivotValues q 2 0-pivotValues q 1 0)) *
      ((pivotValues q 0 1-pivotValues q 0 0) * (pivotValues q 0 2-pivotValues q 0 0) *
      (pivotValues q 0 2-pivotValues q 0 1)) = q*c
    simp only [pivotValues,rowBase,colBase,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons,c]
    ring
  have qzero : (q : ZMod 31) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 31).mpr (dvd_pow (dvd_refl 31) hs.ne')
  have unit : ¬ (31 : ℤ) ∣ c := by
    intro h
    have h' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 31).mpr h
    dsimp only [c] at h'
    push_cast at h'
    rw [qzero] at h'
    exact (by decide : (30*30*14*30*16 : ZMod 31) ≠ 0) (by simpa only [mul_zero,zero_add] using h')
  have qc : q ≠ 0 := pow_ne_zero _ (by decide)
  have nc : c ≠ 0 := fun h => unit (h ▸ dvd_zero _)
  rw [prod,padicValInt.mul qc nc,padicValInt.eq_zero_of_not_dvd unit,add_zero]
  change padicValInt 31 ((31 : ℤ)^s) = s
  have v : padicValInt 31 (31 : ℤ) = 1 := padicValInt_self (p := 31)
  rw [WholeSquareBlackboard.padicValInt_pow (by decide : (31 : ℤ) ≠ 0),
    v,mul_one]

/-- The row carrier has exactly the full depth of the only colliding gap.
The column carrier, both determinants, and every root except the shared
pivot are units. The pivot itself is the exact integer $31^s$. -/
theorem pivot_depth_obstruction {s : ℕ} (hs : 0 < s) :
    ∃ g : Grid R,
      (∀ i j, g i j^3 = (pivotValues ((31 : ℤ)^s) i j : R)) ∧
      g 2 2 = (31 : R)^s ∧
      (∀ i j, (i,j) ≠ (2,2) → IsUnit (g i j)) ∧
      (fun j => red (g 1 j) / red (g 0 j)) = (![1,5,25] : Fin 3 → ZMod 31) ∧
      IsUnit (Matrix.of g).det ∧ IsUnit (minor g) ∧
      (secantAt g 0).valuation = s ∧
      IsUnit (secantAt (SixGaps.transpose g) 0) ∧
      (rootProduct g).valuation = s ∧
      padicValInt 31 (SixGapSharpness.gapProduct (pivotValues ((31 : ℤ)^s))) = s := by
  let q : ℤ := 31^s
  have qzero : (q : ZMod 31) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 31).mpr (dvd_pow (dvd_refl 31) hs.ne')
  have qp : (q : R) = (31 : R)^s := by simp [q]
  have reduce (i j : Fin 3) : (pivotValues q i j : ZMod 31) = pivotValues 0 i j := by
    fin_cases i <;> fin_cases j <;> simp [pivotValues,rowBase,colBase,qzero,Matrix.cons_val_two] <;> decide +kernel
  have seed_cube : ∀ i j, (pivotSeed i j : ZMod 31)^3 = pivotValues 0 i j := by decide +kernel
  have seed_unit : ∀ i j, (i,j) ≠ (2,2) → (pivotSeed i j : ZMod 31) ≠ 0 := by decide +kernel
  have lift (i j : Fin 3) : ∃ t : R, t^3 = (pivotValues q i j : R) ∧
      red t = (pivotSeed i j : ZMod 31) ∧ ((i,j) = (2,2) → t = (q : R)) := by
    by_cases h : (i,j) = (2,2)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      refine ⟨(q:R),?_,?_,fun _ => rfl⟩
      · simp [pivotValues,rowBase,colBase,Matrix.cons_val_two]
      · rw [map_intCast,qzero]
        decide
    · obtain ⟨t,ct,rt⟩ := RowPrimePatternControl.root_near
        (u := pivotValues q i j) (A := pivotSeed i j) (p := 31)
        (by push_cast; exact mul_ne_zero (by decide) (pow_ne_zero 2 (seed_unit i j h)))
        (by push_cast; rw [reduce,seed_cube,sub_self])
      exact ⟨t,ct,rt,fun e => (h e).elim⟩
  choose g cubes residues pivot using lift
  let f : Grid (ZMod 31) := fun i j => (pivotSeed i j : ZMod 31)
  have frow (i : Fin 3) : red (lineProduct g i) = lineProduct f i := by
    simp only [lineProduct,map_mul,residues,f]
  have base0 : lineProduct f 0 = 1 := by decide
  have base1 : lineProduct f 1 = 1 := by decide
  have base2 : lineProduct f 2 = 0 := by decide
  have pivotEq : g 2 2 = (31 : R)^s := (pivot 2 2 rfl).trans qp
  have detUnit : IsUnit (Matrix.of g).det := by
    apply unit_of_red
    have hd : (Matrix.of f).det ≠ 0 := by decide +kernel
    simpa only [Matrix.det_fin_three,Matrix.of_apply,map_add,map_sub,map_mul,residues,f] using hd
  have minorUnit : IsUnit (minor g) := by
    apply unit_of_red
    have hm : minor f ≠ 0 := by decide +kernel
    simpa only [minor,m,map_add,map_sub,map_mul,residues,f] using hm
  have opposite : IsUnit (secantAt (SixGaps.transpose g) 0) := by
    apply unit_of_red
    have h : secantAt (SixGaps.transpose f) 0 ≠ 0 := by decide +kernel
    simpa only [secantAt,lineProduct,SixGaps.transpose,map_sub,map_mul,map_pow,residues,f] using h
  let z : R := q
  let T := z^3
  let A := T-3*z-30
  let B := T-2*z-30
  let C := T-5*z-30
  let D := T-5*z-16
  let a := lineProduct g 0
  let b := lineProduct g 1
  let c := lineProduct g 2
  let W := b^2 + b*a + a^2
  let L := B^2+B*A+A^2+(C+D-2*T)*(B+A)+(C-T)*(D-T)
  let U := (T-A)*L - (c-a)*W
  have cubeA : a^3 = A*(A+C-T)*(A+D-T) := by
    simp only [a,lineProduct,mul_pow,cubes,pivotValues,rowBase,colBase,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,A,C,D,T,z]
    push_cast
    ring
  have cubeB : b^3 = B*(B+C-T)*(B+D-T) := by
    simp only [b,lineProduct,mul_pow,cubes,pivotValues,rowBase,colBase,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,B,C,D,T,z]
    push_cast
    ring
  have step : W*(b-a) = z*L := by
    calc
      W*(b-a) = b^3-a^3 := by dsimp only [W]; ring
      _ = z*L := by rw [cubeA,cubeB]; dsimp only [L,A,B]; ring
  have sec : secantAt g 0 = (T-A)*(b-a)-z*(c-a) := by
    change (g 2 0^3 - g 0 0^3)*(b-a) - (g 1 0^3-g 0 0^3)*(c-a) = _
    simp only [cubes, pivotValues,rowBase,colBase,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,T,A,z]
    push_cast
    ring
  have fact : W * secantAt g 0 = z*U := by
    rw [sec]
    calc
      _ = (T-A)*(W*(b-a))-z*((c-a)*W) := by ring
      _ = _ := by rw [step]; dsimp only [U]; ring
  have rz : red z = 0 := by simp only [z,map_intCast,qzero]
  have wred : red W = 3 := by
    simp only [W,a,b,map_add,map_mul,map_pow,frow,base0,base1]
    decide
  have ured : red U = 15 := by
    simp only [U,L,A,B,C,D,T,W,a,b,c,map_add,map_sub,map_mul,map_pow,map_ofNat,
      frow,base0,base1,base2,rz]
    decide
  have wu := unit_of_red (by rw [wred]; decide)
  have uu := unit_of_red (by rw [ured]; decide)
  have z0 : z ≠ 0 := by change (q:R) ≠ 0; rw [qp]; exact pow_ne_zero _ (by norm_num)
  have vz : z.valuation = s := by
    change (q:R).valuation = s
    have v31 : (31 : R).valuation = 1 := PadicInt.valuation_p (p := 31)
    rw [qp,PadicInt.valuation_pow,v31,mul_one]
  have jn : secantAt g 0 ≠ 0 := by
    intro e
    rw [e,mul_zero] at fact
    exact (mul_ne_zero z0 uu.ne_zero) fact.symm
  have val := congrArg PadicInt.valuation fact
  rw [PadicInt.valuation_mul wu.ne_zero jn,PadicInt.valuation_mul z0 uu.ne_zero,
    valuation_of_unit wu,valuation_of_unit uu,vz,zero_add,add_zero] at val
  have unitCell (i j : Fin 3) (h : (i,j) ≠ (2,2)) : IsUnit (g i j) :=
    unit_of_red (by rw [residues]; exact seed_unit i j h)
  have u01 : IsUnit (lineProduct g 0 * lineProduct g 1) :=
    (unit_of_red (by rw [frow,base0]; decide)).mul (unit_of_red (by rw [frow,base1]; decide))
  have u2 : IsUnit (g 2 0*g 2 1) :=
    (unitCell 2 0 (by decide)).mul (unitCell 2 1 (by decide))
  have productDepth : (rootProduct g).valuation = s := by
    change ((lineProduct g 0 * lineProduct g 1) * ((g 2 0*g 2 1)*g 2 2)).valuation = s
    have corner : g 2 2 = z := pivot 2 2 rfl
    rw [corner,PadicInt.valuation_mul u01.ne_zero (mul_ne_zero u2.ne_zero z0),
      PadicInt.valuation_mul u2.ne_zero z0, valuation_of_unit u01, valuation_of_unit u2, vz]
    simp
  refine ⟨g,cubes,pivotEq,unitCell,?_,detUnit,minorUnit,val,opposite,productDepth,gap_depth hs⟩
  funext j
  rw [residues,residues]
  have seed_ratios : ∀ j : Fin 3, (pivotSeed 1 j : ZMod 31) / (pivotSeed 0 j : ZMod 31) =
      (![1,5,25] : Fin 3 → ZMod 31) j := by decide +kernel
  exact seed_ratios j

#print axioms pivot_depth_obstruction

end OMA.SemiMagicCubes.WholeSquareAdaptiveHeight
