import WholeSquareInertDoubleLineSharp
import WholeSquareBiaxialDescent

/-! A local test of primewise allocation to root steps and transverse denominators. -/
namespace OMA.SemiMagicCubes.WholeSquareDoubleLineBudgetControl

open ResearchClaims WholeSquareMixedMinor WholeSquareBiaxialDescent
open WholeSquareInertNonunitControl (gapProduct)
open WholeSquareInertDoubleLineSharp (values sharp_example)
open scoped BigOperators

local instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
local notation "R" => ℤ_[5]
local notation "red" => PadicInt.toZMod

noncomputable section

def verticalSteps (g : Grid R) : R :=
  ∏ i : Fin 3, ∏ j : Fin 3, (g (indexPair i).2 j - g (indexPair i).1 j)

def rootSteps (g : Grid R) : R := verticalSteps g * verticalSteps (SixGaps.transpose g)

def leftGap (g : Grid R) (i : Fin 3) : R :=
  g (indexPair i).2 0^3-g (indexPair i).1 0^3

def rightGap (g : Grid R) (i : Fin 3) : R :=
  g 0 (indexPair i).2^3-g 0 (indexPair i).1^3

def axisGap (g : Grid R) : Axis → R := Sum.elim (leftGap g) (rightGap g)

/-- Exponent of the common 5-adic denominator of the marked normalized roots.
The full cubical part of the gap is divided out. -/
def denominatorDepth (g : Grid R) (a : Axis) : ℕ :=
  (Finset.univ.filter fun ij : Fin 3 × Fin 3 => onStrip a ij.1 ij.2).sup fun ij =>
    (axisGap g a).valuation / 3 - (g ij.1 ij.2).valuation

def localCofactorDepth (g : Grid R) : ℕ :=
  ((gapProduct (Matrix.of fun i j => g i j^3)).valuation -
    (minor g).valuation) - (Matrix.of g).det.valuation

private theorem finite_inj : Function.Injective (fun x : ZMod 5 => x^3) := by decide

private theorem red5 : red (5:R)=0 := by rw [map_ofNat]; decide

private theorem unit_zero {x : R} (h : red x ≠ 0) : x ≠ 0 ∧ x.valuation=0 := by
  have x0 : x ≠ 0 := fun e => h (by rw [e,map_zero])
  refine ⟨x0,?_⟩
  by_contra v
  have d := (PadicInt.mem_span_pow_iff_le_valuation x x0 1).2 (by omega)
  rw [pow_one,Ideal.mem_span_singleton] at d
  obtain ⟨q,hq⟩ := d
  exact h (by rw [hq,map_mul,map_natCast,ZMod.natCast_self,zero_mul])

private theorem exact_factor {x : R} (s : ℕ) (h : red x ≠ 0) :
    (5^s*x : R) ≠ 0 ∧ (5^s*x : R).valuation=s := by
  obtain ⟨x0,v⟩ := unit_zero h
  refine ⟨mul_ne_zero (pow_ne_zero _ (by norm_num)) x0,?_⟩
  have e := PadicInt.valuation_p_pow_mul s x x0
  change (5^s*x : R).valuation=s+x.valuation at e
  rwa [v,add_zero] at e

private theorem divide {x : R} {s : ℕ} (h : x ≠ 0 ∧ x.valuation = s) :
    (5 : R)^s ∣ x :=
  Ideal.mem_span_singleton.mp ((PadicInt.mem_span_pow_iff_le_valuation x h.1 s).2 h.2.ge)

private theorem valuation_prod {ι : Type} (S : Finset ι) (f : ι → R)
    (nonzero : ∀ i ∈ S, f i ≠ 0) :
    (∏ i ∈ S, f i) ≠ 0 ∧ (∏ i ∈ S, f i).valuation = ∑ i ∈ S, (f i).valuation := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ind =>
    have i0 := nonzero i (Finset.mem_insert_self _ _)
    have h := ind (fun j hj => nonzero j (Finset.mem_insert_of_mem hj))
    rw [Finset.prod_insert hi, Finset.sum_insert hi, PadicInt.valuation_mul i0 h.1, h.2]
    exact ⟨mul_ne_zero i0 h.1,rfl⟩

private def pairs : Fin 3 → R := ![7,26,19]

private theorem model_measurements {s : ℕ} (hs : 0 < s) {g : Grid R}
    (cubes : ∀ i j, g i j^3 = values (((5:R)^s)^3) i j)
    (depths : ∀ i j : Fin 3, j ≠ 2 → g i j ≠ 0 ∧ (g i j).valuation = s) :
    (Matrix.of g).det ≠ 0 ∧ (Matrix.of g).det.valuation=2*s ∧
      rootSteps g ≠ 0 ∧ (rootSteps g).valuation=18*s ∧
      (∑ a : Axis, denominatorDepth g a) = 3*s := by
  let t := (5:R)^s
  have t0 : t ≠ 0 := pow_ne_zero _ (by norm_num)
  have ht : red t = 0 := by rw [map_pow, red5, zero_pow hs.ne']
  have xs (i : Fin 3) := divide (depths i 0 (by decide))
  have ys (i : Fin 3) := divide (depths i 1 (by decide))
  choose x hx using xs
  choose y hy using ys
  let z (i : Fin 3) := g i 2
  let X : Fin 3 → R := ![1,8,27]
  let Y : Fin 3 → R := ![2,9,28]
  let xr : Fin 3 → ZMod 5 := ![1,2,3]
  let yr : Fin 3 → ZMod 5 := ![3,4,2]
  have valuesX (i : Fin 3) : values (t^3) i 0 = X i * t^3 := by
    fin_cases i <;> simp [values,X]
  have valuesY (i : Fin 3) : values (t^3) i 1 = Y i * t^3 := by
    fin_cases i <;> simp [values,Y]
  have valuesZ (i : Fin 3) : values (t^3) i 2 = X i * t^3+1 := by
    fin_cases i <;> simp [values,X]
  have rx (i : Fin 3) : red (x i)=xr i := by
    have e := cubes i 0
    change g i 0 ^ 3 = values (t^3) i 0 at e
    rw [hx, mul_pow, valuesX, mul_comm (X i)] at e
    have eq := congrArg red (mul_left_cancel₀ (pow_ne_zero 3 t0) e)
    simp only [map_pow] at eq
    apply finite_inj
    change red (x i)^3 = (xr i)^3
    rw [eq]
    fin_cases i <;> simp [X,xr,map_ofNat] <;> decide
  have ry (i : Fin 3) : red (y i)=yr i := by
    have e := cubes i 1
    change g i 1 ^ 3 = values (t^3) i 1 at e
    rw [hy, mul_pow, valuesY, mul_comm (Y i)] at e
    have eq := congrArg red (mul_left_cancel₀ (pow_ne_zero 3 t0) e)
    simp only [map_pow] at eq
    apply finite_inj
    change red (y i)^3 = (yr i)^3
    rw [eq]
    fin_cases i <;> simp [Y,yr,map_ofNat] <;> decide
  have z3 (i : Fin 3) : z i ^ 3=X i*t^3+1 := (cubes i 2).trans (valuesZ i)
  have rz (i : Fin 3) : red (z i)=1 := by
    apply finite_inj
    simpa [ht] using congrArg red (z3 i)
  have vz (i : Fin 3) : (z i).valuation=0 :=
    (unit_zero (by rw [rz]; exact one_ne_zero)).2
  have hpairs (i : Fin 3) : red (pairs i) ≠ 0 := by
    fin_cases i <;> simp [pairs,map_ofNat] <;> decide
  have unit_gap (i : Fin 3) :
      z (indexPair i).2^3-z (indexPair i).1^3 = t^3*pairs i := by
    rw [z3,z3]
    fin_cases i <;> simp [pairs,X,indexPair] <;> ring
  have conv (i : Fin 3) : (t^3*pairs i).valuation = 3*s ∧ t^3*pairs i ≠ 0 := by
    rw [show t^3 = (5:R)^(3*s) by dsimp [t]; rw [← pow_mul,Nat.mul_comm]]
    exact ⟨(exact_factor _ (hpairs i)).2,(exact_factor _ (hpairs i)).1⟩
  have val_z_step (i : Fin 3) :
      z (indexPair i).2-z (indexPair i).1 ≠ 0 ∧
      (z (indexPair i).2-z (indexPair i).1).valuation=3*s := by
    let a := z (indexPair i).1
    let b := z (indexPair i).2
    let Q := b^2+b*a+a^2
    have uq : red Q ≠ 0 := by simp [Q,a,b,rz]; decide
    have e : (b-a)*Q = t^3*pairs i := by
      have h := unit_gap i
      change b^3-a^3 = _ at h
      dsimp [Q]
      linear_combination h
    have h0 : b-a ≠ 0 := fun h => (conv i).2 (by rw [← e,h,zero_mul])
    have ev := congrArg PadicInt.valuation e
    rw [PadicInt.valuation_mul h0 (unit_zero uq).1, (unit_zero uq).2, add_zero, (conv i).1] at ev
    exact ⟨h0,ev⟩
  have vrows (i j : Fin 3) :
      g (indexPair i).2 j-g (indexPair i).1 j ≠ 0 ∧
      (g (indexPair i).2 j-g (indexPair i).1 j).valuation = if j=2 then 3*s else s := by
    obtain rfl | rfl | rfl : j=0 ∨ j=1 ∨ j=2 := by omega
    · have hred : red (x (indexPair i).2-x (indexPair i).1) ≠ 0 := by
        rw [map_sub,rx,rx]
        fin_cases i <;> decide
      rw [hx,hx,←mul_sub,if_neg (by decide : (0:Fin 3) ≠ 2)]
      exact exact_factor s hred
    · have hred : red (y (indexPair i).2-y (indexPair i).1) ≠ 0 := by
        rw [map_sub,ry,ry]
        fin_cases i <;> decide
      rw [hy,hy,←mul_sub,if_neg (by decide : (1:Fin 3) ≠ 2)]
      exact exact_factor s hred
    · rw [if_pos (rfl : (2 : Fin 3) = 2)]
      exact val_z_step i
  have hx0 (i : Fin 3) : red (g i 0) = 0 := by rw [hx,map_mul,ht,zero_mul]
  have hy0 (i : Fin 3) : red (g i 1) = 0 := by rw [hy,map_mul,ht,zero_mul]
  have vcols_pair (i : Fin 3) :
      g i 1-g i 0 ≠ 0 ∧ (g i 1-g i 0).valuation = s := by
    have hred : red (y i-x i) ≠ 0 := by
      rw [map_sub,ry,rx]
      fin_cases i <;> decide
    rw [hy,hx,←mul_sub]
    exact exact_factor s hred
  have vcols_unit (i : Fin 3) (j : Fin 2) :
      g i 2-g i j.castSucc ≠ 0 ∧ (g i 2-g i j.castSucc).valuation = 0 := by
    apply unit_zero
    rw [map_sub,show red (g i 2)=1 from rz i]
    fin_cases j
    · change 1-red (g i 0) ≠ 0
      rw [hx0]
      decide
    · change 1-red (g i 1) ≠ 0
      rw [hy0]
      decide
  have vcols (i j : Fin 3) :
      g j (indexPair i).2-g j (indexPair i).1 ≠ 0 ∧
      (g j (indexPair i).2-g j (indexPair i).1).valuation = if i=0 then s else 0 := by
    obtain rfl | rfl | rfl : i=0 ∨ i=1 ∨ i=2 := by omega
    · exact vcols_pair j
    · exact vcols_unit j 0
    · exact vcols_unit j 1
  have axis (h : Grid R) (v : Fin 3 → Fin 3 → ℕ)
      (hp : ∀ i j, h (indexPair i).2 j-h (indexPair i).1 j ≠ 0 ∧
        (h (indexPair i).2 j-h (indexPair i).1 j).valuation=v i j) :
      verticalSteps h ≠ 0 ∧ (verticalSteps h).valuation=∑ i : Fin 3, ∑ j : Fin 3, v i j := by
    have col (i : Fin 3) := valuation_prod Finset.univ
      (fun j => h (indexPair i).2 j-h (indexPair i).1 j) (fun j _ => (hp i j).1)
    have all := valuation_prod Finset.univ
      (fun i => ∏ j : Fin 3, (h (indexPair i).2 j - h (indexPair i).1 j)) (fun i _ => (col i).1)
    exact ⟨all.1, by
      unfold verticalSteps
      rw [all.2]
      apply Finset.sum_congr rfl
      intro i _
      rw [(col i).2]
      exact Finset.sum_congr rfl (fun j _ => (hp i j).2)⟩
  have a := axis g (fun _ j => if j=2 then 3*s else s) vrows
  have b := axis (SixGaps.transpose g) (fun i _ => if i=0 then s else 0) vcols
  have stepval : (rootSteps g).valuation = 18*s := by
    rw [rootSteps,PadicInt.valuation_mul a.1 b.1,a.2,b.2]
    simp +decide [Fin.sum_univ_three]
    omega
  let A : Matrix (Fin 3) (Fin 3) R := Matrix.of fun i => ![x i,y i,z i]
  let f : Fin 3 → R := ![t,t,1]
  have eq : Matrix.of g = Matrix.of (fun i j => f j*A i j) := by
    ext i j
    fin_cases j
    · exact hx i
    · exact hy i
    · change z i=1*z i
      rw [one_mul]
  have fac : (Matrix.of g).det=t^2*A.det := by
    rw [eq,Matrix.det_mul_row]
    simp [f,Fin.prod_univ_three,pow_two]
  have uA : red A.det ≠ 0 := by
    simp only [A,Matrix.det_fin_three,Matrix.of_apply,map_add,map_sub,map_mul,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,
      Matrix.tail_cons,rx,ry,rz,xr,yr]
    decide
  have det : (Matrix.of g).det ≠ 0 ∧ (Matrix.of g).det.valuation=2*s := by
    rw [fac,show t^2=(5:R)^(2*s) by dsimp [t]; rw [←pow_mul,Nat.mul_comm]]
    exact exact_factor _ uA
  have vl (i : Fin 3) : (leftGap g i).valuation=3*s := by
    have e : leftGap g i=t^3*pairs i := by
      unfold leftGap
      rw [cubes,cubes,valuesX,valuesX]
      fin_cases i <;> simp [pairs,X,indexPair] <;> ring
    rw [e, (conv i).1]
  have vr (i : Fin 3) : (rightGap g i).valuation=if i=0 then 3*s else 0 := by
    obtain rfl | rfl | rfl : i=0 ∨ i=1 ∨ i=2 := by omega
    · have e : rightGap g 0=t^3 := by
        unfold rightGap
        rw [cubes,cubes]
        simp [indexPair,values]
        ring
      rw [e,show t^3=(5:R)^(3*s) by dsimp [t];rw [←pow_mul,Nat.mul_comm]]
      rw [if_pos (rfl : (0 : Fin 3) = 0)]
      simpa only [mul_one] using (exact_factor (3*s) (x := 1) (by simp)).2
    · apply (unit_zero ?_).2
      unfold rightGap
      rw [cubes,cubes]
      simp [indexPair,values]
    · apply (unit_zero ?_).2
      unfold rightGap
      rw [cubes,cubes]
      change red (t^3 + 1 - 2*t^3) ≠ 0
      simp only [map_sub,map_add,map_mul,map_one,map_pow,ht,zero_pow (by decide : 3 ≠ 0),
        mul_zero,zero_add,sub_zero]
      exact one_ne_zero
  have dl (i : Fin 3) : denominatorDepth g (.inl i) = s := by
    unfold denominatorDepth axisGap
    simp only [Sum.elim,vl,show 3*s/3=s by omega]
    apply le_antisymm
    · exact Finset.sup_le fun a _ => Nat.sub_le _ _
    · have mem : ((indexPair i).1, 2) ∈ (Finset.univ.filter fun ij : Fin 3 × Fin 3 =>
          onStrip (.inl i) ij.1 ij.2) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩
      have e := Finset.le_sup (f := fun a : Fin 3 × Fin 3 => s-(g a.1 a.2).valuation) mem
      simpa only [show (g (indexPair i).1 2).valuation=0 from vz _,Nat.sub_zero] using e
  have dr (i : Fin 3) : denominatorDepth g (.inr i) = 0 := by
    unfold denominatorDepth axisGap
    simp only [Sum.elim,vr]
    apply Nat.eq_zero_of_le_zero
    apply Finset.sup_le
    intro a ha
    by_cases h : i=0
    · subst i
      have m := (Finset.mem_filter.mp ha).2
      have j : a.2=0 ∨ a.2=1 := m
      have nz : a.2 ≠ 2 := by omega
      rw [if_pos rfl,(depths _ _ nz).2]
      omega
    · simp [h]
  refine ⟨det.1,det.2,mul_ne_zero a.1 b.1,stepval,?_⟩
  rw [Fintype.sum_sum_type]
  simp +decide [dl,dr]

/-- This countermodel is over the 5-adic integers. The valuations of the
mixed and root determinants are both 2s and the stripped loss is 8s. -/
theorem local_allocation_control {s : ℕ} (hs : 0 < s) :
    let t := (5 : R)^s
    ∃ g : Grid R, (∀ i j, g i j^3 = values (t^3) i j) ∧
      (∀ i j : Fin 3, j ≠ 2 → g i j ≠ 0 ∧ (g i j).valuation = s) ∧
      (∀ i, IsUnit (g i 2)) ∧ localCofactorDepth g = 8*s ∧
      rootSteps g ≠ 0 ∧ (rootSteps g).valuation = 18*s ∧
      (∑ a : Axis, denominatorDepth g a) = 3*s := by
  obtain ⟨g,cubes,depths,units,gap,minor0,mv⟩ := sharp_example hs
  obtain ⟨d0,dv,r0,rv,den⟩ := model_measurements hs cubes depths
  refine ⟨g,cubes,depths,units,?_,r0,rv,den⟩
  have mat : Matrix.of (fun i j => g i j^3) = values (((5:R)^s)^3) := by
    ext i j
    exact cubes i j
  unfold localCofactorDepth
  rw [mat,gap,mv,dv]
  omega

theorem no_local_payment {s : ℕ} (hs : 0 < s) :
    ∃ g : Grid R, (∀ i j, g i j^3 = values (((5:R)^s)^3) i j) ∧
      (∀ k : ℕ, 5 ≤ k → ¬ (5:R)^(k*localCofactorDepth g) ∣ rootSteps g ^ 2) ∧
      2*(∑ a : Axis, denominatorDepth g a) < localCofactorDepth g := by
  obtain ⟨g,cubes,_,_,co,r0,rv,den⟩ := local_allocation_control hs
  refine ⟨g,cubes,?_,by rw [den,co]; omega⟩
  intro k hk dv
  have sq0 := pow_ne_zero 2 r0
  have too := (PadicInt.mem_span_pow_iff_le_valuation _ sq0 _).1 (Ideal.mem_span_singleton.mpr dv)
  rw [pow_two, PadicInt.valuation_mul r0 r0,rv,co] at too
  nlinarith only [too,Nat.mul_le_mul_right (8*s) hk,hs]

#print axioms local_allocation_control
#print axioms no_local_payment


private theorem isUnit_of_red {x : R} (h : red x ≠ 0) : IsUnit x := by
  by_contra hn
  obtain ⟨y, hy⟩ := (PadicInt.norm_lt_one_iff_dvd x).mp (PadicInt.not_isUnit_iff.mp hn)
  exact h (by rw [hy, map_mul, map_natCast, ZMod.natCast_self, zero_mul])

private theorem perturb_cube {r L : R} (hr : red r ≠ 0) (hL : red L = 0) (a : R) :
    ∃ b : R, (r + L*b)^3 = r^3 + L*a := by
  have h3 : red (3 : R) ≠ 0 := by rw [map_ofNat]; decide
  have un : IsUnit (3*r^2) := isUnit_of_red (by rw [map_mul,map_pow]; exact mul_ne_zero h3 (pow_ne_zero _ hr))
  have pL : ((5 : ℕ) : R) ∣ L := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod]
    exact hL
  obtain ⟨x, hx⟩ := SixGapSharpness.hensel_cube (a := r) (u := r^3+L*a) (by
    rw [PadicInt.isUnit_iff.mp un, one_pow, PadicInt.norm_lt_one_iff_dvd,
      show r^3-(r^3+L*a) = -(L*a) by ring, dvd_neg]
    exact dvd_mul_of_dvd_left pL a)
  have he : red x = red r := by
    apply finite_inj
    change red x ^ 3 = red r ^ 3
    simpa [hL] using congrArg red hx
  have uq : IsUnit (x^2+x*r+r^2) := by
    apply isUnit_of_red
    rw [map_add,map_add,map_mul,map_pow,map_pow,he,
      show red r ^ 2 + red r * red r + red r ^ 2 = 3 * red r ^ 2 by ring]
    exact mul_ne_zero (by decide) (pow_ne_zero _ hr)
  have e : (x-r)*(x^2+x*r+r^2) = L*a := by linear_combination hx
  have d : L ∣ x-r := by
    rw [← uq.dvd_mul_right, e]
    exact dvd_mul_right L a
  obtain ⟨b,hb⟩ := d
  exact ⟨b, (show r+L*b=x by linear_combination -hb) ▸ hx⟩

/-- Two rows have nonunit depth one, and the third row has unbounded depth. -/
def skewValues (u : R) (i j : Fin 3) : R :=
  (![5^3,10^3,u^3] : Fin 3 → R) i + (![0,u^3,1] : Fin 3 → R) j

/-- The three transverse outside points can retain a fixed denominator depth
even when the double-line contribution after determinant stripping is unbounded. -/
theorem transverse_allocation_control {n : ℕ} (hn : 0 < n) :
    let u := (5 : R)^(n+1)
    ∃ g : Grid R, (∀ i j, g i j^3 = skewValues u i j) ∧
      (∀ i j, red (g i j) = 0 ↔ j ≠ 2) ∧
      localCofactorDepth g = n+8 ∧
      (∀ i : Fin 3, denominatorDepth g (.inl i) = 1) := by
  let v : R := 5^n
  let u : R := 5*v
  let L : R := v^3
  have vu : u = (5:R)^(n+1) := by rw [pow_succ]; exact mul_comm _ _
  have hv : red v = 0 := by rw [map_pow, red5, zero_pow hn.ne']
  have hu : red u = 0 := by rw [map_mul, red5, zero_mul]
  have hL : red L = 0 := by rw [map_pow,hv,zero_pow (by decide : 3 ≠ 0)]
  have h₅ : red ((5:R)^3) = 0 := by rw [map_pow,red5]; decide
  have h1 : red (1 : R) ≠ 0 := by simp
  have h2 : red (2 : R) ≠ 0 := by rw [map_ofNat]; decide
  obtain ⟨a,ha⟩ := perturb_cube h1 hL 1
  obtain ⟨b,hb⟩ := perturb_cube h2 hL 1
  rw [mul_one] at ha hb
  obtain ⟨ρ,hρ⟩ := SixGapSharpness.cube_of_mod_p (p := 5) (u := 2) (a := 3)
    (by decide) (by decide)
  have ρ3 : ρ^3 = (2:R) := by simpa using hρ
  have rρ : red ρ = (3 : ZMod 5) := by
    apply finite_inj
    change red ρ ^ 3 = (3 : ZMod 5)^3
    rw [← map_pow,ρ3,map_ofNat]
    decide
  let x : Fin 3 → R := ![1,2,v]
  let w : Fin 3 → R := ![v^2*a,v^2*b,ρ-1]
  have qr (i : Fin 3) := perturb_cube h1 h₅ ((x i)^3)
  choose q hq using qr
  let z (i : Fin 3) := 1+(5:R)^3*q i
  let y (i : Fin 3) := 5*x i+u*w i
  let g (i j : Fin 3) : R := ![5*x i,y i,z i] j
  have rz (i : Fin 3) : red (z i) = 1 := by simp [z,h₅]
  have rx (i : Fin 3) : red (x i) = (![1,2,0] : Fin 3 → ZMod 5) i := by
    fin_cases i <;> simp [x,hv,map_ofNat]
  have rw' (i : Fin 3) : red (w i) = (![0,0,2] : Fin 3 → ZMod 5) i := by
    fin_cases i <;> simp [w,hv,rρ] <;> decide
  have base (i : Fin 3) :
      (![5^3,10^3,u^3] : Fin 3 → R) i = (5*x i)^3 := by
    fin_cases i <;> simp [x,u] <;> ring
  have uz : u^3 = (5:R)^3*L := by dsimp [u,L]; ring
  have ys (i : Fin 3) : y i ^ 3 = (5*x i)^3+u^3 := by
    fin_cases i
    · change (5*1+u*(v^2*a))^3 = (5*1)^3+u^3
      rw [show (5*1+u*(v^2*a)) = 5*(1+L*a) by dsimp [u,L]; ring, mul_pow, ha, uz]
      ring
    · change (5*2+u*(v^2*b))^3 = (5*2)^3+u^3
      rw [show (5*2+u*(v^2*b)) = 5*(2+L*b) by dsimp [u,L]; ring, mul_pow, hb, uz]
      ring
    · change (5*v+u*(ρ-1))^3 = (5*v)^3+u^3
      rw [show 5*v+u*(ρ-1) = u*ρ by change u+u*(ρ-1) = _; ring, mul_pow,ρ3]
      change u^3*2 = u^3+u^3
      ring
  have cube (i j : Fin 3) : g i j^3 = skewValues u i j := by
    unfold skewValues
    rw [base]
    fin_cases j
    · change (5*x i)^3 = (5*x i)^3+0
      rw [add_zero]
    · exact ys i
    · change (1+(5:R)^3*q i)^3=(5*x i)^3+1
      rw [hq]
      ring
  have mask (i j : Fin 3) : red (g i j) = 0 ↔ j ≠ 2 := by
    fin_cases j <;> simp +decide [g,y,rz,red5,hu]
  have vd (i : Fin 3) : (leftGap g i).valuation = 3 := by
    have e : leftGap g i = (5:R)^3*(x (indexPair i).2^3-x (indexPair i).1^3) := by
      unfold leftGap
      change (5*x (indexPair i).2)^3-(5*x (indexPair i).1)^3=_
      ring
    rw [e]
    apply (exact_factor 3 ?_).2
    rw [map_sub,map_pow,map_pow,rx,rx]
    fin_cases i <;> decide
  have den (i : Fin 3) : denominatorDepth g (.inl i) = 1 := by
    unfold denominatorDepth axisGap
    simp only [Sum.elim, vd, show 3/3=1 by decide]
    apply le_antisymm (Finset.sup_le fun a _ => Nat.sub_le _ _)
    have mem : ((indexPair i).1, 2) ∈ (Finset.univ.filter fun ij : Fin 3 × Fin 3 =>
        onStrip (.inl i) ij.1 ij.2) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩
    have e := Finset.le_sup (f := fun a : Fin 3 × Fin 3 => 1-(g a.1 a.2).valuation) mem
    have z0 : (g (indexPair i).1 2).valuation = 0 := (unit_zero (by
      change red (z (indexPair i).1) ≠ 0
      rw [rz]
      exact one_ne_zero)).2
    simpa only [z0,Nat.sub_zero] using e
  have vp : ((5:R)*u) = (5:R)^(n+2) := by
    rw [show n+2=(n+1)+1 by omega, pow_succ, ← vu, mul_comm]
  let N : Matrix (Fin 3) (Fin 3) R := Matrix.of fun i => ![x i,w i,z i]
  have de : (Matrix.of g).det = (5*u)*N.det := by
    simp [Matrix.det_fin_three,g,y,N]
    ring
  have rd : red N.det ≠ 0 := by
    simp only [N,Matrix.det_fin_three,Matrix.of_apply,map_add,map_sub,map_mul,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,
      Matrix.tail_cons,rx,rw',rz]
    decide
  have det : (Matrix.of g).det.valuation = n+2 := by
    rw [de,vp]
    exact (exact_factor _ rd).2
  let b (i : Fin 3) := (5:R)^2*q i-x i-v*w i
  let k := (w 0-w 1)*(b 1-b 2)-(b 0-b 1)*(w 1-w 2)
  have km : minor g = (5*u)*k := by
    simp [minor,m,g,y,z,k,b,
      show (0 : Fin 2).castSucc = 0 from rfl, show (1 : Fin 2).castSucc = 1 from rfl,
      show (0 : Fin 2).succ = 1 from rfl, show (1 : Fin 2).succ = 2 from rfl]
    dsimp [u]
    ring
  have rb (i : Fin 3) : red (b i) = -red (x i) := by simp [b,red5,hv]
  have rk : red k ≠ 0 := by
    simp only [k,map_sub,map_mul,rb,rx,rw']
    decide
  have kv : (minor g).valuation = n+2 := by rw [km,vp]; exact (exact_factor _ rk).2
  have gv : gapProduct (Matrix.of fun i j => g i j^3) =
      (5:R)^(9+3*(n+1))*(7*(L-1)*(L-8)*(1-u^3)) := by
    simp only [gapProduct, Matrix.of_apply, cube, skewValues, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [pow_add, show 3*(n+1)=(n+1)*3 by omega, pow_mul, ← vu, uz]
    ring
  have un : red (7*(L-1)*(L-8)*(1-u^3)) ≠ 0 := by
    simp only [map_mul,map_sub,map_pow,map_one,map_ofNat,hL,hu]
    decide
  have dv : (gapProduct (Matrix.of fun i j => g i j^3)).valuation = 9+3*(n+1) := by
    rw [gv]
    exact (exact_factor _ un).2
  refine ⟨g, ?_, mask, ?_, den⟩
  · rw [← vu]
    exact cube
  · unfold localCofactorDepth
    rw [dv, kv, det]
    omega

/-- No fixed multiple of the transverse denominator depth bounds the
determinant-stripped loss throughout this family over the 5-adic integers. -/
theorem no_transverse_payment (k : ℕ) :
    ∃ g : Grid R, (∀ i j, red (g i j) = 0 ↔ j ≠ 2) ∧
      (∀ i j, g i j^3 + g 0 0^3 = g i 0^3 + g 0 j^3) ∧
      k*(∑ i : Fin 3, denominatorDepth g (.inl i)) < localCofactorDepth g := by
  obtain ⟨g, cube, mask, r, h⟩ := transverse_allocation_control (n := 3*k+1) (by omega)
  refine ⟨g, mask, ?_, ?_⟩
  · intro i j
    simp only [cube,skewValues]
    ring
  · simp [h,r]
    omega

#print axioms transverse_allocation_control
#print axioms no_transverse_payment

end

end OMA.SemiMagicCubes.WholeSquareDoubleLineBudgetControl
