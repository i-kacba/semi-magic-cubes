import WholeSquareBiaxialLinearIndex
import WholeSquareCofactorStepPhase
import WholeSquareAllSplitLocal

/-! Full split local grids retain depth after any single omission. -/
namespace OMA.SemiMagicCubes.WholeSquareOmittedGapLocal

open ResearchClaims WholeSquareMixedMinor
open WholeSquareCofactorStepPhase (phase)
open WholeSquareBiaxialLinearIndex (lift_phase_grid)
open SixGaps (transpose)
open scoped BigOperators

def step {R : Type} [Ring R] (f : Grid R) (i j : Fin 3) : R :=
  f (indexPair i).2 j-f (indexPair i).1 j

noncomputable def depth {p : ℕ} [Fact p.Prime] (f : Grid ℤ_[p]) : ℕ :=
  (∑ i, (step f i 0).valuation)+∑ i, (step (transpose f) i 0).valuation

noncomputable def localWeight {p : ℕ} [Fact p.Prime] (g : Grid ℤ_[p]) : ℤ_[p] :=
  (minor g*(Matrix.of g).det)^2*
    ((∏ i, ∏ j, step g i j)*(∏ i, ∏ j, step (transpose g) i j))

private theorem product_val {p : ℕ} [Fact p.Prime] {ι : Type*}
    (s : Finset ι) (f : ι → ℤ_[p]) (fn : ∀ i∈s, f i≠0) :
    (∏ i ∈ s, f i)≠0 ∧ (∏ i ∈ s, f i).valuation=∑ i ∈ s, (f i).valuation := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s an ih =>
    have a0 := fn a (Finset.mem_insert_self _ _)
    obtain ⟨nz,v⟩ := ih (fun i pi => fn i (Finset.mem_insert_of_mem pi))
    rw [Finset.prod_insert an,Finset.sum_insert an,PadicInt.valuation_mul a0 nz,v]
    exact ⟨mul_ne_zero a0 nz,rfl⟩

private theorem red_val {p : ℕ} [Fact p.Prime] {x : ℤ_[p]} (u : PadicInt.toZMod x≠0) :
    x≠0 ∧ x.valuation=0 := by
  have nz : x≠0 := by rintro rfl; exact u (map_zero _)
  refine ⟨nz,?_⟩
  by_contra h
  have eq := (PadicInt.mem_span_pow_iff_le_valuation x nz 1).2 (by omega)
  rw [pow_one,←PadicInt.maximalIdeal_eq_span_p,←PadicInt.ker_toZMod,RingHom.mem_ker] at eq
  exact u eq

private theorem phase_data {F : Type} [Field F] {w : F} (cube : w^3=1) (wn : w≠1) :
    (∀ i j, (phase w i j)^3=1) ∧
      (∀ i j, j≠0 → step (phase w) i j≠0) ∧
      (Matrix.of (phase w)).det=3*w*(w-1) ∧ minor (phase w)=3*w*(w-1) := by
  have w0 : w≠0 := by rintro rfl; norm_num at cube
  have w2 : w^2≠1 := by
    intro h
    rw [pow_succ,h,one_mul] at cube
    exact wn cube
  have w21 : w^2≠w := fun h => wn (by
    apply mul_right_cancel₀ w0
    simpa [pow_two] using h)
  have w4 : w^2*w^2=w := by
    rw [←pow_add,show (2:ℕ)+2=4 by decide,pow_succ,cube,one_mul]
  have c2 : (w^2)^3=1 := by rw [←pow_mul,show (2:ℕ)*3=3*2 by decide,pow_mul,cube,one_pow]
  refine ⟨?_,?_,?_,?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [phase,cube,c2]
  · intro i j j0
    fin_cases i <;> fin_cases j <;> simp_all [step,phase,indexPair,sub_ne_zero,Ne.symm w21]
  · simp [Matrix.det_fin_three,phase,w4]
    ring
  · simp [minor,m,phase]
    linear_combination -w*cube

private theorem axis_steps {p : ℕ} [Fact p.Prime] {g f : Grid ℤ_[p]} {w : ZMod p}
    (c3 : (3:ZMod p)≠0) (hc : w^3=1) (wn : w≠1)
    (res : ∀ i j, PadicInt.toZMod (g i j)=phase w i j)
    (gaps : ∀ i j, g (indexPair i).2 j^3-g (indexPair i).1 j^3=step f i 0)
    (nz : ∀ i, step f i 0≠0) :
    (∏ i, ∏ j, step g i j)≠0 ∧
      (∏ i, ∏ j, step g i j).valuation=∑ i, (step f i 0).valuation := by
  have edge (i j : Fin 3) : step g i j≠0 ∧ (step g i j).valuation=
      if j=0 then (step f i 0).valuation else 0 := by
    by_cases j0 : j=0
    · subst j
      let a := g (indexPair i).1 0
      let b := g (indexPair i).2 0
      let u := b^2+b*a+a^2
      have zero (k : Fin 3) : phase w k 0=1 := by fin_cases k <;> rfl
      have ra : PadicInt.toZMod a=1 := (res _ _).trans (zero _)
      have rb : PadicInt.toZMod b=1 := (res _ _).trans (zero _)
      have ru : PadicInt.toZMod u≠0 := by
        have e : PadicInt.toZMod u=(3:ZMod p) := by simp [u,ra,rb]; ring
        rwa [e]
      have e : step g i 0*u=step f i 0 := by
        change (b-a)*u=step f i 0
        have h := gaps i 0
        change b^3-a^3=step f i 0 at h
        dsimp only [u]
        linear_combination h
      have nz : step g i 0≠0 := fun h => nz i (by rw [←e,h,zero_mul])
      have v := congrArg PadicInt.valuation e
      rw [PadicInt.valuation_mul nz (red_val ru).1,(red_val ru).2,add_zero] at v
      exact ⟨nz,by simpa using v⟩
    · have r : PadicInt.toZMod (step g i j)≠0 := by
        simpa only [step,map_sub,res] using (phase_data hc wn).2.1 i j j0
      exact ⟨(red_val r).1,by simpa only [if_neg j0] using (red_val r).2⟩
  have line (i : Fin 3) : (∏ j, step g i j)≠0 ∧
      (∏ j, step g i j).valuation=(step f i 0).valuation := by
    obtain ⟨nz,v⟩ := product_val Finset.univ (step g i) (fun j _ => (edge i j).1)
    exact ⟨nz,by simp [v,fun j => (edge i j).2]⟩
  obtain ⟨n,v⟩ := product_val Finset.univ (fun i => ∏ j,step g i j) (fun i _ => (line i).1)
  exact ⟨n,by simpa only [fun i => (line i).2] using v⟩

/-- Every additive value table that is one modulo a split prime has a full
local lift where the weight has exactly the sum of the six gap depths.
Each of the six depths may occur in the same table with different sizes. -/
theorem full_weight_depth {p : ℕ} [hp : Fact p.Prime] (split : p%3=1)
    (A : Grid ℤ) (add : ∀ i j, A i j+A 0 0=A i 0+A 0 j)
    (unit : ∀ i j, (A i j:ZMod p)=1)
    (nz : ∀ r, step A r 0≠0 ∧ step (transpose A) r 0≠0) :
    let f : Grid ℤ_[p] := fun i j => A i j
    ∃ g : Grid ℤ_[p], (∀ i j, g i j^3=f i j) ∧
      localWeight g≠0 ∧ (localWeight g).valuation=depth f := by
  let f : Grid ℤ_[p] := fun i j => A i j
  have c3 : (3:ZMod p)≠0 := by
    intro e
    have d : p∣3 := (ZMod.natCast_eq_zero_iff 3 p).mp e
    have q := (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three).mp d
    omega
  obtain ⟨w,hc,wn⟩ := WholeSquareAllSplitLocal.exists_phase split
  obtain ⟨g,data⟩ := lift_phase_grid c3 A (phase w) unit (phase_data hc wn).1
  have cubes (i j : Fin 3) : g i j^3=f i j := (data i j).1
  have res (i j : Fin 3) : PadicInt.toZMod (g i j)=phase w i j := (data i j).2
  have h (i j : Fin 3) : g (indexPair i).2 j^3-g (indexPair i).1 j^3=step f i 0 := by
    simp only [cubes,step,f]
    exact_mod_cast (show A (indexPair i).2 j-A (indexPair i).1 j=
        A (indexPair i).2 0-A (indexPair i).1 0 by
      linarith only [add (indexPair i).2 j,add (indexPair i).1 j])
  have ht (i j : Fin 3) : (transpose g) (indexPair i).2 j^3-(transpose g) (indexPair i).1 j^3=
      step (transpose f) i 0 := by
    simp only [transpose,cubes,step,f]
    exact_mod_cast (show A j (indexPair i).2-A j (indexPair i).1=A 0 (indexPair i).2-A 0 (indexPair i).1 by
      linarith only [add j (indexPair i).2,add j (indexPair i).1])
  have rt (i j : Fin 3) : PadicInt.toZMod ((transpose g) i j)=phase w i j := by
    rw [show (transpose g) i j=g j i from rfl,res]
    fin_cases i <;> fin_cases j <;> rfl
  have a := axis_steps c3 hc wn res h (fun i => by
    change (A (indexPair i).2 0 : ℤ_[p])-(A (indexPair i).1 0 : ℤ_[p])≠0
    exact_mod_cast (show A (indexPair i).2 0-A (indexPair i).1 0≠0 from (nz i).1))
  have b := axis_steps c3 hc wn rt ht (fun i => by
    change (A 0 (indexPair i).2 : ℤ_[p])-(A 0 (indexPair i).1 : ℤ_[p])≠0
    exact_mod_cast (show A 0 (indexPair i).2-A 0 (indexPair i).1≠0 from (nz i).2))
  have un : (3:ZMod p)*w*(w-1)≠0 := mul_ne_zero (mul_ne_zero c3 (by
    intro z; rw [z,zero_pow (by decide : 3≠0)] at hc; exact zero_ne_one hc)) (sub_ne_zero.mpr wn)
  have du : PadicInt.toZMod (Matrix.of g).det≠0 := by
    have m : PadicInt.toZMod.mapMatrix (Matrix.of g)=Matrix.of (phase w) := by
      ext i j; exact res i j
    rw [RingHom.map_det,m,(phase_data hc wn).2.2.1]
    exact un
  have ku : PadicInt.toZMod (minor g)≠0 := by
    have h : minor (phase w)≠0 := by rw [(phase_data hc wn).2.2.2]; exact un
    simpa only [minor,m,map_sub,map_add,map_mul,res] using h
  obtain ⟨dn,dv⟩ := red_val du
  obtain ⟨kn,kv⟩ := red_val ku
  refine ⟨g,cubes,mul_ne_zero (pow_ne_zero _ (mul_ne_zero kn dn)) (mul_ne_zero a.1 b.1),?_⟩
  unfold localWeight depth
  rw [PadicInt.valuation_mul (pow_ne_zero _ (mul_ne_zero kn dn)) (mul_ne_zero a.1 b.1),
    PadicInt.valuation_pow,PadicInt.valuation_mul kn dn,dv,kv,
    PadicInt.valuation_mul a.1 b.1,a.2,b.2]
  simp [f]

theorem omitted_depth (total removed : ℕ) :
    2*(total-removed)-total=total-2*removed := by omega

#print axioms full_weight_depth
#print axioms omitted_depth

end OMA.SemiMagicCubes.WholeSquareOmittedGapLocal
