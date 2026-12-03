import WholeSquareCofactorStepBudget

/-! A cubic upper budget for a fixed center of the split phase pattern. -/
namespace OMA.SemiMagicCubes.WholeSquareCofactorStepPhase

open ResearchClaims
open scoped BigOperators

def phase {A : Type} [CommRing A] (w : A) : Grid A :=
  ![![1,1,1],![1,w,w^2],![1,w^2,w]]

def centerSum {A : Type} [CommRing A] (f : Grid A) :=
  (∑ i, ∑ j, f i j)-3*f 0 0

private theorem phase_cubes {A : Type} [CommRing A] {w : A} (hw : w^2+w+1=0) (i j : Fin 3) :
    phase w i j^3=1 := by
  have h : w^3=1 := by linear_combination (w-1)*hw
  have h₂ : (w^2)^3=1 := by
    rw [←pow_mul,show (2:ℕ)*3=3*2 by decide,pow_mul,h,one_pow]
  fin_cases i <;> fin_cases j <;> simp [phase,h,h₂]

private theorem linear_profile {A : Type} [CommRing A] {w : A} (hw : w^2+w+1=0)
    (a : A) (u v : Fin 3 → A) : centerSum (fun i j => phase w i j*(a+u i+v j))=0 := by
  simp [centerSum,phase,Fin.sum_univ_three]
  linear_combination (2*a+u 1+u 2+v 1+v 2)*hw

private theorem cell_linear {A : Type} [CommRing A] {w : A} (hw : w^2+w+1=0)
    (a x : A) (i j : Fin 3) (small : (x-phase w i j*a)^2=0) :
    (3*a^2)*x=phase w i j*((3*a^2)*a+(x^3-a^3)) := by
  let r := phase w i j
  let h := x-r*a
  have h2 : h^2=0 := small
  have r3 : r^3=1 := phase_cubes hw i j
  have hf : x=r*a+h := by dsimp [h]; ring
  have hc : x^3=a^3+3*r^2*a^2*h := by
    rw [hf]
    linear_combination (h+3*r*a)*h2+a^3*r3
  change (3*a^2)*x=r*((3*a^2)*a+(x^3-a^3))
  rw [hc,hf]
  linear_combination -3*a^2*h*r3

/-- The weighted sum of the linearizations leaves precisely the missing
anchored rectangle when all eight other anchor readings are present. -/
theorem ninth_defect {A : Type} [CommRing A] {w : A} (hw : w^2+w+1=0)
    {f : Grid A} (eight : ∀ i j, ¬ (i=2 ∧ j=2) → f i j^3+f 0 0^3=f i 0^3+f 0 j^3)
    (small : ∀ i j, (f i j-phase w i j*f 0 0)^2=0) :
    3*f 0 0^2*centerSum f = phase w 2 2*(f 2 2^3+f 0 0^3-f 2 0^3-f 0 2^3) := by
  let a := f 0 0
  let b := 3*a^2
  let d := f 2 2^3+a^3-f 2 0^3-f 0 2^3
  let u (i : Fin 3) := f i 0^3-a^3
  let v (j : Fin 3) := f 0 j^3-a^3
  let profile (i j : Fin 3) := phase w i j*(b*a+u i+v j)
  have e (i j : Fin 3) : b*f i j = profile i j+
      (if i=2 ∧ j=2 then phase w 2 2*d else 0) := by
    change (3*a^2)*f i j = _
    rw [cell_linear hw a (f i j) i j (small i j)]
    by_cases h : i=2 ∧ j=2
    · obtain ⟨rfl,rfl⟩ := h
      rw [if_pos ⟨rfl,rfl⟩]
      dsimp only [profile,u,v,d,b]
      ring
    · have h' := eight i j h
      rw [if_neg h]
      dsimp only [profile,u,v,b]
      change f i j^3+a^3=f i 0^3+f 0 j^3 at h'
      linear_combination phase w i j*h'
  change b*centerSum f=phase w 2 2*d
  calc
    _ = centerSum (fun i j => b*f i j) := by simp only [centerSum,Fin.sum_univ_three]; ring
    _ = centerSum profile+phase w 2 2*d := by
      simp (config := {decide := true}) [centerSum,Fin.sum_univ_three,e]
      ring
    _ = _ := by rw [show centerSum profile=0 from linear_profile hw _ _ _,zero_add]

/-- The first-order row and column profiles cancel in the full nine-cell sum. -/
theorem square_zero_cancellation {A : Type} [CommRing A] {w : A} (hw : w^2+w+1=0)
    {f : Grid A} (unit : IsUnit (3*f 0 0^2))
    (additive : ∀ i j, f i j^3+f 0 0^3=f i 0^3+f 0 j^3)
    (small : ∀ i j, (f i j-phase w i j*f 0 0)^2=0) : centerSum f=0 := by
  have h := ninth_defect hw (fun i j _ => additive i j) small
  have s : f 2 2^3+f 0 0^3-f 2 0^3-f 0 2^3=0 := by linear_combination additive 2 2
  rw [s,mul_zero] at h
  obtain ⟨u,hu⟩ := isUnit_iff_exists_inv.mp unit
  linear_combination u*h-centerSum f*hu

private theorem lift_phase {p s : ℕ} (hp : p.Prime) (h3 : p≠3) (sp : 0<s) {w : ℤ}
    (hw : (p:ℤ)^s∣w^2+w+1) :
    ∃ t : ℤ, t ≡ w [ZMOD (p:ℤ)^s] ∧ (p:ℤ)^(2*s)∣t^2+t+1 := by
  let q := (p:ℤ)^s
  let a := w^2+w+1
  let b := 2*w+1
  have au : (p:ℤ)∣a := (dvd_pow_self _ sp.ne').trans hw
  have bu : ¬ (p:ℤ)∣b := by
    intro d
    have d₂ : (p:ℤ)∣b^2 := by rw [pow_two]; exact d.mul_right _
    have t := dvd_sub (dvd_mul_of_dvd_right au 4) d₂
    have e : 4*a-b^2=3 := by dsimp [a,b]; ring
    rw [e] at t
    exact h3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (by exact_mod_cast t))
  obtain ⟨x,y,hxy⟩ := ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr bu).pow_left (m:=s)
  let t := w-y*a
  refine ⟨t,Int.modEq_iff_dvd.mpr ?_,?_⟩
  · change q∣w-t
    have e : w-t=y*a := by dsimp [t]; ring
    rw [e]
    exact dvd_mul_of_dvd_right hw _
  · have e : t^2+t+1=a*(q*x+y^2*a) := by
      dsimp [t,a,b,q] at hxy ⊢
      linear_combination -(w^2+w+1)*hxy
    rw [e,show (p:ℤ)^(2*s)=q*q by dsimp [q]; rw [←pow_add]; congr 1; omega]
    exact mul_dvd_mul hw (dvd_add (dvd_mul_right q x) (dvd_mul_of_dvd_right hw _))

private theorem phase_mod {q w t : ℤ} (h : t ≡ w [ZMOD q]) (i j : Fin 3) :
    phase t i j ≡ phase w i j [ZMOD q] := by
  fin_cases i <;> fin_cases j <;> simp [phase,h,h.pow 2]

/-- Full cube additivity and the split phase pattern yield a second
power in the centered sum, with no bound on the common depth. -/
theorem center_power {g : Grid ℤ} (hg : SortedRootGrid g) {p s : ℕ}
    (hp : p.Prime) (h3 : p≠3) (sp : 0<s) (up : ¬ (p:ℤ)∣g 0 0) {w : ℤ}
    (hω : (p:ℤ)^s∣w^2+w+1)
    (pattern : ∀ i j, (p:ℤ)^s∣g i j-phase w i j*g 0 0) :
    (p:ℤ)^(2*s)∣centerSum g := by
  obtain ⟨t,ht,hpoly⟩ := lift_phase hp h3 sp hω
  let N := p^(2*s)
  let f : Grid (ZMod N) := fun i j => g i j
  let z : ZMod N := t
  have cast_phase (i j : Fin 3) : ((phase (A:=ℤ) t i j:ℤ):ZMod N)=phase z i j := by
    fin_cases i <;> fin_cases j <;> simp [phase,z]
  have w3 : z^2+z+1=0 := by
    have d : (N:ℤ)∣t^2+t+1 := by exact_mod_cast hpoly
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mpr d
    simpa [z] using h
  have line (i j : Fin 3) : (f i j-phase z i j*f 0 0)^2=0 := by
    have e := dvd_add (pattern i j) ((phase_mod ht i j).dvd.mul_right (g 0 0))
    have d : (p:ℤ)^s∣g i j-phase t i j*g 0 0 := by
      rw [show g i j-phase t i j*g 0 0 = (g i j-phase w i j*g 0 0)+
        (phase w i j-phase t i j)*g 0 0 by ring]
      exact e
    have d₂ : (N:ℤ)∣(g i j-phase t i j*g 0 0)^2 := by
      dsimp only [N]
      rw [Nat.cast_pow,show (2*s:ℕ)=s*2 by omega,pow_mul]
      exact pow_dvd_pow_of_dvd d 2
    have e₂ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mpr d₂
    simpa only [f,Int.cast_pow,Int.cast_sub,Int.cast_mul,cast_phase] using e₂
  have p3 : ¬ (p:ℤ)∣3 := by
    intro d
    exact h3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (by exact_mod_cast d))
  have pr := Nat.prime_iff_prime_int.mp hp
  have bu : ¬ (p:ℤ)∣3*g 0 0^2 := pr.not_dvd_mul p3 (fun d => up (pr.dvd_of_dvd_pow d))
  have en : IsUnit (3*f 0 0^2) := by
    obtain ⟨a,b,e⟩ := (pr.coprime_iff_not_dvd.mpr bu).pow_left (m:=2*s)
    have h := congrArg (fun x : ℤ => (x:ZMod N)) e
    have zN : ((p:ℤ)^(2*s):ZMod N)=0 := by
      simpa only [N,Nat.cast_pow,Int.cast_pow,Int.cast_natCast] using ZMod.natCast_self N
    push_cast at h
    have zero : (p:ZMod N)^(2*s)=0 := by simpa only [Int.cast_pow,Int.cast_natCast] using zN
    rw [zero,mul_zero,zero_add] at h
    exact isUnit_iff_exists_inv.mpr ⟨b,by dsimp only [f]; simpa only [mul_comm] using h⟩
  have add (i j : Fin 3) : f i j^3+f 0 0^3=f i 0^3+f 0 j^3 := by
    simpa only [f,Int.cast_add,Int.cast_pow] using
      congrArg (fun x : ℤ => (x:ZMod N)) (hg.2.2.2.2 i j)
  have e := square_zero_cancellation w3 en add line
  have d : (N:ℤ)∣centerSum g := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp
    simpa only [centerSum,Int.cast_sub,Int.cast_sum,Int.cast_mul,Int.cast_ofNat,f] using e
  exact_mod_cast d

theorem center_bound {g : Grid ℤ} (hg : SortedRootGrid g) :
    0 < centerSum g ∧ centerSum g ≤ 9*g 2 2 := by
  have low (i j : Fin 3) : g 0 0≤g i j :=
    ((hg.2.2.1 0).monotone (by omega)).trans ((hg.2.2.2.1 j).monotone (by omega))
  have high (i j : Fin 3) : g i j≤g 2 2 :=
    ((hg.2.2.1 i).monotone (by omega)).trans ((hg.2.2.2.1 2).monotone (by omega))
  have a : 9*g 0 0≤∑ i, ∑ j, g i j := calc
    _ = ∑ _ : Fin 3, ∑ _ : Fin 3, g 0 0 := by simp; ring
    _ ≤ _ := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => low i j
  have b : (∑ i, ∑ j, g i j)≤9*g 2 2 := calc
    _ ≤ ∑ _ : Fin 3, ∑ _ : Fin 3, g 2 2 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => high i j
    _ = _ := by simp; ring
  unfold centerSum
  constructor <;> linarith only [a,b,hg.2.1 0 0]

/-- The selected part of the after-inert cofactor has a cubic cap
when all selected prime patterns use the same designated center. -/
theorem after_inert_packet {g : Grid ℤ} (hg : SortedRootGrid g) (S T : Finset ℕ)
    (s : ℕ → ℕ) (w : ℕ → ℤ) (hp : ∀ p ∈ T, p.Prime)
    (pattern : ∀ p ∈ T, p≠3 ∧ 0<s p ∧ ¬ (p:ℤ)∣g 0 0)
    (phase_eq : ∀ p ∈ T, (p:ℤ)^(s p)∣(w p)^2+w p+1)
    (phase_entries : ∀ p ∈ T, ∀ i j, (p:ℤ)^(s p)∣g i j-phase (w p) i j*g 0 0)
    (depth : ∀ p ∈ T, padicValInt p (SixGaps.gapProduct g)≤6*s p) :
    (∏ p ∈ T, (p:ℤ)^padicValInt p (WholeSquareDoubleLineCofactorAspect.afterInert g S)) ≤
      (9*g 2 2)^3 := by
  let E := WholeSquareDoubleLineCofactorAspect.afterInert g S
  have ed : E∣SixGaps.gapProduct g := by
    have e := WholeSquareDeterminantLattices.gap_factor hg S
    rw [←WholeSquareDoubleLineCofactorAspect.after_inert_factor] at e
    refine ⟨WholeSquareDoubleLineCofactorBudget.inertPart g S*
      (Int.gcd (SixGaps.gapProduct g) (WholeSquareMixedMinor.minor g*
        WholeSquareTwoAgreementResidual.multiplier g S):ℤ),?_⟩
    simpa only [mul_assoc] using e.symm
  have dn := (ResidualGapProduct.gapProduct_pos hg).ne'
  have div : (∏ p ∈ T, (p:ℤ)^padicValInt p E)∣(centerSum g)^3 := by
    apply DeterminantCredit.combine_primes _ hp
    intro p pm
    have pe := hp p pm
    let : Fact p.Prime := ⟨pe⟩
    obtain ⟨p3,sp,unit⟩ := pattern p pm
    have dp : (p:ℤ)^padicValInt p E∣SixGaps.gapProduct g := (padicValInt_dvd E).trans ed
    have v := ((padicValInt_dvd_iff _ _).mp dp).resolve_left dn
    have d := center_power hg pe p3 sp unit (phase_eq p pm) (phase_entries p pm)
    have d3 := pow_dvd_pow_of_dvd d 3
    rw [←pow_mul,show (2*s p)*3=6*s p by omega] at d3
    exact (pow_dvd_pow _ (v.trans (depth p pm))).trans d3
  obtain ⟨pos,upper⟩ := center_bound hg
  exact (Int.le_of_dvd (pow_pos pos 3) div).trans (pow_le_pow_left₀ pos.le upper 3)

def binaryPhase {A : Type} [CommRing A] (w : A) : Grid A :=
  ![![1,1,w],![1,w,w],![w,1,w]]

theorem binary_determinants {A : Type} [CommRing A] (w : A) :
    (Matrix.of (binaryPhase w)).det = -w*(w-1)^2 ∧
    WholeSquareMixedDistortion.mixedDet (binaryPhase w)= -(w-1)^2 := by
  constructor
  · simp [Matrix.det_fin_three,binaryPhase]
    ring
  · change (1+1-1-w)*(w+1-w-w)-(w+w-1-w)*(w+w-1-1)= -(w-1)^2
    ring

/-- The constant and linear coefficient conditions for this split phase
pattern have zero intersection over the integers. -/
theorem binary_no_linear_form (c : Grid ℤ)
    (row : ∀ i t, (∑ j, c i j*binaryPhase t i j)=0)
    (col : ∀ j t, (∑ i, c i j*binaryPhase t i j)=0) : ∀ i j, c i j=0 := by
  have a₀ := row 0 0
  have a₁ := row 0 1
  have b₀ := row 1 0
  have b₁ := row 1 1
  have c₀ := row 2 0
  have c₁ := row 2 1
  have d₀ := col 0 0
  have d₁ := col 0 1
  have e₀ := col 1 0
  have e₁ := col 1 1
  simp [binaryPhase,Fin.sum_univ_three] at a₀ a₁ b₀ b₁ c₀ c₁ d₀ d₁ e₀ e₁
  have cases : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2 := by decide
  intro i j
  rcases cases i with rfl|rfl|rfl <;> rcases cases j with rfl|rfl|rfl <;>
    linarith only [a₀,a₁,b₀,b₁,c₀,c₁,d₀,d₁,e₀,e₁]

#print axioms ninth_defect
#print axioms square_zero_cancellation
#print axioms center_power
#print axioms center_bound
#print axioms after_inert_packet
#print axioms binary_determinants
#print axioms binary_no_linear_form

end OMA.SemiMagicCubes.WholeSquareCofactorStepPhase
