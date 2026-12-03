import WholeSquareNonneutral
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90

namespace OMA.SemiMagicCubes.WholeSquareNonneutral

/-- All four adjacent gap classes arise by rotating the same ninth radical. -/
theorem relative_rotation {F : Type*} [Field F] {w c z : F}
    (h : w^2+w+1=0) (d : gap c z≠0) :
    theta w c (w*z)*(z-w*c)^3=theta w c z*gap c z := by
  obtain ⟨_,l,m,_⟩ := allowed_factors h d
  have w0 : w≠0 := by intro e; simp [e] at h
  have hw : w^3=1 := by linear_combination (w-1)*h
  have e : c-w*(w*z) = -w^2*(z-w*c) := by linear_combination -c*hw
  have f : c-w*z = -w*(z-w^2*c) := by linear_combination -c*hw
  unfold theta
  rw [e,f,←cube_factor w c z h,show w*z-w*c=w*(z-c) by ring]
  generalize el : z-w*c = L at l ⊢
  generalize em : z-w^2*c = M at m ⊢
  field_simp [l,m,w0]

theorem norm_rotated_linear {F : Type*} [Field F] {w c z : F} (h : w^2+w+1=0) :
    (z-w*c)*(w*z-w*c)*(w^2*z-w*c)=gap c z := by
  have hw : w^3=1 := by linear_combination (w-1)*h
  rw [←cube_factor w c z h,show w*z-w*c=w*(z-c) by ring,
    show w^2*z-w*c=w^2*(z-w^2*c) by linear_combination w*c*hw]
  linear_combination (z-c)*(z-w*c)*(z-w^2*c)*hw

/-- Parallel or incident marks multiply without any choice of local place.
All characters and gaps in a proposed relation use the same generator. -/
theorem rotation_product {F I : Type*} [Field F] [Fintype I] (σ : F ≃+* F)
    (f G D : I → F) (n : I → ℕ) (h : ∀ i, σ (f i)*(G i)^3 = f i*D i) :
    σ (∏ i, (f i)^(n i))*(∏ i, (G i)^(n i))^3 = (∏ i, (f i)^(n i))*(∏ i, (D i)^(n i)) := by
  rw [map_prod,←Finset.prod_pow,←Finset.prod_mul_distrib,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [map_pow,←pow_mul, Nat.mul_comm (n i) 3,pow_mul,←mul_pow,h,mul_pow]

/-- Exact descent of a Kummer representative modulo fixed elements:
a norm-compatible cubic root of Norm(G) is both necessary and sufficient. -/
theorem relative_descent {K L : Type} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    [IsGalois K L] [IsCyclic (L ≃ₐ[K] L)] (σ : L ≃ₐ[K] L)
    (gen : ∀ t, t ∈ Subgroup.zpowers σ) {f G : L} (f0 : f≠0) (G0 : G≠0)
    (deriv : σ f*G^3 = f*algebraMap K L (Algebra.norm K G)) :
    (∃ c v : L, σ c=c ∧ f=c*v^3) ↔
      ∃ q : L, q^3=algebraMap K L (Algebra.norm K G) ∧ Algebra.norm K q=Algebra.norm K G := by
  constructor
  · rintro ⟨c,v,sc,eq⟩
    have v0 : v≠0 := by intro h; simp [h,eq] at f0
    have c0 : c≠0 := by intro h; simp [h,eq] at f0
    refine ⟨G*σ v/v,?_,?_⟩
    · rw [eq,map_mul,map_pow,sc] at deriv
      rw [div_pow,div_eq_iff (pow_ne_zero _ v0),mul_pow]
      apply mul_left_cancel₀ c0
      linear_combination deriv
    · have h : Algebra.norm K v≠0 := Algebra.norm_ne_zero_iff.mpr v0
      rw [div_eq_mul_inv,map_mul,map_mul,Algebra.norm_inv,Algebra.norm_eq_of_algEquiv σ v,
        mul_assoc,mul_inv_cancel₀ h,mul_one]
  · rintro ⟨q,hq,nq⟩
    have q0 : q≠0 := by
      intro h; rw [h,Algebra.norm_zero] at nq
      exact Algebra.norm_ne_zero_iff.mpr G0 nq.symm
    have n0 : Algebra.norm K q≠0 := Algebra.norm_ne_zero_iff.mpr q0
    have one : Algebra.norm K (G/q)=1 := by rw [div_eq_mul_inv,map_mul,Algebra.norm_inv,←nq,mul_inv_cancel₀ n0]
    obtain ⟨v,hv⟩ := groupCohomology.exists_div_of_norm_eq_one gen one
    have v0 := v.ne_zero
    have sv : σ (v:L)≠0 := (map_ne_zero σ).mpr v0
    have mu : (v:L)*q=G*σ (v:L) := (div_eq_div_iff sv q0).1 hv
    refine ⟨f/(v:L)^3,v,?_,(div_mul_cancel₀ _ (pow_ne_zero _ v0)).symm⟩
    rw [map_div₀,map_pow,div_eq_div_iff (pow_ne_zero _ sv) (pow_ne_zero _ v0)]
    apply mul_right_cancel₀ (pow_ne_zero 3 G0)
    calc σ f*(v:L)^3*G^3 = (v:L)^3*(σ f*G^3) := by ring
         _ = f*((v:L)*q)^3 := by rw [deriv,←hq]; ring
         _ = f*(σ (v:L))^3*G^3 := by rw [mu]; ring

/-- If a cubic root has eigencharacter ω^r, division by z^r descends it;
its cyclic three-factor norm agrees with its cube. -/
theorem radical_eigenvector {F : Type*} [Field F] (σ : F ≃+* F) (w z q : F) (r : ℕ)
    (w3 : w^3=1) (sw : σ w=w) (sz : σ z=w*z) (sq : σ q=w^r*q) :
    σ (q/z^r)=q/z^r ∧ q*σ q*σ (σ q)=q^3 := by
  have wn : w≠0 := by intro h; simp [h] at w3
  constructor
  · rw [map_div₀,map_pow,sz,mul_pow,sq,mul_div_mul_left _ _ (pow_ne_zero _ wn)]
  · rw [sq,map_mul,map_pow,sw,sq]
    calc q*(w^r*q)*(w^r*(w^r*q)) = (w^r)^3*q^3 := by ring
         _ = (w^3)^r*q^3 := by rw [←pow_mul,←pow_mul,Nat.mul_comm r 3]
         _ = q^3 := by rw [w3,one_pow,one_mul]

/-- On a cyclic cubic radical, the relative relation space is exactly the gap relation
space modulo the missing radicand. The norm3 argument is the usual product over the
three automorphisms, with their generator supplied explicitly. -/
theorem relative_gap_line {K L : Type} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    [IsGalois K L] [IsCyclic (L ≃ₐ[K] L)] (σ : L ≃ₐ[K] L)
    (gen : ∀ t, t ∈ Subgroup.zpowers σ)
    (norm3 : ∀ x : L, algebraMap K L (Algebra.norm K x)=x*σ x*σ (σ x))
    {w z f G : L} (wpoly : w^2+w+1=0) (sw : σ w=w) (sz : σ z=w*z)
    (z0 : z≠0) (f0 : f≠0) (G0 : G≠0)
    (deriv : σ f*G^3 = f*algebraMap K L (Algebra.norm K G)) :
    (∃ c v : L, σ c=c ∧ f=c*v^3) ↔
    ∃ (r : Fin 3) (c : L), σ c=c ∧ algebraMap K L (Algebra.norm K G)=c^3*(z^3)^r.val := by
  have hw : w^3=1 := by linear_combination (w-1)*wpoly
  rw [relative_descent σ gen f0 G0 deriv]
  constructor
  · rintro ⟨q,hq,_⟩
    have eq : gap q (σ q)=0 := by unfold gap; rw [←map_pow,hq,AlgEquiv.commutes,sub_self]
    rw [←cube_factor w q (σ q) wpoly] at eq
    have eigen : ∃ r : Fin 3, σ q=w^r.val*q := by
      rcases (mul_eq_zero.mp eq) with e | e
      · rcases (mul_eq_zero.mp e) with e | e
        · exact ⟨0,by simpa using sub_eq_zero.mp e⟩
        · exact ⟨1,by simpa using sub_eq_zero.mp e⟩
      · exact ⟨2,by simpa using sub_eq_zero.mp e⟩
    obtain ⟨r,sq⟩ := eigen
    refine ⟨r,q/z^r.val,(radical_eigenvector σ.toRingEquiv w z q r.val hw sw sz sq).1,?_⟩
    rw [←hq,div_pow,←pow_mul,←pow_mul,Nat.mul_comm 3 r.val]
    field_simp [z0]
  · rintro ⟨r,c,sc,hc⟩
    let q := c*z^r.val
    have sq : σ q=w^r.val*q := by simp [q,map_mul,map_pow,sz,sc,mul_pow]; ring
    have hq : q^3=algebraMap K L (Algebra.norm K G) := by
      rw [hc]; dsimp [q]; rw [mul_pow,←pow_mul,←pow_mul,Nat.mul_comm r.val 3]
    refine ⟨q,hq,?_⟩
    apply (algebraMap K L).injective
    rw [norm3 q,←hq]
    exact (radical_eigenvector σ.toRingEquiv w z q r.val hw sw sz sq).2

#print axioms rotation_product
#print axioms relative_gap_line
#print axioms relative_rotation
#print axioms norm_rotated_linear
#print axioms relative_descent
#print axioms radical_eigenvector
end OMA.SemiMagicCubes.WholeSquareNonneutral

