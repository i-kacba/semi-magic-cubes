import WholeSquareBiaxialCharacterFiber

/-! Exact presentation of the paired marked lattice and its all-permutation
determinantal divisor. All marked groups in the index application are taken modulo torsion. -/
namespace OMA.SemiMagicCubes.WholeSquareBiaxialMarkedIndex
open scoped BigOperators
abbrev I := Fin 3

section Presentation
variable {D H V : Type*} [AddCommGroup D] [AddCommGroup H] [AddCommGroup V]

def joint (f : D →+ H) (g : D →+ V) := f.prod g

/-- Two lifts synchronize iff their difference belongs to the sum of the two kernels. -/
theorem synchronizes (f : D →+ H) (g : D →+ V) (x y : D) :
    (∃ z, f z=f x ∧ g z=g y) ↔ x-y∈f.ker⊔g.ker := by
  rw [AddSubgroup.mem_sup]
  constructor
  · rintro ⟨z,h,k⟩
    refine ⟨x-z,?_,z-y,?_,by abel⟩
    · change f (x-z)=0
      rw [map_sub,h,sub_self]
    · change g (z-y)=0
      rw [map_sub,k,sub_self]
  · rintro ⟨u,hu,v,hv,e⟩
    refine ⟨x-u,?_,?_⟩
    · rw [map_sub,show f u=0 from hu,sub_zero]
    · rw [show x-u=v+y by calc
          x-u = (x-y)-u+y := by abel
          _ = v+y := by rw [←e]; abel,map_add,show g v=0 from hv,zero_add]

abbrev Coker (f : D →+ H) (g : D →+ V) := (H×V) ⧸ (joint f g).range

def residual (f : D →+ H) (g : D →+ V) : D →+ Coker f g :=
  (QuotientAddGroup.mk' (joint f g).range).comp (f.prod 0)

theorem residual_ker (f : D →+ H) (g : D →+ V) :
    (residual f g).ker=f.ker⊔g.ker := by
  ext x
  change QuotientAddGroup.mk (f x,(0:V))=0 ↔ _
  rw [QuotientAddGroup.eq_zero_iff,←sub_zero x,←synchronizes]
  simp [joint,AddMonoidHom.mem_range,Prod.ext_iff]

theorem residual_onto (f : D →+ H) (g : D →+ V) (hf : Function.Surjective f)
    (hg : Function.Surjective g) : Function.Surjective (residual f g) := by
  intro t
  obtain ⟨⟨h,v⟩,rfl⟩ := QuotientAddGroup.mk'_surjective (joint f g).range t
  obtain ⟨x,rfl⟩ := hf h
  obtain ⟨y,rfl⟩ := hg v
  refine ⟨x-y,?_⟩
  change QuotientAddGroup.mk (f (x-y),(0:V))=QuotientAddGroup.mk (f x,g y)
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  refine ⟨-y,?_⟩
  ext <;> simp [joint]

noncomputable def presentation (f : D →+ H) (g : D →+ V) (hf : Function.Surjective f)
    (hg : Function.Surjective g) : (D ⧸ (f.ker⊔g.ker)) ≃+ Coker f g := by
  rw [←residual_ker]
  exact QuotientAddGroup.quotientKerEquivOfSurjective _ (residual_onto f g hf hg)

end Presentation

def primitive (u : I → ℤ) := ∃ a : I → ℤ, ∑ i, a i*u i=1
def minor (u v : I → ℤ) (i j k l : I) := u i*v l-u j*v k

private theorem fixed_pair {u v : I → ℤ} {n : ℤ} (h : ∀ i j k l, i≠j → k≠l →
    n∣minor u v i j k l) (i k l : I) : n∣u i*(v k-v l) := by
  by_cases kl : k=l
  · simp [kl]
  have third : ∀ a b : I, a≠b → ∃ c : I, c≠a ∧ c≠b := by decide
  obtain ⟨m,mk,ml⟩ := third k l kl
  obtain ⟨j,ji⟩ := exists_ne i
  have eq : u i*(v k-v l)=minor u v i j m k-minor u v i j m l := by unfold minor; ring
  exact eq ▸ dvd_sub (h i j m k ji.symm mk) (h i j m l ji.symm ml)

private theorem differences {u v : I → ℤ} {n : ℤ} (pu : primitive u)
    (h : ∀ i j k l, i≠j → k≠l → n∣minor u v i j k l) (k l : I) : n∣v k-v l := by
  obtain ⟨a,ha⟩ := pu
  have dv : n ∣ ∑ i, a i*(u i*(v k-v l)) :=
    Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right (fixed_pair h i k l) _
  simpa only [←mul_assoc,←Finset.sum_mul,ha,one_mul] using dv

/-- No restriction on the modulus, including composite integers and powers of two. -/
theorem all_minors_iff {u v : I → ℤ} {n : ℤ} (pu : primitive u) (pv : primitive v) :
    (∀ σ : Equiv.Perm I, ∀ i j, i≠j → n∣minor u v i j (σ i) (σ j)) ↔
      (∀ i j, n∣u i-u j) ∧ (∀ k l, n∣v k-v l) := by
  constructor
  · intro h
    have matching : ∀ i j k l : I, i≠j → k≠l → ∃ σ : Equiv.Perm I, σ i=k ∧ σ j=l := by decide
    have h' (i j k l : I) (ij : i≠j) (kl : k≠l) : n∣minor u v i j k l := by
      obtain ⟨σ,rfl,rfl⟩ := matching i j k l ij kl
      exact h σ i j ij
    refine ⟨differences pv (fun i j k l ij kl => ?_),differences pu h'⟩
    simpa [minor,mul_comm] using h' l k j i kl.symm ij.symm
  · rintro ⟨hu,hv⟩ σ i j _
    have eq : minor u v i j (σ i) (σ j) =
        u i*(v (σ j)-v (σ i))+(u i-u j)*v (σ i) := by unfold minor; ring
    exact eq ▸ dvd_add (dvd_mul_of_dvd_right (hv _ _) _) (dvd_mul_of_dvd_left (hu _ _) _)

theorem arbitrary_index (n : ℤ) (np : 0<n) :
    let u : I → ℤ := ![1,1+n,1]
    let v : I → ℤ := ![1,1+2*n,1+3*n]
    primitive u ∧ primitive v ∧
    (∀ m : ℤ, (∀ σ : Equiv.Perm I, ∀ i j, i≠j → m∣minor u v i j (σ i) (σ j)) ↔ m∣n) ∧
    (∀ σ : Equiv.Perm I, ¬∃ k : ℤ, ∀ i, v (σ i)=k*u i) := by
  dsimp only
  let u : I → ℤ := ![1,1+n,1]
  let v : I → ℤ := ![1,1+2*n,1+3*n]
  have pu : primitive u := ⟨![1,0,0],by simp [u,Fin.sum_univ_three]⟩
  have pv : primitive v := ⟨![1,0,0],by simp [v,Fin.sum_univ_three]⟩
  refine ⟨pu,pv,?_,?_⟩
  · intro m
    rw [all_minors_iff pu pv]
    constructor
    · rintro ⟨h,_⟩
      simpa [u] using h 1 0
    · intro h
      have dd (a b : ℤ) : m ∣ (1+a*n)-(1+b*n) := by
        rw [show (1+a*n)-(1+b*n)=(a-b)*n by ring]
        exact dvd_mul_of_dvd_right h _
      let a : I → ℤ := ![0,1,0]
      let b : I → ℤ := ![0,2,3]
      have ea (i : I) : u i=1+a i*n := by fin_cases i <;> simp [u,a]
      have eb (i : I) : v i=1+b i*n := by fin_cases i <;> simp [v,b]
      exact ⟨fun i j => by rw [ea,ea]; exact dd _ _,
             fun i j => by rw [eb,eb]; exact dd _ _⟩
  · rintro σ ⟨k,h⟩
    have hv : Function.Injective v := by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [v] <;> omega
    have e : v (σ 0)=v (σ 2) := (h 0).trans (h 2).symm
    exact (by decide : (0:I)≠2) (σ.injective (hv e))

/-- Divisibility of the sum of three marks in the quotient by one primitive
relation is equivalent to congruence of the three relation coefficients. -/
theorem sum_divisibility {u : I → ℤ} {n : ℤ} (pu : primitive u) :
    (∃ k : ℤ, ∀ i, n ∣ k*u i-1) ↔ (∀ i j, n ∣ u i-u j) := by
  constructor
  · rintro ⟨k,h⟩ i j
    rw [show u i-u j=u j*(k*u i-1)-u i*(k*u j-1) by ring]
    exact dvd_sub (dvd_mul_of_dvd_right (h i) _) (dvd_mul_of_dvd_right (h j) _)
  · intro h
    obtain ⟨a,ha⟩ := pu
    refine ⟨∑ j,a j,fun i => ?_⟩
    have d := Finset.dvd_sum (s:=Finset.univ) (fun j _ => dvd_mul_of_dvd_right (h i j) (a j))
    simpa only [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,ha] using d

def dot (u v : I → ℤ) (σ : Equiv.Perm I) := ∑ i,u i*v (σ i)

theorem dot_swap (u v : I → ℤ) (σ : Equiv.Perm I) (i j : I) :
    dot u v σ-dot u v ((Equiv.swap i j).trans σ)=(u i-u j)*(v (σ i)-v (σ j)) := by
  fin_cases i <;> fin_cases j <;> simp [dot,Fin.sum_univ_three,Equiv.swap_apply_def] <;> ring

/-- All six mixed-rank indices have the same common divisors as one dot
product together with all row-difference times column-difference products.
The interpretation as torsion orders requires all six dot products nonzero. -/
theorem all_dots_iff (u v : I → ℤ) (n : ℤ) :
    (∀ σ, n∣dot u v σ) ↔ n∣dot u v (Equiv.refl I) ∧
      (∀ i j k l, n∣(u i-u j)*(v k-v l)) := by
  constructor
  · intro h
    refine ⟨h _,fun i j k l => ?_⟩
    by_cases ij : i=j
    · simp [ij]
    by_cases kl : k=l
    · simp [kl]
    have matching : ∀ i j k l : I, i≠j → k≠l → ∃ σ : Equiv.Perm I, σ i=k ∧ σ j=l := by decide
    obtain ⟨σ,rfl,rfl⟩ := matching i j k l ij kl
    rw [←dot_swap]
    exact dvd_sub (h _) (h _)
  · rintro ⟨h,hp⟩ σ
    have e : dot u v σ-dot u v (Equiv.refl I) =
        ∑ i,(u i-u 0)*(v (σ i)-v i) := by
      have perm : (∑ i,v (σ i))=∑ i,v i := Equiv.sum_comp σ v
      simp only [dot,Equiv.refl_apply,sub_mul,mul_sub,Finset.sum_sub_distrib,←Finset.mul_sum,perm]
      ring
    have d := Finset.dvd_sum (s:=Finset.univ) (fun i _ => hp i 0 (σ i) i)
    rw [←e] at d
    simpa using dvd_add d h 

#print axioms dot_swap
#print axioms all_dots_iff
#print axioms sum_divisibility
#print axioms synchronizes
#print axioms residual_ker
#print axioms residual_onto
#print axioms presentation
#print axioms all_minors_iff
#print axioms arbitrary_index

end OMA.SemiMagicCubes.WholeSquareBiaxialMarkedIndex
