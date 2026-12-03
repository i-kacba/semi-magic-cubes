import WholeSquareProjectiveUniform
import WholeSquareCanonicalRigidity

/-! Primitive height of the Segre model H+(2H-E) and the projective
transversal products controlling its critical growth. -/
namespace OMA.SemiMagicCubes.WholeSquareCanonicalPrimitive

open ResearchClaims PrimitiveRoots WholeSquarePrimitiveFiniteness
abbrev I := Fin 3

def Budget (g : Grid ℤ) (G M : ℤ) : Prop :=
  ∀ i j k l : I, i≠k → j≠l → G∣g i j*g k l ∧ g i j*g k l≤G*M

def transProd (g : Grid ℤ) (σ : Equiv.Perm I) := g 0 (σ 0)*g 1 (σ 1)*g 2 (σ 2)

private theorem pair_bound {g : Grid ℤ} {G M : ℤ} (pos : ∀ i j,0<g i j)
    (bounds : Budget g G M) {i j a b r c s t : I}
    (ia : i≠a) (jb : j≠b) (rs : r≠s) (ct : c≠t) :
    G^2∣(g i j*g a b)*(g r c*g s t) ∧ (g i j*g a b)*(g r c*g s t)≤G^2*M^2 := by
  obtain ⟨d,h⟩ := bounds i j a b ia jb
  obtain ⟨e,k⟩ := bounds r c s t rs ct
  have l := mul_le_mul h k (mul_pos (pos _ _) (pos _ _)).le ((mul_pos (pos _ _) (pos _ _)).le.trans h)
  exact ⟨by simpa only [pow_two] using (mul_dvd_mul d e),by nlinarith only [l]⟩

theorem transversal_times_cell {g : Grid ℤ} {G M : ℤ} (pos : ∀ i j,0<g i j)
    (bounds : Budget g G M) (σ : Equiv.Perm I) (i j : I) :
    G^2∣transProd g σ*g i j ∧ transProd g σ*g i j≤G^2*M^2 := by
  have co : (i≠0 ∧ j≠σ 0) ∨ (i≠1 ∧ j≠σ 1) ∨ (i≠2 ∧ j≠σ 2) := by
    have a : σ 0≠σ 1 := σ.injective.ne (by decide)
    have b : σ 0≠σ 2 := σ.injective.ne (by decide)
    have c : σ 1≠σ 2 := σ.injective.ne (by decide)
    fin_cases i
    · by_cases h : j=σ 1
      · exact Or.inr (Or.inr ⟨by decide,fun t => c (h.symm.trans t)⟩)
      · exact Or.inr (Or.inl ⟨by decide,h⟩)
    · by_cases h : j=σ 0
      · exact Or.inr (Or.inr ⟨by decide,fun t => b (h.symm.trans t)⟩)
      · exact Or.inl ⟨by decide,h⟩
    · by_cases h : j=σ 0
      · exact Or.inr (Or.inl ⟨by decide,fun t => a (h.symm.trans t)⟩)
      · exact Or.inl ⟨by decide,h⟩
  rcases co with h|h|h
  · convert pair_bound pos bounds h.1 h.2 (by decide : (1:I)≠2)
      (σ.injective.ne (by decide : (1:I)≠2)) using 2 <;> unfold transProd <;> ring
  · convert pair_bound pos bounds h.1 h.2 (by decide : (0:I)≠2)
      (σ.injective.ne (by decide : (0:I)≠2)) using 2 <;> unfold transProd <;> ring
  · convert pair_bound pos bounds h.1 h.2 (by decide : (0:I)≠1)
      (σ.injective.ne (by decide : (0:I)≠1)) using 2 <;> unfold transProd <;> ring

theorem primitive_cancel {g : Grid ℤ} (pr : Primitive g) (pos : ∀ i j,0<g i j)
    {H T : ℤ} (hp : 0<H) (all : ∀ i j,H∣T*g i j) : H∣T := by
  let q : ℚ := (T:ℚ)/H
  have hn : (H:ℚ)≠0 := by exact_mod_cast hp.ne'
  have dd (i j) : (q.den:ℤ)∣g i j := by
    obtain ⟨k,h⟩ := all i j
    have gn : (g i j:ℚ)≠0 := by exact_mod_cast (pos i j).ne'
    have e : q=(k:ℚ)/(g i j:ℚ) := (div_eq_div_iff hn gn).mpr (by exact_mod_cast (h.trans (mul_comm H k)))
    rw [e,←Rat.divInt_eq_div]
    exact Rat.den_dvd _ _
  have one : q.den=1 := by
    by_contra e
    obtain ⟨p,h,pd⟩ := Nat.exists_prime_and_dvd e
    exact pr p h fun i j => (show (p:ℤ)∣q.den by exact_mod_cast pd).trans (dd i j)
  have e := Rat.coe_int_num_of_den_eq_one one
  refine ⟨q.num,?_⟩
  apply Int.cast_injective (α:=ℚ)
  push_cast
  rw [e]
  dsimp [q]
  field_simp

theorem transversal_coordinates {g : Grid ℤ} (hg : SortedRootGrid g) (pr : Primitive g)
    {G M : ℤ} (gp : 0<G) (bounds : Budget g G M) (σ : Equiv.Perm I) :
    ∃ a : ℤ, 0<a ∧ transProd g σ=G^2*a ∧ a*g 2 2≤M^2 := by
  have all := transversal_times_cell hg.2.1 bounds σ
  have power := sq_pos_of_pos gp
  obtain ⟨a,eq⟩ := primitive_cancel pr hg.2.1 power (fun i j => (all i j).1)
  have pp : 0<transProd g σ := mul_pos (mul_pos (hg.2.1 _ _) (hg.2.1 _ _)) (hg.2.1 _ _)
  have lim := (all 2 2).2
  rw [eq,mul_assoc] at lim
  exact ⟨a,pos_of_mul_pos_right (eq ▸ pp) power.le,eq,(mul_le_mul_iff_right₀ power).mp lim⟩

theorem canonical_floor {g : Grid ℤ} (hg : SortedRootGrid g) (pr : Primitive g)
    {G M : ℤ} (gp : 0<G) (bounds : Budget g G M) :
    (g 2 2)^3≤(g 2 2*M)^2 := by
  obtain ⟨a,h,_,cap⟩ := transversal_coordinates hg pr gp bounds 1
  have h' : (1:ℤ)≤a := h
  have cm : g 2 2≤M^2 := by nlinarith only [cap,mul_le_mul_of_nonneg_right h' (hg.2.1 2 2).le]
  nlinarith only [mul_le_mul_of_nonneg_left cm (sq_nonneg (g 2 2))]

/-- Metric constants are incorporated into C before applying the cutoff.
Z^3≤H_K^2 and log H_K≤epsilon*log Z+C suffice. -/
theorem effective_threshold {Z K C ε : ℝ} (zp : 0<Z) (_kp : 0<K)
    (floor : Z^3≤K^2) (cap : Real.log K≤ε*Real.log Z+C) (margin : ε<3/2) :
    Z≤Real.exp (C/(3/2-ε)) := by
  have f := Real.log_le_log (pow_pos zp 3) floor
  rw [Real.log_pow,Real.log_pow] at f
  apply (Real.log_le_iff_le_exp zp).mp
  apply (le_div_iff₀ (sub_pos.mpr margin)).mpr
  norm_num at f
  linear_combination cap + f/2

/-- The diagonal product and its (0,c)-swap give the rectangle ratio. -/
theorem ratio_from_transversal {g : Grid ℤ} (pos : ∀ i j,0<g i j) {G a b : ℤ}
    (_gp : 0<G) (c : I) (cp : c≠0)
    (e : transProd g 1=G^2*a) (s : transProd g (Equiv.swap 0 c)=G^2*b) :
    (g 0 0:ℚ)*g c c/((g 0 c:ℚ)*g c 0)=(a:ℚ)/b := by
  have bs : 0<transProd g (Equiv.swap 0 c) :=
    mul_pos (mul_pos (pos _ _) (pos _ _)) (pos _ _)
  have bp := pos_of_mul_pos_right (s ▸ bs) (sq_nonneg G)
  have nz : ((g 0 c:ℚ)*g c 0)≠0 := by
    exact_mod_cast (mul_pos (pos _ _) (pos _ _)).ne'
  apply (div_eq_div_iff nz (by exact_mod_cast bp.ne')).mpr
  have claim : (g 0 0*g c c)*b=a*(g 0 c*g c 0) := by
    have eq : transProd g 1*b=transProd g (Equiv.swap 0 c)*a := by rw [e,s];ring
    have alt : c=1 ∨ c=2 := by fin_cases c <;> first | exact (cp rfl).elim | decide
    rcases alt with rfl|rfl
    · apply mul_right_cancel₀ (pos 2 2).ne'
      simp [transProd,Equiv.swap_apply_def] at eq
      linear_combination eq
    · apply mul_right_cancel₀ (pos 1 1).ne'
      simp [transProd,Equiv.swap_apply_def] at eq
      linear_combination eq
  exact_mod_cast claim

#print axioms primitive_cancel
#print axioms transversal_times_cell
#print axioms transversal_coordinates
#print axioms canonical_floor
#print axioms effective_threshold
#print axioms ratio_from_transversal
end OMA.SemiMagicCubes.WholeSquareCanonicalPrimitive

