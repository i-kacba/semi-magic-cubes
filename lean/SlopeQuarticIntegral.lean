import SlopeQuarticFibers

/-! Integral coordinates for the slope quartic and the two factors over opposite ordinates. -/

namespace OMA.SemiMagicCubes.SlopeQuarticIntegral

open RowSlopeSquare SlopeQuarticFibers

section Polynomials

variable {R : Type*} [CommRing R]

def pole (u v m n : R) := u*m-v*n
def norm (m n : R) := m^2-m*n+n^2
def traceTerm (u v m n : R) := v*n^2+2*(u-v)*m*n-u*m^2
def radicand (u v m n : R) := 12*u*v*m*n*(n-m)^2-3*(v*n^2-u*m^2)^2
def direction (m n : R) := m*n*(n-m)
def representative (u v m n Y : R) :=
  v*direction m n*pole u v m n*(traceTerm u v m n+Y)

/-- The only factors shared by the two conjugate numerator terms can come from the pole or the norm. -/
theorem norm_identity {u v m n Y : R} (h : Y^2=radicand u v m n) :
    (traceTerm u v m n+Y)*(traceTerm u v m n-Y)=4*(pole u v m n)^2*norm m n := by
  unfold traceTerm pole norm radicand at *
  linear_combination -h

end Polynomials

/-- Clearing the two rational parameters gives an integer ordinate and an integer representative
of the rational cube class. Both identities refer to the chosen sign of the ordinate. -/
theorem clear_denominators {u v m n : ℤ} {y : ℚ} (hv : v ≠ 0) (hn : n ≠ 0)
    (ys : y^2=disc 1 ((u:ℚ)/v) ((m:ℚ)/n) 1) :
    ∃ Y : ℤ, (Y:ℚ)=v*(n:ℚ)^2*y ∧ Y^2=radicand u v m n ∧
      ((representative u v m n Y : ℤ) : ℚ) =
        ((v:ℚ)*n^2)^3 * classPolynomial ((u:ℚ)/v) ((m:ℚ)/n) y := by
  have vn : (v:ℚ)≠0 := by exact_mod_cast hv
  have nn : (n:ℚ)≠0 := by exact_mod_cast hn
  let z : ℚ := v*(n:ℚ)^2*y
  have sz : z^2=((radicand u v m n : ℤ) : ℚ) := by
    unfold z radicand
    push_cast
    rw [mul_pow,ys]
    unfold disc
    field_simp [vn,nn]
  have isq : IsSquare (radicand u v m n) := Rat.isSquare_intCast_iff.mp
    ⟨z,by simpa only [sq] using sz.symm⟩
  obtain ⟨a,ha⟩ := isq
  have ro : z^2=(a:ℚ)^2 := by rw [sz,ha]; push_cast; ring
  have integral : ∃ Y : ℤ, (Y:ℚ)=z := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ro with h|h
    · exact ⟨a,h.symm⟩
    · exact ⟨-a,by simpa only [Int.cast_neg] using h.symm⟩
  obtain ⟨Y,hY⟩ := integral
  refine ⟨Y,hY,by exact_mod_cast (show (Y:ℚ)^2=((radicand u v m n : ℤ) : ℚ) by rw [hY,sz]),?_⟩
  unfold representative direction pole traceTerm classPolynomial
  push_cast
  rw [hY]
  dsimp [z]
  field_simp [vn,nn]
  ring

section Residue

variable {K : Type*} [Field K] {u v m n Y : K}

def goodShape (u v : K) : Prop :=
  (2:K)≠0 ∧ (3:K)≠0 ∧ u≠0 ∧ v≠0 ∧ u-v≠0 ∧ norm u v≠0

private theorem pole_units (g : goodShape u v) (prim : m≠0 ∨ n≠0)
    (e : pole u v m n=0) :
    direction m n≠0 ∧ norm m n≠0 ∧ traceTerm u v m n≠0 := by
  obtain ⟨_,three,un,vn,uv,good⟩ := g
  have n0 : n≠0 := by
    rintro rfl
    simp [pole,un] at e
    simp [e] at prim
  have m0 : m≠0 := by
    rintro rfl
    simp [pole,vn,n0] at e
  have dt : n-m≠0 := by
    intro h
    have same := sub_eq_zero.mp h
    have z : (u-v)*m=0 := by simpa [pole,same,sub_mul] using e
    exact mul_ne_zero uv m0 z
  have normeq : u^2*norm m n = pole u v m n*(u*m+(v-u)*n)+norm u v*n^2 := by
    unfold pole norm; ring
  have tr : traceTerm u v m n = (2*n-m)*pole u v m n+3*v*n*(n-m) := by
    unfold traceTerm pole; ring
  rw [e,mul_zero,zero_add] at tr
  refine ⟨mul_ne_zero (mul_ne_zero m0 n0) dt,?_,tr ▸ mul_ne_zero (mul_ne_zero (mul_ne_zero three vn) n0) dt⟩
  intro z
  rw [e,z,mul_zero,zero_mul,zero_add] at normeq
  exact mul_ne_zero good (pow_ne_zero _ n0) normeq.symm

private theorem norm_units (g : goodShape u v) (prim : m≠0 ∨ n≠0) (h : norm m n=0) :
    traceTerm u v m n≠0 := by
  obtain ⟨_,three,_,_,_,good⟩ := g
  have n0 : n≠0 := by
    rintro rfl
    simp [norm] at h
    simp [h] at prim
  let B := (u+v)*n+(u-2*v)*m
  have rel : traceTerm u v m n+u*norm m n=n*B := by unfold traceTerm norm B; ring
  have res : (u-2*v)^2*norm m n =
      B*((u-2*v)*m-(2*u-v)*n)+3*norm u v*n^2 := by unfold B norm; ring
  intro tr
  rw [h,tr,mul_zero,add_zero] at rel
  have bz := (mul_eq_zero.mp rel.symm).resolve_left n0
  rw [h,bz,mul_zero,zero_mul,zero_add] at res
  exact mul_ne_zero (mul_ne_zero three good) (pow_ne_zero _ n0) res.symm

/-- At every good prime and primitive direction the factors over the two ordinates
cannot both vanish, including the charts where m, n or n−m vanishes. -/
theorem factors_disjoint (g : goodShape u v) (prim : m≠0 ∨ n≠0)
    (ys : Y^2=radicand u v m n) :
    traceTerm u v m n+Y ≠ 0 ∨ traceTerm u v m n-Y ≠ 0 := by
  by_contra! h
  have id := norm_identity ys
  have t : traceTerm u v m n=0 := by
    apply mul_left_cancel₀ g.1
    linear_combination h.1+h.2
  rw [h.1,zero_mul] at id
  have four : (4:K)≠0 := by simpa only [show (4:K)=2*2 by ring] using mul_ne_zero g.1 g.1
  by_cases e : pole u v m n=0
  · exact (pole_units g prim e).2.2 t
  · exact norm_units g prim ((mul_eq_zero.mp id.symm).resolve_left
      (mul_ne_zero four (pow_ne_zero _ e))) t

end Residue

#print axioms norm_identity
#print axioms clear_denominators
#print axioms factors_disjoint

end OMA.SemiMagicCubes.SlopeQuarticIntegral
