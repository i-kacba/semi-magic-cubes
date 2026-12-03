import WholeSquareInterpolationCongruence

/-! The contribution of the exact center cube to cancellation in the
bilateral congruence. -/
namespace OMA.SemiMagicCubes.WholeSquareInterpolationRank

open ResearchClaims

/-- After clearing the two outer row weights and the two middle spans,
the row-bias numerator is affine in the center. Transposition gives the
column-bias numerator with the same clearing factor. -/
theorem center_affine {g : Grid ℤ} {S E n₀ n₂ : ℤ}
    (a₀ : rowRat g 0*(S:ℚ)=(n₀:ℚ))
    (a₂ : rowRat g 2*(S:ℚ)=(n₂:ℚ))
    (u : g 1 2-g 1 0 ≠ 0) (v : g 2 1-g 0 1 ≠ 0) :
    let U := g 1 2-g 1 0
    let V := g 2 1-g 0 1
    let A := E*U*(n₂-n₀)-S*E*V
    let B := E*U*(V*n₀-g 0 1*(n₂-n₀))+S*E*V*g 1 0
    bias (rowRat g) (colRat g) * ((S*E*U*V:ℤ):ℚ) = ((A*g 1 1+B:ℤ):ℚ) := by
  dsimp only
  have U : (g 1 2:ℚ)-g 1 0 ≠ 0 := by exact_mod_cast u
  have V : (g 2 1:ℚ)-g 0 1 ≠ 0 := by exact_mod_cast v
  have s : rowRat g 1*((g 1 2:ℚ)-g 1 0)=(g 1 1:ℚ)-g 1 0 :=
    div_mul_cancel₀ _ U
  have t : colRat g 1*((g 2 1:ℚ)-g 0 1)=(g 1 1:ℚ)-g 0 1 :=
    div_mul_cancel₀ _ V
  push_cast
  let W := (g 1 2:ℚ)-g 1 0
  let D := (g 2 1:ℚ)-g 0 1
  change bias (rowRat g) (colRat g) * ((S:ℚ)*E*W*D) =
    ((E:ℚ)*W*((n₂:ℚ)-n₀)-(S:ℚ)*E*D)*g 1 1 +
      ((E:ℚ)*W*(D*n₀-g 0 1*((n₂:ℚ)-n₀))+(S:ℚ)*E*D*g 1 0)
  calc
    _ = (E:ℚ)*W*(D*(rowRat g 0*S)+(colRat g 1*D)*(rowRat g 2*S-rowRat g 0*S)) -
        (S:ℚ)*E*D*(rowRat g 1*W) := by unfold bias; ring
    _ = _ := by
      change rowRat g 1*W=(g 1 1:ℚ)-g 1 0 at s
      change colRat g 1*D=(g 1 1:ℚ)-g 0 1 at t
      rw [a₀,a₂,s,t]
      ring

/-- All of the content shared by the two numerators divides three
quantities computed from the perimeter and its prescribed center cube. -/
theorem affine_content_dvd {A B C D m N h : ℤ}
    (cube : m^3=N) (p : h ∣ A*m+B) (q : h ∣ C*m+D) :
    h ∣ A*D-B*C ∧ h ∣ A^3*N+B^3 ∧ h ∣ C^3*N+D^3 := by
  have cubic (a b : ℤ) (e : h ∣ a*m+b) : h ∣ a^3*N+b^3 := by
    rw [←cube,show a^3*m^3+b^3=(a*m+b)*((a*m)^2-a*m*b+b^2) by ring]
    exact e.mul_right _
  rw [show A*D-B*C=A*(C*m+D)-C*(A*m+B) by ring]
  exact ⟨dvd_sub (q.mul_left _) (p.mul_left _),cubic A B p,cubic C D q⟩

/-- Away from primes of the linear coefficient and the complementary
quadratic factor of the sum of cubes, the determinant and one cubic
congruence recover the entire simultaneous divisibility. -/
theorem affine_content_iff {A B C D m N h : ℤ}
    (cube : m^3=N) (unit : IsCoprime h A)
    (other : IsCoprime h ((A*m)^2-A*m*B+B^2)) :
    (h ∣ A*m+B ∧ h ∣ C*m+D) ↔ h ∣ A*D-B*C ∧ h ∣ A^3*N+B^3 := by
  constructor
  · intro e
    obtain ⟨det,cub,_⟩ := affine_content_dvd cube e.1 e.2
    exact ⟨det,cub⟩
  · intro ⟨det,cub⟩
    rw [←cube,show A^3*m^3+B^3=(A*m+B)*((A*m)^2-A*m*B+B^2) by ring] at cub
    have p : h ∣ A*m+B := other.dvd_of_dvd_mul_right cub
    have q : h ∣ A*(C*m+D) := by
      rw [show A*(C*m+D)=(A*D-B*C)+C*(A*m+B) by ring]
      exact dvd_add det (p.mul_left C)
    exact ⟨p,unit.dvd_of_dvd_mul_left q⟩

theorem center_cancellation_dvd {A B C D m N h M G : ℤ}
    (cube : m^3=N) (p : h ∣ A*m+B) (q : h ∣ C*m+D) :
    let F : ℤ := Int.gcd M (h*G)
    F ∣ M ∧ F ∣ G*(A*D-B*C) ∧ F ∣ G*(A^3*N+B^3) ∧ F ∣ G*(C^3*N+D^3) := by
  obtain ⟨det,c,d⟩ := affine_content_dvd cube p q
  have f : (Int.gcd M (h*G):ℤ) ∣ G*h := by
    simpa only [mul_comm G h] using Int.gcd_dvd_right M (h*G)
  exact ⟨Int.gcd_dvd_left ..,f.trans (mul_dvd_mul (dvd_refl G) det),
    f.trans (mul_dvd_mul (dvd_refl G) c),f.trans (mul_dvd_mul (dvd_refl G) d)⟩

def reducedModulus (R T M h : ℤ) : ℤ :=
  let G : ℤ := Int.gcd R T
  G*gcdQuot M (h*G)

/-- The reduced cross product lies in an exact one-dimensional lattice.
The modulus is the lcm of the width gcd and the part of M left after
dividing out the common numerator content. -/
theorem bilateral_lattice {R T M h P Q : ℤ} (mp : 0<M) :
    (∃ k : ℤ, h*(R*P-T*Q)=M*k) ↔ reducedModulus R T M h ∣ R*P-T*Q := by
  let G : ℤ := Int.gcd R T
  let F : ℤ := Int.gcd M (h*G)
  change (∃ k : ℤ, h*(R*P-T*Q)=M*k) ↔ G*gcdQuot M (h*G) ∣ R*P-T*Q
  constructor
  · intro ⟨k,eq⟩
    obtain ⟨d,hd⟩ : G∣R*P-T*Q :=
      dvd_sub ((Int.gcd_dvd_left R T).mul_right _) ((Int.gcd_dvd_right R T).mul_right _)
    have red : gcdQuot M (h*G)∣d :=
      gcdQuot_dvd mp ⟨k,by simpa only [hd, mul_assoc] using eq⟩
    obtain ⟨w,hw⟩ := red
    exact ⟨w,by rw [hd,hw,mul_assoc]⟩
  · intro ⟨w,hw⟩
    have m' : gcdQuot M (h*G)*F=M := Int.ediv_mul_cancel (Int.gcd_dvd_left ..)
    have h' : (h*G/F)*F=h*G := Int.ediv_mul_cancel (Int.gcd_dvd_right ..)
    refine ⟨(h*G/F)*w,?_⟩
    calc
      _ = (h*G)*(gcdQuot M (h*G)*w) := by rw [hw]; ring
      _ = ((h*G/F)*F)*(gcdQuot M (h*G)*w) :=
        congrArg (fun x : ℤ => x*(gcdQuot M (h*G)*w)) h'.symm
      _ = (gcdQuot M (h*G)*F)*((h*G/F)*w) := by ring
      _ = _ := by rw [m']

theorem reduced_k_dvd {R T M h P Q k : ℤ} (rp : 0<R) (hp : 0<h)
    (eq : h*(R*P-T*Q)=M*k) : gcdQuot (h*(Int.gcd R T:ℤ)) M ∣ k := by
  let G : ℤ := Int.gcd R T
  have gp : 0<G := by
    dsimp [G]
    exact_mod_cast Int.gcd_pos_of_ne_zero_left T rp.ne'
  have step : G∣R*P-T*Q :=
    dvd_sub ((Int.gcd_dvd_left R T).mul_right _) ((Int.gcd_dvd_right R T).mul_right _)
  have both := mul_dvd_mul (dvd_refl h) step
  rw [eq] at both
  exact gcdQuot_dvd (mul_pos hp gp) both

theorem primitive_content_dvd {R T M h P Q k : ℤ} (hp : 0<h)
    (cop : Int.gcd h k=1) (eq : h*(R*P-T*Q)=M*k) : h ∣ M := by
  have hd : h∣k*M := ⟨R*P-T*Q,by simpa only [mul_comm k M] using eq.symm⟩
  simpa [gcdQuot,cop] using gcdQuot_dvd hp hd

theorem exact_approximation_barrier {R T M h P Q k : ℤ} (mp : 0<M) (qp : 0<Q)
    (eq : h*(R*P-T*Q)=M*k) (ne : R*P-T*Q ≠ 0)
    (small : Q*|R*P-T*Q|<R) :
    Q*reducedModulus R T M h<R := by
  have d := (bilateral_lattice mp).mp (show ∃ k : ℤ, h*(R*P-T*Q)=M*k from ⟨k,eq⟩)
  have a : reducedModulus R T M h ∣ |R*P-T*Q| := by
    rcases le_total 0 (R*P-T*Q) with ha | ha
    · simpa only [abs_of_nonneg ha] using d
    · simpa only [abs_of_nonpos ha,dvd_neg] using d
  exact (mul_le_mul_of_nonneg_left (Int.le_of_dvd (abs_pos.mpr ne) a) qp.le).trans_lt small

#print axioms bilateral_lattice
#print axioms reduced_k_dvd
#print axioms primitive_content_dvd
#print axioms exact_approximation_barrier

#print axioms center_affine
#print axioms affine_content_dvd
#print axioms affine_content_iff
#print axioms center_cancellation_dvd

end OMA.SemiMagicCubes.WholeSquareInterpolationRank
