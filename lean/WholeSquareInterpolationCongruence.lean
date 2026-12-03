import WholeSquareInterpolationArithmetic

/-! Divisibility of the bilateral residual after removing common factors. -/
namespace OMA.SemiMagicCubes.WholeSquareInterpolationRank

open ResearchClaims

def gcdQuot (n m : ℤ) : ℤ := n / (Int.gcd n m : ℤ)

/-- Exact cancellation in a divisibility relation over the integers. -/
theorem gcdQuot_dvd {n m k : ℤ} (np : 0 < n) (h : n ∣ m*k) :
    gcdQuot n m ∣ k := by
  let d : ℤ := Int.gcd n m
  have gp : 0 < Int.gcd n m := Int.gcd_pos_of_ne_zero_left m np.ne'
  have dn : d ≠ 0 := by
    dsimp [d]
    exact_mod_cast gp.ne'
  have n' : (n/d)*d=n := Int.ediv_mul_cancel (Int.gcd_dvd_left ..)
  have m' : (m/d)*d=m := Int.ediv_mul_cancel (Int.gcd_dvd_right ..)
  obtain ⟨w,hw⟩ := h
  have eq : ((m/d)*k)*d=((n/d)*w)*d := calc
    _ = m*k := by linear_combination k*m'
    _ = n*w := hw
    _ = _ := by linear_combination -w*n'
  have red : n/d ∣ (m/d)*k := ⟨w,mul_right_cancel₀ dn eq⟩
  exact Int.dvd_of_dvd_mul_right_of_gcd_one red (Int.gcd_div_gcd_div_gcd gp)

private theorem cube_sub_dvd {c x y : ℤ} (h : c∣x-y) : c∣x^3-y^3 := by
  rw [show x^3-y^3=(x-y)*(x^2+x*y+y^2) by ring]
  exact dvd_mul_of_dvd_left h _

/-- The factor left after cancelling the mixed difference must divide the
interpolation residual and a quadratic norm. The squared width gcd supplies
a second divisibility of the norm at the ninth root. -/
theorem outer_cubic_divisibility {a R T z M p q k : ℤ} (rp : 0 < R)
    (mixed : M=a+R+T-z)
    (cube : a^3+z^3=(a+R)^3+(a+T)^3)
    (coupled : R*p-T*q=M*k) :
    let G : ℤ := Int.gcd R T
    let B := gcdQuot G M
    B ∣ k ∧ B ∣ M^2-3*a*M+3*a^2 ∧
      (Int.gcd B M : ℤ) ∣ 3*a^2 ∧
      gcdQuot (G^2) M ∣ (a+R+T)^2+(a+R+T)*z+z^2 := by
  let G : ℤ := Int.gcd R T
  let B := gcdQuot G M
  have Gp : 0<G := by
    dsimp [G]
    exact_mod_cast Int.gcd_pos_of_ne_zero_left T rp.ne'
  have ra : G∣R := Int.gcd_dvd_left R T
  have ta : G∣T := Int.gcd_dvd_right R T
  have kk : G∣M*k := by rw [←coupled]; exact dvd_sub (ra.mul_right _) (ta.mul_right _)
  have gx : G∣z^3-a^3 := by
    have r := cube_sub_dvd (show G∣(a+R)-a by convert ra using 1 <;> ring)
    have t := cube_sub_dvd (show G∣(a+T)-a by convert ta using 1 <;> ring)
    rw [show z^3-a^3=((a+R)^3-a^3)+((a+T)^3-a^3) by linear_combination cube]
    exact dvd_add r t
  have gj : G∣(a-M)^3-z^3 := by
    apply cube_sub_dvd
    rw [mixed,show a-(a+R+T-z)-z= -(R+T) by ring,dvd_neg]
    exact dvd_add ra ta
  have gn : G∣M*(M^2-3*a*M+3*a^2) := by
    have h := dvd_add gj gx
    rw [show ((a-M)^3-z^3)+(z^3-a^3)= -(M*(M^2-3*a*M+3*a^2)) by ring,dvd_neg] at h
    exact h
  have bn : B∣M^2-3*a*M+3*a^2 := gcdQuot_dvd Gp gn
  have factor : (Int.gcd B M : ℤ) ∣ 3*a^2 := by
    have hm := Int.gcd_dvd_right B M
    have hn := (Int.gcd_dvd_left B M).trans bn
    have e : (Int.gcd B M : ℤ)∣M^2-3*a*M :=
      by rw [sq]; exact dvd_sub (hm.mul_right _) (hm.mul_left _)
    rw [show 3*a^2=(M^2-3*a*M+3*a^2)-(M^2-3*a*M) by ring]
    exact dvd_sub hn e
  have square : G^2∣M*((a+R+T)^2+(a+R+T)*z+z^2) := by
    rw [show M*((a+R+T)^2+(a+R+T)*z+z^2)=3*R*T*(2*a+R+T) by
      rw [mixed]; linear_combination -cube]
    have h : G^2∣R*T := by rw [sq]; exact mul_dvd_mul ra ta
    rw [show 3*R*T*(2*a+R+T)=(R*T)*(3*(2*a+R+T)) by ring]
    exact h.mul_right _
  exact ⟨gcdQuot_dvd Gp kk,bn,factor,gcdQuot_dvd (pow_pos Gp 2) square⟩

/-- Removing the content of p,q can remove only the corresponding part
of M from the divisibility of the reduced cross product. -/
theorem reduced_cross_divisibility {R T M h P Q k : ℤ}
    (mp : 0 < M) (eq : h*(R*P-T*Q)=M*k) :
    ((Int.gcd R T : ℤ) ∣ R*P-T*Q) ∧ gcdQuot M h ∣ R*P-T*Q := by
  constructor
  · exact dvd_sub ((Int.gcd_dvd_left R T).mul_right _) ((Int.gcd_dvd_right R T).mul_right _)
  · exact gcdQuot_dvd mp ⟨k,eq⟩

/-- A nonzero reduced cross product has an explicit lattice floor.
A convergent-sized error requires the denominator to fit below this floor. -/
theorem approximation_barrier {R T M h P Q k : ℤ} (mp : 0<M) (qp : 0<Q)
    (eq : h*(R*P-T*Q)=M*k) (ne : R*P-T*Q ≠ 0)
    (small : Q*|R*P-T*Q|<R) :
    Q*max (Int.gcd R T : ℤ) (gcdQuot M h)<R := by
  obtain ⟨g,m⟩ := reduced_cross_divisibility mp eq
  have absD (d : ℤ) (h : d∣R*P-T*Q) : d∣|R*P-T*Q| := by
    rcases le_total 0 (R*P-T*Q) with ha | ha
    · simpa only [abs_of_nonneg ha] using h
    · simpa only [abs_of_nonpos ha,dvd_neg] using h
  have pos := abs_pos.mpr ne
  exact (mul_le_mul_of_nonneg_left (max_le
    (Int.le_of_dvd pos (absD _ g)) (Int.le_of_dvd pos (absD _ m))) qp.le).trans_lt small

#print axioms gcdQuot_dvd
#print axioms outer_cubic_divisibility
#print axioms reduced_cross_divisibility
#print axioms approximation_barrier

end OMA.SemiMagicCubes.WholeSquareInterpolationRank
