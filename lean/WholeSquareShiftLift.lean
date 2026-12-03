import WholeSquareShiftCurve

/-! Exact rational lifting in the nonzero affine chart of the genus-two quotient. -/
namespace OMA.SemiMagicCubes.WholeSquareShiftLift

open CubeProgressions ThreeRationalTranslates WholeSquareShiftCurve

def startOf (h X Y : ℚ) : ℚ := (Y+X^3-h)/2

theorem on_chart {h k X Y : ℚ} : Sextic h k X Y ↔ QuotientAt h k (startOf h X Y) X := by
  have inv : 2*startOf h X Y+h-X^3=Y := by unfold startOf; ring
  simpa only [inv] using (sextic_iff (h:=h) (k:=k) (t:=startOf h X Y) (u:=X))

/-- The two Kummer values suffice, including rational roots with denominators. -/
theorem lift_iff_two_cubes {h k t X : ℚ} (point : QuotientAt h k t X) (xn : X ≠ 0)
    (last : t+k ≠ 0) :
    (∃ u v w : ℚ, u^3=t ∧ v^3=t+h ∧ w^3=t+k ∧ w≠0 ∧ X*w=u*v) ↔
      CubeValue t ∧ CubeValue (t+h) := by
  constructor
  · rintro ⟨u,v,w,hu,hv,_,_,_⟩
    exact ⟨⟨u,hu⟩,⟨v,hv⟩⟩
  · rintro ⟨⟨u,hu⟩,⟨v,hv⟩⟩
    have hw : (u*v/X)^3=t+k := by
      rw [div_pow,mul_pow,hu,hv]
      exact (div_eq_iff (pow_ne_zero 3 xn)).mpr (point.trans (mul_comm _ _))
    refine ⟨u,v,u*v/X,hu,hv,hw,?_,?_⟩
    · intro z; rw [z,zero_pow (by decide : 3 ≠ 0)] at hw; exact last hw.symm
    · field_simp

theorem positive_start_iff {h k X Y : ℚ} (point : Sextic h k X Y) (xn : X≠0)
    (pos : 0<startOf h X Y) (kn : startOf h X Y+k≠0) :
    startOf h X Y ∈ starts h k ↔ CubeValue (startOf h X Y) ∧ CubeValue (startOf h X Y+h) := by
  constructor
  · intro s; exact ⟨s.2.1,s.2.2.1⟩
  · intro cubes
    obtain ⟨u,v,w,hu,hv,hw,_,_⟩ := (lift_iff_two_cubes (on_chart.mp point) xn kn).2 cubes
    exact ⟨pos,⟨u,hu⟩,⟨v,hv⟩,⟨w,hw⟩⟩

theorem shift_denominator {s u : ℚ} {n : ℕ} (e : u^3 = s+(n:ℚ)) : s.den = u.den^3 := by
  simpa only [Rat.den_pow,Rat.add_natCast_den] using (congrArg Rat.den e).symm

theorem seed_points :
    Sextic 721 35929 (6/11) (980731/1331) ∧ startOf 721 (6/11) (980731/1331)=8 ∧
    Sextic 721 35929 (120/17) (34977023/4913) ∧ startOf 721 (120/17) (34977023/4913)=3375 ∧
    (8:ℚ) ∈ starts 721 35929 ∧ (3375:ℚ) ∈ starts 721 35929 := by
  refine ⟨?_,?_,?_,?_,⟨by norm_num,⟨2,by norm_num⟩,⟨9,by norm_num⟩,⟨33,by norm_num⟩⟩,
    ⟨by norm_num,⟨15,by norm_num⟩,⟨16,by norm_num⟩,⟨34,by norm_num⟩⟩⟩ <;>
    norm_num [Sextic,startOf]

theorem seed_coefficients :
    4*(35929:ℚ)-2*721=142274 ∧ (721:ℚ)^2=519841 ∧ (3375:ℚ)-8=3367 := by norm_num

/-- A third positive start is enough; the existing rational-grid theorem
clears denominators and proves distinctness of all nine cube values. -/
theorem solution_of_third_start {t : ℚ} (mem : t ∈ starts 721 35929) (a : t≠8) (b : t≠3375) :
    type_of% @MagicSquares.exists_semi_magic_square_cubes := by
  apply official_iff_three_starts.mpr
  refine ⟨721,35929,by norm_num,by norm_num,![8,3375,t],?_,?_⟩
  · intro i j he; fin_cases i <;> fin_cases j <;> norm_num at * <;> simp_all
  · intro i
    fin_cases i
    · exact seed_points.2.2.2.2.1
    · exact seed_points.2.2.2.2.2
    · exact mem

#print axioms on_chart
#print axioms lift_iff_two_cubes
#print axioms positive_start_iff
#print axioms shift_denominator
#print axioms seed_points
#print axioms seed_coefficients
#print axioms solution_of_third_start

end OMA.SemiMagicCubes.WholeSquareShiftLift
