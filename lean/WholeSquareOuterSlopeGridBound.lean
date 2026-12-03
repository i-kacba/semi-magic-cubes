import WholeSquareOuterSlopeGrid

/-! A wholly integral fallback bound for canonical outer denominators. -/
namespace OMA.SemiMagicCubes.WholeSquareOuterSlopeGridBound

open ResearchClaims PrimitiveRoots WholeSquareOuterSlopeCertificate WholeSquareOuterSlopeGrid

theorem perimeter_bound {H V N Z : ℤ} (x : Perimeter H V N Z)
    (HN : H≤N) (VN : V≤N) : 4*Z≤59049*N^130 := by
  obtain ⟨A,C,u,v,p,r,a,c,ap,ac,up,vp,⟨rp,rt,ph⟩,⟨cp,ct,av⟩,prim,o,h,f,scale⟩ := x
  have Hp := rp.trans (rt.trans ph)
  have Vp := cp.trans (ct.trans av)
  have Np := Hp.trans_le HN
  have h' : horizontal p H r H A C u v=0 := by
    unfold horizontal
    linear_combination H^3*h
  have f' : vertical a V c V A C u v=0 := by
    unfold vertical
    linear_combination V^3*f
  have cap := WholeSquareOuterSlopeCertifiedHeight.primitive_corner_height ap ac up vp
    rp Hp (rt.trans ph) ph (mul_lt_mul_of_pos_right rt Hp) cp Vp (ct.trans av)
    (by simpa only [mul_comm V c,mul_comm V a] using mul_lt_mul_of_pos_right ct Vp)
    prim o h' f'
  have sn : 0≤r*(H-r)*(r^2-r*H+H^2) := by
    have rr : 0≤r^2-r*H+H^2 := by nlinarith only [sq_nonneg (H-r),mul_nonneg rp.le Hp.le]
    exact mul_nonneg (mul_nonneg rp.le (sub_nonneg.mpr (rt.trans ph).le)) rr
  have k1 : ((r*H^3*sideFactor r H).natAbs:ℤ)≤H^7 := by
    have eq : r*H^3*sideFactor r H = -(H^3*(r*(H-r)*(r^2-r*H+H^2))) := by
      unfold sideFactor
      ring
    rw [eq,Int.natAbs_neg,Int.natAbs_of_nonneg (mul_nonneg (pow_nonneg Hp.le _) sn)]
    have rr : r^2-r*H+H^2≤H^2 := by
      nlinarith only [mul_nonneg rp.le (sub_nonneg.mpr (rt.trans ph).le)]
    calc
      _ ≤ H^3*(H*H*H^2) := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg Hp.le 3)
        apply mul_le_mul _ rr (by nlinarith only [sq_nonneg (H-r),mul_nonneg rp.le Hp.le]) (by positivity)
        exact mul_le_mul (rt.trans ph).le (sub_le_self _ rp.le)
          (sub_nonneg.mpr (rt.trans ph).le) Hp.le
      _ = _ := by ring
  have k2 : ((slopeCoeff p H r H).natAbs:ℤ)≤9*H^6 := by
    have eq : slopeCoeff p H r H=9*H^5*(p-r) := by unfold slopeCoeff; ring
    rw [eq,Int.natAbs_of_nonneg (by positivity)]
    calc _ ≤ 9*H^5*H := by gcongr; omega
      _ = _ := by ring
  have coeff (m n : ℤ) (hm : 0 ≤ m) (hn : 0 ≤ n) (hmV : m ≤ V) (hnV : n ≤ V) :
      ((V^3*m^3-V^3*n^3).natAbs:ℤ)≤V^6 := by
    have hm' : 0≤V^3*m^3 := by positivity
    have hn' : 0≤V^3*n^3 := by positivity
    have b₁ : V^3*m^3≤V^6 := by
      calc _ ≤ V^3*V^3 := by gcongr
        _ = _ := by ring
    have b₂ : V^3*n^3≤V^6 := by
      calc _ ≤ V^3*V^3 := by gcongr
        _ = _ := by ring
    rw [Int.natCast_natAbs,abs_le]
    constructor <;> linarith
  have l : ((leftCoeff a V c V).natAbs:ℤ)≤V^6 :=
    coeff (V-a) (V-c) (by omega) (by omega) (by omega) (by omega)
  have r' : ((rightCoeff a V c V).natAbs:ℤ)≤V^6 :=
    coeff a c (by omega) (by omega) (by omega) (by omega)
  have bound : ((budget p H r H a V c V).natAbs:ℤ)≤6561*H^31*V^96 := by
    unfold budget
    rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_mul]
    simp only [Int.natAbs_pow,Nat.cast_mul,Nat.cast_pow]
    calc _ ≤ H^7*(9*H^6)^4*(V^6)^8*(V^6)^8 := by gcongr
      _ = _ := by ring
  have s : H*H+4*V*V+4≤9*N^2 := by
    have hN : H^2≤N^2 := by gcongr
    have vN : V^2≤N^2 := by gcongr
    have one : 1≤N^2 := one_le_pow₀ (by omega : 1≤N)
    nlinarith only [hN,vN,one]
  calc
    4*Z ≤ 4*(N*(C+v)) := by gcongr
    _ = N*(4*(C+v)) := by ring
    _ ≤ N*((H*H+4*V*V+4)*((budget p H r H a V c V).natAbs:ℤ)) :=
      mul_le_mul_of_nonneg_left cap Np.le
    _ ≤ N*(9*N^2*(6561*N^31*N^96)) := by
      gcongr
      exact bound.trans (by gcongr)
    _ = _ := by ring

/-- A bound for the full primitive grid from its own canonical slope denominators. -/
theorem whole_grid_fallback {g : Grid ℤ} (hg : SortedRootGrid g) (hp : Primitive g) :
    4*g 2 2≤59049*(outerDen g : ℤ)^130 := by
  obtain ⟨x⟩ := normalized_perimeter hg hp
  have H := Nat.lcm_pos (rowSlope g 0).den_pos (rowSlope g 2).den_pos
  have V := Nat.lcm_pos (colSlope g 0).den_pos (colSlope g 2).den_pos
  have N : 0<outerDen g := Nat.lcm_pos H V
  apply perimeter_bound x
  · exact_mod_cast Nat.le_of_dvd N (Nat.dvd_lcm_left (horizontalDen g) (verticalDen g))
  · exact_mod_cast Nat.le_of_dvd N (Nat.dvd_lcm_right (horizontalDen g) (verticalDen g))

#print axioms perimeter_bound
#print axioms whole_grid_fallback

end OMA.SemiMagicCubes.WholeSquareOuterSlopeGridBound
