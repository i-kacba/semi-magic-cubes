import WholeSquareRelativeContentHeight

/-! Primitive content incidence improves the weighted height bound. -/
namespace OMA.SemiMagicCubes.WholeSquareRelativeContentIncidence

open ResearchClaims WholeSquarePrimitiveFiniteness WholeSquarePhysicalScale
open WholeSquareMixedCubicBand (transpose)
open WholeSquareRelativeContentHeight (numerator perpendicular_numerator)
open WholeSquareProfileContentInverse (lcm3 rowLCM colLCM)

abbrev I := Fin 3

private theorem scale_pos {g : Grid ℤ} (hg : g∈candidates) (i j : I) :
    0<rowScale g i ∧ 0<colScale g j ∧ 0<crossGcd g i j := by
  have h := Int.natAbs_pos.mpr (hg.1.2.1 i j).ne'
  rw [cell_factors hg.1 hg.2] at h
  simp only [Nat.pos_iff_ne_zero,mul_ne_zero_iff] at h ⊢
  exact ⟨h.1.1,h.1.2,h.2⟩

private theorem row_primitive {g : Grid ℤ} (hg : g∈candidates) :
    (rowScale g 2).gcd ((rowScale g 0).gcd (rowScale g 1))=1 := by
  by_contra h
  obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd h
  have ds (i : I) : p∣rowScale g i := by
    have d := Nat.dvd_gcd_iff.mp pd
    have d' := Nat.dvd_gcd_iff.mp d.2
    fin_cases i <;> first | exact d.1 | exact d'.1 | exact d'.2
  apply hg.2 p hp
  intro i j
  apply Int.dvd_natAbs.mp
  apply Int.natCast_dvd_natCast.mpr
  rw [cell_factors hg.1 hg.2]
  exact ((ds i).trans (dvd_mul_right _ _)).trans (dvd_mul_right _ _)

private theorem transpose_core (g : Grid ℤ) (i j : I) :
    crossGcd (transpose g) i j=crossGcd g j i := Nat.gcd_comm ..

private theorem endpoint_identity (a : I → ℕ)
    (prim : (a 2).gcd ((a 0).gcd (a 1))=1) :
    (numerator (a 2) (a 0)).lcm (numerator (a 2) (a 1))=a 2 := by
  unfold numerator
  rw [Nat.div_lcm_eq_div_gcd (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_left ..),
    show ((a 2).gcd (a 0)).gcd ((a 2).gcd (a 1)) = (a 2).gcd ((a 0).gcd (a 1)) by
      simp only [Nat.gcd_assoc,Nat.gcd_left_comm (a 0) (a 2),
        ←Nat.gcd_assoc (a 2) (a 2),Nat.gcd_self],
    prim,Nat.div_one]

/-- Retain any chosen directed numerator in the endpoint divisor. -/
theorem endpoint_selected (a : I → ℕ) (prim : (a 2).gcd ((a 0).gcd (a 1))=1)
    {i k : I} (ik : i<k) :
    ∃ s : I, a 2 ∣ numerator (a k) (a i)*numerator (a 2) (a s) := by
  have endpoints : a 2 ∣ numerator (a 2) (a 0)*numerator (a 2) (a 1) := by
    calc
      a 2 = _ := (endpoint_identity a prim).symm
      _ ∣ _ := Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)
  have first : a 2 ∣ numerator (a 1) (a 0)*numerator (a 2) (a 1) := by
    let x := (a 2).gcd (a 1)
    let y := (a 1).gcd (a 0)
    have xy : Nat.Coprime x y := by
      unfold x y Nat.Coprime
      rw [show ((a 2).gcd (a 1)).gcd ((a 1).gcd (a 0)) = (a 2).gcd ((a 0).gcd (a 1)) by
        rw [Nat.gcd_assoc,←Nat.gcd_assoc (a 1) (a 1) (a 0),Nat.gcd_self,
          Nat.gcd_comm (a 1) (a 0)]]
      exact prim
    have d : x∣numerator (a 1) (a 0) := by
      apply xy.dvd_of_dvd_mul_right
      unfold numerator
      change x∣a 1/y*y
      rw [Nat.div_mul_cancel (Nat.gcd_dvd_left ..)]
      exact Nat.gcd_dvd_right ..
    have ax : numerator (a 2) (a 1)*x=a 2 := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
    calc
      a 2 = x*numerator (a 2) (a 1) := ax.symm.trans (mul_comm ..)
      _ ∣ _ := Nat.mul_dvd_mul d (dvd_refl _)
  fin_cases i <;> fin_cases k <;> norm_num at ik
  · exact ⟨1,first⟩
  · exact ⟨1,endpoints⟩
  · refine ⟨0,?_⟩
    change a 2 ∣ numerator (a 2) (a 1)*numerator (a 2) (a 0)
    rw [mul_comm]
    exact endpoints

private theorem numerator_pos {a b : ℕ} (a0 : 0<a) : 0<numerator a b :=
  Nat.div_pos (Nat.gcd_le_left b a0) (Nat.gcd_pos_of_pos_left b a0)

/-- Using one reduced numerator from each axis saves two core powers. -/
theorem height_both_ratios {g : Grid ℤ} (hg : g∈candidates)
    {i k j l : I} (ik : i<k) (jl : j<l) {C : ℕ}
    (cap : ∀ a b, crossGcd g a b≤C) :
    (g 2 2).natAbs≤
      numerator (rowScale g k) (rowScale g i)^2 *
      numerator (colScale g l) (colScale g j)^2*C^3 := by
  let U := numerator (rowScale g k) (rowScale g i)
  let V := numerator (colScale g l) (colScale g j)
  have hgt := WholeSquareSixShiftShared.transposed hg
  obtain ⟨s,rs⟩ := endpoint_selected (rowScale g) (row_primitive hg) ik
  obtain ⟨t,ct⟩ := endpoint_selected (colScale g) (row_primitive hgt) jl
  have rr := perpendicular_numerator hgt jl 2 s
  rw [transpose_core] at rr
  have cc := perpendicular_numerator hg ik 2 t
  have Hr : rowScale g 2≤U*(V*C) :=
    (Nat.le_of_dvd (mul_pos (numerator_pos (scale_pos hg k 0).1)
        (numerator_pos (scale_pos hg 2 0).1)) rs).trans
      (Nat.mul_le_mul_left U (rr.le.trans (Nat.mul_le_mul_left V (cap s l))))
  have Hc : colScale g 2≤V*(U*C) :=
    (Nat.le_of_dvd (mul_pos (numerator_pos (scale_pos hg 0 l).2.1)
        (numerator_pos (scale_pos hg 0 2).2.1)) ct).trans
      (Nat.mul_le_mul_left V (cc.le.trans (Nat.mul_le_mul_left U (cap k t))))
  rw [cell_factors hg.1 hg.2]
  calc
    _ ≤ (U*(V*C))*(V*(U*C))*C := Nat.mul_le_mul (Nat.mul_le_mul Hr Hc) (cap 2 2)
    _ = _ := by dsimp [U,V]; ring

theorem height_one_ratio {g : Grid ℤ} (hg : g∈candidates)
    {i k : I} (ik : i<k) {C : ℕ} (cap : ∀ a b, crossGcd g a b≤C) :
    (g 2 2).natAbs≤numerator (rowScale g k) (rowScale g i)^4*C^5 := by
  let U := numerator (rowScale g k) (rowScale g i)
  let V := numerator (colScale g 1) (colScale g 0)
  have v : V≤U*C := (perpendicular_numerator hg ik 1 0).le.trans
    (Nat.mul_le_mul_left U (cap k 0))
  calc
    _ ≤ U^2*V^2*C^3 := height_both_ratios hg ik (by decide : (0:I)<1) cap
    _ ≤ U^2*(U*C)^2*C^3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left v _))
    _ = _ := by dsimp [U]; ring

theorem root_box_selected {g : Grid ℤ} (hg : g∈candidates) {B C : ℕ}
    (cap : ∀ i j, crossGcd g i j≤C)
    (pair : ∃ i k : I, i<k ∧ (numerator (rowScale g k) (rowScale g i)≤B ∨
      numerator (colScale g k) (colScale g i)≤B)) :
    ∀ i j, g i j∈Set.Icc (1:ℤ) ((B^4*C^5:ℕ):ℤ) := by
  obtain ⟨i,k,ik,hr|hc⟩ := pair
  all_goals
    have h : (g 2 2).natAbs≤B^4*C^5 := by
      first
      | exact (height_one_ratio hg ik cap).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hr _))
      | exact (height_one_ratio (WholeSquareSixShiftShared.transposed hg) ik
          (fun r s => (transpose_core g r s) ▸ cap s r)).trans
            (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hc _))
    have z : ((g 2 2).natAbs:ℤ)≤((B^4*C^5:ℕ):ℤ) := by exact_mod_cast h
    rw [Int.natAbs_of_nonneg (hg.1.2.1 2 2).le] at z
    intro a b
    exact ⟨hg.1.2.1 a b,((hg.1.2.2.1 a).monotone (Fin.le_last b)).trans
      (((hg.1.2.2.2.1 2).monotone (Fin.le_last a)).trans z)⟩

private theorem dvd_lcm3 (a : I → ℕ) (j : I) : a j∣lcm3 a := by
  unfold lcm3
  fin_cases j
  · exact Nat.dvd_lcm_left ..
  · exact (Nat.dvd_lcm_left ..).trans (Nat.dvd_lcm_right ..)
  · exact (Nat.dvd_lcm_right ..).trans (Nat.dvd_lcm_right ..)

private theorem lcm3_dvd {a : I → ℕ} {n : ℕ} (h : ∀ j, a j∣n) : lcm3 a∣n :=
  Nat.lcm_dvd (h 0) (Nat.lcm_dvd (h 1) (h 2))

def rowPairGcd (g : Grid ℤ) (i k : I) := (rowScale g i).gcd (rowScale g k)
def rowPairLcm (g : Grid ℤ) (i k : I) := (rowScale g i).lcm (rowScale g k)
def rowExcess (g : Grid ℤ) (i k : I) := rowLCM g / rowPairLcm g i k
def rowGap (g : Grid ℤ) (i k : I) := (g k 0^3-g i 0^3).natAbs
def rowGapQuotient (g : Grid ℤ) (i k : I) :=
  rowGap g i k / (rowPairGcd g i k * colLCM g)^3

private theorem factor_int {g : Grid ℤ} (hg : g∈candidates) (i j : I) :
    g i j=(rowScale g i:ℤ)*(colScale g j:ℤ)*(crossGcd g i j:ℤ) := by
  have en := congrArg (fun n : ℕ => (n:ℤ)) (cell_factors hg.1 hg.2 i j)
  simpa only [Int.natCast_mul,Int.natAbs_of_nonneg (hg.1.2.1 i j).le] using en

private theorem row_gap_at {g : Grid ℤ} (hg : g∈candidates) {i k : I} (ik : i<k) (j : I) :
    (rowGap g i k:ℤ)=g k j^3-g i j^3 := by
  have p := (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)) (hg.1.2.2.2.1 0 ik)
  unfold rowGap
  rw [Int.natAbs_of_nonneg (sub_nonneg.mpr p.le)]
  linarith only [AxialSearch.rectangle hg.1 i k 0 j]

theorem normalized_gap_eq {g : Grid ℤ} (hg : g∈candidates) {i k : I} (ik : i<k) :
    0<rowGapQuotient g i k ∧
      rowGap g i k=(rowPairGcd g i k*colLCM g)^3*rowGapQuotient g i k := by
  let t := rowPairGcd g i k
  have tp : 0<t := Nat.gcd_pos_of_pos_left _ (scale_pos hg i 0).1
  have ep : 0<colLCM g := by
    change 0<lcm3 (colScale g)
    unfold lcm3
    exact Nat.lcm_pos (scale_pos hg 0 0).2.1
      (Nat.lcm_pos (scale_pos hg 0 1).2.1 (scale_pos hg 0 2).2.1)
  have dg (j : I) : (t*colScale g j)^3∣rowGap g i k := by
    let x := rowScale g i/t*crossGcd g i j
    let y := rowScale g k/t*crossGcd g k j
    have d1 : x*t= rowScale g i*crossGcd g i j := by
      dsimp [x,t,rowPairGcd]
      rw [mul_right_comm,Nat.div_mul_cancel (Nat.gcd_dvd_left ..)]
    have d2 : y*t= rowScale g k*crossGcd g k j := by
      dsimp [y,t,rowPairGcd]
      rw [mul_right_comm,Nat.div_mul_cancel (Nat.gcd_dvd_right ..)]
    have fact (s : I) (w : ℕ) (hw : w*t=rowScale g s*crossGcd g s j) :
        g s j=(t:ℤ)*(colScale g j:ℤ)*w := by
      have hw' : (w:ℤ)*t=(rowScale g s:ℤ)*crossGcd g s j := by exact_mod_cast hw
      calc
        _ = ((rowScale g s:ℤ)*crossGcd g s j)*colScale g j := by rw [factor_int hg]; ring
        _ = _ := by rw [←hw']; ring
    have e : (rowGap g i k:ℤ)=((t:ℤ)*(colScale g j:ℤ))^3*((y:ℤ)^3-(x:ℤ)^3) := by
      rw [row_gap_at hg ik j,fact k y d2,fact i x d1]
      ring
    exact ⟨((y:ℤ)^3-(x:ℤ)^3).natAbs,by
      simpa only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] using congrArg Int.natAbs e⟩
  have all : (t*colLCM g)^3∣rowGap g i k := by
    have eq : lcm3 (fun j => (t*colScale g j)^3)=(t*colLCM g)^3 := by
      simp only [lcm3,colLCM,Nat.pow_lcm_pow,Nat.lcm_mul_left]
    rw [←eq]
    exact lcm3_dvd dg
  have z : 0<rowGap g i k := by
    apply Int.natAbs_pos.mpr
    exact (sub_pos.mpr ((Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)) (hg.1.2.2.2.1 0 ik))).ne'
  exact ⟨Nat.div_pos (Nat.le_of_dvd z all) (pow_pos (Nat.mul_pos tp ep) 3),
    (Nat.mul_div_cancel' all).symm⟩

private theorem pair_lcm_dvd (g : Grid ℤ) (i k : I) : rowPairLcm g i k∣rowLCM g :=
  Nat.lcm_dvd (dvd_lcm3 (rowScale g) i) (dvd_lcm3 (rowScale g) k)

private theorem excess_factor (g : Grid ℤ) (i k : I) :
    rowPairGcd g i k*rowLCM g=rowScale g i*rowScale g k*rowExcess g i k := by
  calc
    _ = rowPairGcd g i k*(rowExcess g i k*rowPairLcm g i k) := by
      rw [show rowExcess g i k*rowPairLcm g i k=rowLCM g from Nat.div_mul_cancel (pair_lcm_dvd g i k)]
    _ = (rowPairGcd g i k*rowPairLcm g i k)*rowExcess g i k := by ring
    _ = _ := by rw [rowPairGcd,rowPairLcm,Nat.gcd_mul_lcm]

def coreDefect (g : Grid ℤ) (i k j l : I) : ℤ :=
  ((crossGcd g i l:ℤ)*crossGcd g k j)^3-((crossGcd g i j:ℤ)*crossGcd g k l)^3

/-- Only line-content powers private to one of the omitted lines enter
the opposite core rectangle. The two exact gap quotients also survive. -/
theorem opposite_core_defect {g : Grid ℤ} (hg : g∈candidates)
    {i k j l : I} (ik : i<k) (jl : j<l) :
    coreDefect g i k j l =
      ((rowExcess g i k:ℤ)*rowExcess (transpose g) j l)^3 *
        (rowGapQuotient g i k:ℤ) * rowGapQuotient (transpose g) j l := by
  let gt := transpose g
  let s : ℤ := (rowScale g i:ℤ)*rowScale g k*colScale g j*colScale g l
  let R : ℤ := rowExcess g i k
  let S : ℤ := rowExcess gt j l
  let u : ℤ := rowGapQuotient g i k
  let v : ℤ := rowGapQuotient gt j l
  have hgt := WholeSquareSixShiftShared.transposed hg
  have sp : 0<s := by
    have di : 0<(rowScale g i:ℤ) := by exact_mod_cast (scale_pos hg i j).1
    have dk : 0<(rowScale g k:ℤ) := by exact_mod_cast (scale_pos hg k j).1
    have ej : 0<(colScale g j:ℤ) := by exact_mod_cast (scale_pos hg i j).2.1
    have el : 0<(colScale g l:ℤ) := by exact_mod_cast (scale_pos hg i l).2.1
    dsimp [s]; positivity
  have raw : s^3*coreDefect g i k j l=(rowGap g i k:ℤ)*rowGap gt j l := by
    have V := row_gap_at hg ik j
    have H := row_gap_at hgt jl i
    change (rowGap gt j l:ℤ)=g i l^3-g i j^3 at H
    rw [V,H]
    calc
      _ = (g i l*g k j)^3-(g i j*g k l)^3 := by
        rw [factor_int hg i l,factor_int hg k j,factor_int hg i j,factor_int hg k l]
        dsimp [s,coreDefect]; ring
      _ = _ := by
        rw [mul_pow,mul_pow]
        linear_combination -(g i j^3)*AxialSearch.rectangle hg.1 i k j l
  have a : (rowGap g i k:ℤ)=((rowPairGcd g i k:ℤ)*colLCM g)^3*u := by
    dsimp [u]
    exact_mod_cast (normalized_gap_eq hg ik).2
  have b : (rowGap gt j l:ℤ)=((rowPairGcd gt j l:ℤ)*colLCM gt)^3*v := by
    dsimp [v]
    exact_mod_cast (normalized_gap_eq hgt jl).2
  have ax : (rowPairGcd g i k:ℤ)*rowLCM g=(rowScale g i:ℤ)*rowScale g k*R := by
    dsimp [R]
    exact_mod_cast excess_factor g i k
  have bx : (rowPairGcd gt j l:ℤ)*colLCM g=(colScale g j:ℤ)*colScale g l*S := by
    dsimp [S]
    have h := excess_factor gt j l
    change rowPairGcd gt j l*colLCM g=colScale g j*colScale g l*rowExcess gt j l at h
    exact_mod_cast h
  have swap : colLCM gt=rowLCM g := rfl
  change coreDefect g i k j l=(R*S)^3*u*v
  apply mul_left_cancel₀ (pow_pos sp 3).ne'
  rw [raw,a,b,swap]
  calc
    _ = (((rowPairGcd g i k:ℤ)*rowLCM g)*((rowPairGcd gt j l:ℤ)*colLCM g))^3*u*v := by ring
    _ = _ := by rw [ax,bx]; dsimp [s]; ring

/-- The factor left after the opposite (2\times2) rectangle has stripped
all content powers private to its omitted line. -/
def sharedEndpoint (g : Grid ℤ) := (rowScale g 2).gcd (rowPairLcm g 0 1)

theorem shared_endpoint_factors {g : Grid ℤ} (hg : g∈candidates) :
    sharedEndpoint g = (rowScale g 2).gcd (rowScale g 0) *
      (rowScale g 2).gcd (rowScale g 1) := by
  let a := rowScale g 0
  let b := rowScale g 1
  let d := rowScale g 2
  have pa : 0<a := (scale_pos hg 0 0).1
  have pb : 0<b := (scale_pos hg 1 0).1
  have pd : 0<d := (scale_pos hg 2 0).1
  have da := (Nat.gcd_pos_of_pos_left a pd).ne'
  have db := (Nat.gcd_pos_of_pos_left b pd).ne'
  change d.gcd (a.lcm b)=d.gcd a*d.gcd b
  apply Nat.eq_of_factorization_eq (Nat.gcd_pos_of_pos_left _ pd).ne' (mul_ne_zero da db)
  intro p
  have prim : d.gcd (a.gcd b)=1 := row_primitive hg
  have v := congrArg (fun n : ℕ => n.factorization p) prim
  rw [Nat.factorization_gcd pd.ne' (Nat.gcd_pos_of_pos_left b pa).ne',
    Nat.factorization_gcd pa.ne' pb.ne',Finsupp.inf_apply,Finsupp.inf_apply,
    Nat.factorization_one,Finsupp.zero_apply] at v
  rw [Nat.factorization_gcd pd.ne' (Nat.lcm_ne_zero pa.ne' pb.ne'),
    Nat.factorization_lcm pa.ne' pb.ne',Nat.factorization_mul da db,
    Nat.factorization_gcd pd.ne' pa.ne',Nat.factorization_gcd pd.ne' pb.ne',
    Finsupp.inf_apply,Finsupp.sup_apply,Finsupp.add_apply,Finsupp.inf_apply,Finsupp.inf_apply]
  change min _ (max _ _)= min _ _ + min _ _
  change min _ (min _ _)=0 at v
  omega

theorem shared_endpoints_coprime {g : Grid ℤ} (hg : g∈candidates) :
    (sharedEndpoint g).Coprime (sharedEndpoint (transpose g)) :=
  ((WholeSquareArrangementCross.cross_contents_coprime hg.1 hg.2 2 2).coprime_dvd_left
    (Nat.gcd_dvd_left ..)).coprime_dvd_right (Nat.gcd_dvd_left ..)

private theorem endpoint_excess_factor {g : Grid ℤ} (hg : g∈candidates) :
    sharedEndpoint g * rowExcess g 0 1 = rowScale g 2 := by
  let L := rowPairLcm g 0 1
  let a := rowScale g 2
  have lp : 0<L := Nat.lcm_pos (scale_pos hg 0 0).1 (scale_pos hg 1 0).1
  have dl : rowLCM g=L.lcm a := by
    simp only [L,a,rowPairLcm,rowLCM,lcm3,Nat.lcm_assoc]
  have e : rowExcess g 0 1 * L=rowLCM g := Nat.div_mul_cancel (pair_lcm_dvd g 0 1)
  apply Nat.eq_of_mul_eq_mul_right lp
  calc
    _ = sharedEndpoint g * rowLCM g := by rw [mul_assoc,e]
    _ = a*L := by
      rw [dl,sharedEndpoint,Nat.lcm_comm L a]
      exact Nat.gcd_mul_lcm a L
    _ = _ := rfl

theorem height_shared_endpoints {g : Grid ℤ} (hg : g∈candidates) :
    (g 2 2).natAbs^3 * rowGapQuotient g 0 1 * rowGapQuotient (transpose g) 0 1 <
      (sharedEndpoint g * sharedEndpoint (transpose g) *
        crossGcd g 2 2 * crossGcd g 0 1 * crossGcd g 1 0)^3 := by
  let gt := transpose g
  let W := sharedEndpoint g * sharedEndpoint gt * crossGcd g 2 2
  let P := rowExcess g 0 1 * rowExcess gt 0 1
  let u := rowGapQuotient g 0 1
  let v := rowGapQuotient gt 0 1
  let A := crossGcd g 0 1*crossGcd g 1 0
  have hgt := WholeSquareSixShiftShared.transposed hg
  have wp : 0<W := by
    have a : 0<sharedEndpoint g := Nat.gcd_pos_of_pos_left _ (scale_pos hg 2 2).1
    have b : 0<sharedEndpoint gt := Nat.gcd_pos_of_pos_left _ (scale_pos hgt 2 2).1
    exact Nat.mul_pos (Nat.mul_pos a b) (scale_pos hg 2 2).2.2
  have z : (g 2 2).natAbs = W*P := by
    have a := endpoint_excess_factor hg
    have b := endpoint_excess_factor hgt
    change sharedEndpoint gt*rowExcess gt 0 1=colScale g 2 at b
    rw [cell_factors hg.1 hg.2,←a,←b]
    dsimp [W,P]; ring
  have e : ((P:ℤ)^3*u*v)<(A:ℤ)^3 := by
    have id := opposite_core_defect hg (by decide : (0:I)<1) (by decide : (0:I)<1)
    have lo : 0<(crossGcd g 0 0:ℤ)*crossGcd g 1 1 := by
      exact mul_pos (by exact_mod_cast (scale_pos hg 0 0).2.2)
        (by exact_mod_cast (scale_pos hg 1 1).2.2)
    have defn : (P:ℤ)^3*u*v=coreDefect g 0 1 0 1 := by
      simpa only [P,u,v,gt,Int.natCast_mul] using id.symm
    rw [defn]
    dsimp [coreDefect,A]
    exact sub_lt_self _ (pow_pos lo 3)
  have f : P^3*u*v<A^3 := by exact_mod_cast e
  change (g 2 2).natAbs^3*u*v<
    (sharedEndpoint g*sharedEndpoint gt*crossGcd g 2 2*crossGcd g 0 1*crossGcd g 1 0)^3
  calc
    _ = W^3*(P^3*u*v) := by rw [z]; ring
    _ < W^3*A^3 := Nat.mul_lt_mul_of_pos_left f (pow_pos wp 3)
    _ = _ := by dsimp [W,A]; ring

theorem height_shared_cap {g : Grid ℤ} (hg : g∈candidates) {C : ℕ}
    (cap : ∀ i j, crossGcd g i j≤C) :
    (g 2 2).natAbs < sharedEndpoint g*sharedEndpoint (transpose g)*C^3 := by
  have ap := (normalized_gap_eq hg (by decide : (0:I)<1)).1
  have bp := (normalized_gap_eq (WholeSquareSixShiftShared.transposed hg)
    (by decide : (0:I)<1)).1
  have a := height_shared_endpoints hg
  have z : (g 2 2).natAbs^3 <
      (sharedEndpoint g*sharedEndpoint (transpose g)*
        crossGcd g 2 2*crossGcd g 0 1*crossGcd g 1 0)^3 := by
    simpa only [Nat.succ_eq_add_one,Nat.zero_add,mul_one] using
      (Nat.mul_le_mul (Nat.mul_le_mul (le_refl ((g 2 2).natAbs^3)) ap) bp).trans_lt a
  have h := (pow_lt_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : (3:ℕ)≠0)).mp z
  calc
    _ < _ := h
    _ ≤ _ := by
      simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using
        Nat.mul_le_mul_left (sharedEndpoint g*sharedEndpoint (transpose g))
          (Nat.mul_le_mul (cap 2 2) (Nat.mul_le_mul (cap 0 1) (cap 1 0)))

def rowComplement (g : Grid ℤ) (i : I) := rowLCM g / rowScale g i

private theorem rowLCM_dvd_horizontal {g : Grid ℤ} (hg : g∈candidates) (i j k : I) :
    (rowLCM g:ℤ)^3 ∣ g i k^3-g i j^3 := by
  have f {a b : I} (ab : a<b) : (rowLCM g:ℤ)^3∣g i b^3-g i a^3 := by
    let gt := transpose g
    have hgt := WholeSquareSixShiftShared.transposed hg
    have at_i := row_gap_at hgt ab i
    change (rowGap gt a b:ℤ) = g i b^3 - g i a^3 at at_i
    have z : (rowGap gt a b:ℤ) =
        ((rowPairGcd gt a b:ℤ)*rowLCM g)^3*(rowGapQuotient gt a b:ℤ) := by
      exact_mod_cast (normalized_gap_eq hgt ab).2
    refine ⟨(rowPairGcd gt a b:ℤ)^3*(rowGapQuotient gt a b:ℤ),?_⟩
    rw [←at_i,z]
    ring
  rcases lt_trichotomy j k with h|h|h
  · exact f h
  · rw [h,sub_self]; exact dvd_zero _
  · rw [←neg_sub]
    exact dvd_neg.mpr (f h)

/-- A prime occurring more deeply in another row cannot occur in any
core of this row. The same assertion holds with rows and columns exchanged. -/
theorem core_coprime_row_complement {g : Grid ℤ} (hg : g∈candidates) (i j : I) :
    (crossGcd g i j).Coprime (rowComplement g i) := by
  let d := rowScale g i
  let w (k : I) := colScale g k*crossGcd g i k
  have dp : 0<d := (scale_pos hg i j).1
  by_contra absent
  obtain ⟨p,hp,hpv⟩ := Nat.exists_prime_and_dvd absent
  obtain ⟨pc,pr⟩ := Nat.dvd_gcd_iff.mp hpv
  change p∣rowLCM g/d at pr
  have rd : d∣rowLCM g := dvd_lcm3 (rowScale g) i
  have pd : d*p∣rowLCM g := by
    calc
      d*p ∣ d*(rowLCM g/d) := Nat.mul_dvd_mul_left _ pr
      _ = rowLCM g := Nat.mul_div_cancel' rd
  have wi (k : I) : g i k=(d:ℤ)*(w k:ℤ) := by
    dsimp [d,w]; rw [factor_int hg]; ring
  have pv (k : I) : p∣w k := by
    have a : (p:ℤ)∣(w j:ℤ) := Int.natCast_dvd_natCast.mpr (pc.mul_left _)
    have b : ((d:ℤ)*p)^3∣g i k^3-g i j^3 :=
      (pow_dvd_pow_of_dvd (by exact_mod_cast pd) 3).trans (rowLCM_dvd_horizontal hg i j k)
    rw [wi k,wi j,mul_pow,mul_pow,mul_pow,←mul_sub] at b
    have cd := Int.dvd_of_mul_dvd_mul_left (pow_ne_zero 3 (by exact_mod_cast dp.ne')) b
    have pw : (p:ℤ)∣(w k:ℤ)^3 := by
      have s := dvd_add cd (pow_dvd_pow_of_dvd a 3)
      rw [sub_add_cancel] at s
      exact (dvd_pow_self _ (by decide : 3≠0)).trans s
    exact Int.natCast_dvd_natCast.mp ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow pw)
  have dvd (k : I) : d*p∣(g i k).natAbs := by
    rw [cell_factors hg.1 hg.2,mul_assoc]
    exact Nat.mul_dvd_mul_left _ (pv k)
  have d2 : d*p∣d := Nat.dvd_gcd (dvd 0) (Nat.dvd_gcd (dvd 1) (dvd 2))
  have small := Nat.le_of_dvd dp d2
  have pp := Nat.le_of_mul_le_mul_left (by simpa only [mul_one] using small : d*p≤d*1) dp
  have large := hp.two_le
  omega

theorem core_coprime_complements {g : Grid ℤ} (hg : g∈candidates) (i j : I) :
    (crossGcd g i j).Coprime (rowComplement g i*rowComplement (transpose g) j) := by
  have row := core_coprime_row_complement hg i j
  have col := core_coprime_row_complement (WholeSquareSixShiftShared.transposed hg) j i
  rw [transpose_core] at col
  exact row.mul_right col

/-- Incidence constraints on the contents alone do not control the
duplicated endpoint factors, even at two unit chosen numerators. -/
theorem incidence_only_control (n : ℕ) :
    let a : I → ℕ := ![n,1,n]
    let b : I → ℕ := ![n+1,1,n+1]
    (∀ i j, (a i).Coprime (b j)) ∧
      (a 2).gcd ((a 0).gcd (a 1))=1 ∧ (b 2).gcd ((b 0).gcd (b 1))=1 ∧
      numerator (a 1) (a 0)=1 ∧ numerator (b 1) (b 0)=1 ∧
      (a 2).gcd ((a 0).lcm (a 1)) * (b 2).gcd ((b 0).lcm (b 1))=n*(n+1) := by
  dsimp only
  refine ⟨?_,?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp
  · simp [numerator]

/-- The synchronized gap quotient strengthens the perpendicular estimate
at each individual core. -/
theorem perpendicular_numerator_with_gap {g : Grid ℤ} (hg : g∈candidates)
    {i k : I} (ik : i<k) (j l : I) :
    numerator (colScale g j) (colScale g l)^3*rowGapQuotient g i k <
      (numerator (rowScale g k) (rowScale g i)*crossGcd g k l)^3 := by
  let t := rowPairGcd g i k
  let a := colScale g j
  let b := colScale g l
  let U := numerator (rowScale g k) (rowScale g i)
  let V := numerator a b
  let u := rowGapQuotient g i k
  have ap : 0<a := (scale_pos hg i j).2.1
  have bp : 0<b := (scale_pos hg i l).2.1
  have tp : 0<t := Nat.gcd_pos_of_pos_left _ (scale_pos hg i l).1
  have eq : b*V=a.lcm b := by
    let x := a.gcd b
    have xp : 0<x := Nat.gcd_pos_of_pos_left _ ap
    have xv : x*V=a := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
    apply Nat.eq_of_mul_eq_mul_left xp
    calc
      _ = b*(x*V) := by ring
      _ = a*b := by rw [xv,mul_comm]
      _ = _ := (Nat.gcd_mul_lcm ..).symm
  have lc : b*V≤colLCM g := by
    rw [eq]
    exact Nat.le_of_dvd
      (Nat.lcm_pos (scale_pos hg i 0).2.1
        (Nat.lcm_pos (scale_pos hg i 1).2.1 (scale_pos hg i 2).2.1))
      (Nat.lcm_dvd (dvd_lcm3 (colScale g) j) (dvd_lcm3 (colScale g) l))
  have fact : t*U=rowScale g k := by
    dsimp [t,U,numerator,rowPairGcd]
    rw [Nat.gcd_comm (rowScale g i) (rowScale g k)]
    exact Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have zg : (g k l).natAbs=(t*b)*(U*crossGcd g k l) := by
    rw [cell_factors hg.1 hg.2]
    calc
      _ = (t*U)*b*crossGcd g k l := by rw [fact]
      _ = _ := by ring
  have gr : rowGap g i k < (g k l).natAbs^3 := by
    have z := row_gap_at hg ik l
    have lo := pow_pos (hg.1.2.1 i l) 3
    have h : (rowGap g i k:ℤ)<((g k l).natAbs:ℤ)^3 := by
      rw [z,Int.natAbs_of_nonneg (hg.1.2.1 k l).le]
      exact sub_lt_self _ lo
    exact_mod_cast h
  change V^3*u<(U*crossGcd g k l)^3
  apply Nat.lt_of_mul_lt_mul_left (a:=(t*b)^3)
  calc
    _ = (t*(b*V))^3*u := by ring
    _ ≤ (t*colLCM g)^3*u := Nat.mul_le_mul_right _
      (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ lc) _)
    _ = rowGap g i k := (normalized_gap_eq hg ik).2.symm
    _ < (g k l).natAbs^3 := gr
    _ = _ := by rw [zg,mul_pow]

/-- Keep the three actual cores and both positive gap quotients. -/
theorem height_both_ratios_with_gaps {g : Grid ℤ} (hg : g∈candidates)
    {i k j l : I} (ik : i<k) (jl : j<l) :
    ∃ a b : I,
      (g 2 2).natAbs^3*rowGapQuotient g i k*rowGapQuotient (transpose g) j l <
      (numerator (rowScale g k) (rowScale g i)^2 *
        numerator (colScale g l) (colScale g j)^2 *
        crossGcd g k b*crossGcd g a l*crossGcd g 2 2)^3 := by
  let U := numerator (rowScale g k) (rowScale g i)
  let V := numerator (colScale g l) (colScale g j)
  let u := rowGapQuotient g i k
  let v := rowGapQuotient (transpose g) j l
  have hgt := WholeSquareSixShiftShared.transposed hg
  obtain ⟨a,da⟩ := endpoint_selected (rowScale g) (row_primitive hg) ik
  obtain ⟨b,eb⟩ := endpoint_selected (colScale g) (row_primitive hgt) jl
  have h := perpendicular_numerator_with_gap hgt jl 2 a
  rw [transpose_core] at h
  have h' := perpendicular_numerator_with_gap hg ik 2 b
  have up : 0<U := numerator_pos (scale_pos hg k 0).1
  have vp : 0<V := numerator_pos (scale_pos hg 0 l).2.1
  have row : (rowScale g 2)^3*v < (U*V*crossGcd g a l)^3 := by
    have d := Nat.le_of_dvd (Nat.mul_pos up (numerator_pos (scale_pos hg 2 0).1)) da
    calc
      _ ≤ (U*numerator (rowScale g 2) (rowScale g a))^3*v :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left d _)
      _ = U^3*(numerator (rowScale g 2) (rowScale g a)^3*v) := by ring
      _ < U^3*(V*crossGcd g a l)^3 := Nat.mul_lt_mul_of_pos_left h (pow_pos up 3)
      _ = _ := by ring
  have col : (colScale g 2)^3*u < (V*U*crossGcd g k b)^3 := by
    have d := Nat.le_of_dvd (Nat.mul_pos vp (numerator_pos (scale_pos hg 0 2).2.1)) eb
    calc
      _ ≤ (V*numerator (colScale g 2) (colScale g b))^3*u :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left d _)
      _ = V^3*(numerator (colScale g 2) (colScale g b)^3*u) := by ring
      _ < V^3*(U*crossGcd g k b)^3 := Nat.mul_lt_mul_of_pos_left h' (pow_pos vp 3)
      _ = _ := by ring
  have p := mul_lt_mul'' row col (Nat.zero_le _) (Nat.zero_le _)
  have q := Nat.mul_lt_mul_of_pos_right p (pow_pos (scale_pos hg 2 2).2.2 3)
  refine ⟨a,b,?_⟩
  change (g 2 2).natAbs^3*u*v<
    (U^2*V^2*crossGcd g k b*crossGcd g a l*crossGcd g 2 2)^3
  rw [cell_factors hg.1 hg.2]
  calc
    _ = ((rowScale g 2)^3*v*((colScale g 2)^3*u))*crossGcd g 2 2^3 := by ring
    _ < ((U*V*crossGcd g a l)^3*((V*U*crossGcd g k b)^3))*crossGcd g 2 2^3 := q
    _ = _ := by ring

theorem height_one_ratio_with_gaps {g : Grid ℤ} (hg : g∈candidates)
    {i k j l : I} (ik : i<k) (jl : j<l) {C : ℕ}
    (cap : ∀ a b, crossGcd g a b≤C) :
    (g 2 2).natAbs^3*rowGapQuotient g i k^3*rowGapQuotient (transpose g) j l <
      numerator (rowScale g k) (rowScale g i)^12*C^15 := by
  let U := numerator (rowScale g k) (rowScale g i)
  let V := numerator (colScale g l) (colScale g j)
  let u := rowGapQuotient g i k
  let v := rowGapQuotient (transpose g) j l
  obtain ⟨a,b,h⟩ := height_both_ratios_with_gaps hg ik jl
  have pq : U^2*V^2*crossGcd g k b*crossGcd g a l*crossGcd g 2 2 ≤ U^2*V^2*C^3 := by
    calc
      _ ≤ U^2*V^2*C*C*C :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (cap k b)) (cap a l)) (cap 2 2)
      _ = _ := by ring
  have h₁ : (g 2 2).natAbs^3*u*v<(U^2*V^2*C^3)^3 :=
    h.trans_le (Nat.pow_le_pow_left pq 3)
  have h₂ : V^3*u≤(U*C)^3 :=
    (perpendicular_numerator_with_gap hg ik l j).le.trans
      (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (cap k j)) 3)
  have up : 0<u := (normalized_gap_eq hg ik).1
  change (g 2 2).natAbs^3*u^3*v<U^12*C^15
  calc
    _ = ((g 2 2).natAbs^3*u*v)*u^2 := by ring
    _ < (U^2*V^2*C^3)^3*u^2 := Nat.mul_lt_mul_of_pos_right h₁ (pow_pos up 2)
    _ = U^6*(V^3*u)^2*C^9 := by ring
    _ ≤ U^6*((U*C)^3)^2*C^9 := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₂ 2))
    _ = _ := by ring

#print axioms endpoint_selected
#print axioms height_one_ratio_with_gaps
#print axioms perpendicular_numerator_with_gap
#print axioms height_both_ratios_with_gaps
#print axioms normalized_gap_eq
#print axioms opposite_core_defect
#print axioms shared_endpoint_factors
#print axioms shared_endpoints_coprime
#print axioms height_shared_endpoints
#print axioms height_shared_cap
#print axioms core_coprime_row_complement
#print axioms core_coprime_complements
#print axioms incidence_only_control
#print axioms height_both_ratios
#print axioms height_one_ratio
#print axioms root_box_selected

end OMA.SemiMagicCubes.WholeSquareRelativeContentIncidence
