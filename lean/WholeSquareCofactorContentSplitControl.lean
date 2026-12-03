import WholeSquareCofactorContentSplit
import WholeSquareXiaoEightGap

/-! A primitive ellipse control with trivial six-gap content in all nine frames. -/
namespace OMA.SemiMagicCubes.WholeSquareCofactorContentSplit

open ResearchClaims
open SixGaps (gap transpose)
open WholeSquareMovingUnits (rawRoot)
open WholeSquareXiaoEightGap (knownRoots largest_cube_upper)
open WholeSquarePivotDenominatorEscape (ellipse)
open WholeSquareOuterSlopeAdaptiveDepth (H N rowDen rowSpan H_eq)
open WholeSquareOuterSlopeSignedGrid (chartAxis)

private def modulus : ℤ := 31*7956092618920002103528687187924090880
def controlParameter (t : ℤ) : ℤ := modulus*t-1

theorem ellipse_content_one (t : ℤ) : G0 (knownRoots (controlParameter t)) = 1 := by
  let n := controlParameter t
  let f := knownRoots n
  let D := 7956092618920002103528687187924090880
  let C := (G0 f : ℤ)
  obtain ⟨v,h⟩ := (content_dvd_iff f C).mp (dvd_refl _)
  have cert :
      D = gap (transpose f) 0 *
        (-3060717127140503918676519-28166651145835731193041022*n-
          93172606862846275268236120*n^2-141282929674382681161969776*n^3-
          97222802354516666303442224*n^4-24588769989339777330802784*n^5) +
        gap f 0 *
        (334882394080162698392721-1107365454580995889264526*n-
          2930171636069448466836632*n^2+7458787615869845939641104*n^3+
          28233103959614141238113360*n^4+18686011687575755425489568*n^5) := by
    rw [show gap (transpose f) 0 = rawRoot n 3^3-rawRoot n 0^3 from rfl,
      show gap f 0 = rawRoot n 2^3-rawRoot n 0^3 from rfl]
    simp [D,rawRoot]
    ring
  have dc : C ∣ D := cert ▸ dvd_add ((h 0).mul_right _) ((v 0).mul_right _)
  have pc : n ≡ -1 [ZMOD C] := by
    apply Int.modEq_iff_dvd.mpr
    have e : -1-n=D*(-31*t) := by dsimp [n,D,controlParameter,modulus]; ring
    rw [e]
    exact dc.mul_right _
  have roots (i : Fin 8) : rawRoot n i ≡ rawRoot (-1) i [ZMOD C] := by
    fin_cases i <;> simp only [rawRoot] <;>
      exact (((pc.pow 2).mul_left _).add (pc.mul_left _)).add_right _
  let f₀ := knownRoots (-1)
  have pass (d d' : ℤ) (m : d ≡ d' [ZMOD C]) (h : C ∣ d) : C ∣ d' := by
    have a := dvd_add m.dvd h
    simpa only [sub_add_cancel] using a
  have a : C ∣ gap (transpose f₀) 0 :=
    pass _ _ (((roots 3).pow 3).sub ((roots 0).pow 3)) (h 0)
  have b : C ∣ gap (transpose f₀) 2 :=
    pass _ _ (((roots 4).pow 3).sub ((roots 3).pow 3)) (h 2)
  have c : C ∣ gap f₀ 0 :=
    pass _ _ (((roots 2).pow 3).sub ((roots 0).pow 3)) (v 0)
  have d : C ∣ gap f₀ 2 :=
    pass _ _ (((roots 6).pow 3).sub ((roots 2).pow 3)) (v 2)
  have cg : C ∣ (G0 f₀ : ℤ) := by
    exact Int.dvd_coe_gcd (Int.dvd_coe_gcd c d) (Int.dvd_coe_gcd a b)
  have one : G0 f₀ = 1 := by
    change G0 (knownRoots (-1)) = 1
    decide +kernel
  rw [one] at cg
  exact Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp cg)

theorem ellipse_non_cube (t : ℤ) :
    ¬ ∃ x : ℚ, (ellipse (controlParameter t) 2 2 : ℚ) = x^3 := by
  apply WholeSquarePivotDenominatorEscape.ninth_non_rational
  apply Int.modEq_iff_dvd.mpr
  use -7956092618920002103528687187924090880*t
  unfold controlParameter modulus
  ring

private theorem quadratic_charge {n a b c d e f k : ℤ}
    (h : k ∣ a*n^2+b*n+c) (h' : k ∣ d*n^2+e*n+f) :
    let u := d*b-a*e
    let v := d*c-a*f
    k ∣ a*v^2-b*u*v+c*u^2 := by
  let u := d*b-a*e
  let v := d*c-a*f
  have linear : d*(a*n^2+b*n+c)-a*(d*n^2+e*n+f)=u*n+v := by
    dsimp [u,v]
    ring
  have line := linear ▸ dvd_sub (h.mul_left d) (h'.mul_left a)
  have constant : u^2*(a*n^2+b*n+c)+(a*(v-u*n)-b*u)*(u*n+v) =
      a*v^2-b*u*v+c*u^2 := by ring
  change k ∣ a*v^2-b*u*v+c*u^2
  rw [←constant]
  exact dvd_add (h.mul_left (u^2)) (line.mul_left (a*(v-u*n)-b*u))

private theorem known_line_charge (n : ℤ) (r : Fin 2) {k : ℤ}
    (h : k ∣ knownRoots n r.castSucc 1-knownRoots n r.castSucc 0)
    (h' : k ∣ knownRoots n r.castSucc 2-knownRoots n r.castSucc 1) :
    k ∣ (5040690623948516418395135749897614019965380198400:ℤ) := by
  fin_cases r
  · change k ∣ rawRoot n 3-rawRoot n 0 at h
    change k ∣ rawRoot n 4-rawRoot n 3 at h'
    have a : rawRoot n 3-rawRoot n 0=77404*n^2+54316*n+9583 := by simp [rawRoot]; ring
    have b : rawRoot n 4-rawRoot n 3=78144*n^2+333888*n+232656 := by simp [rawRoot]; ring
    rw [a] at h
    rw [b] at h'
    have m := quadratic_charge h h'
    norm_num at m
    exact dvd_trans m (by decide +kernel)
  · change k ∣ rawRoot n 1-rawRoot n 2 at h
    change k ∣ rawRoot n 5-rawRoot n 1 at h'
    have a : rawRoot n 1-rawRoot n 2=23236*n^2+(-10508)*n+1369 := by simp [rawRoot]; ring
    have b : rawRoot n 5-rawRoot n 1=58608*n^2+250416*n+174492 := by simp [rawRoot]; ring
    rw [a] at h
    rw [b] at h'
    have m := quadratic_charge h h'
    norm_num at m
    exact dvd_trans m (by decide +kernel)

-- The two complete rows already force a large denominator in every one of
-- the nine actual frames, regardless of the fourth corner interpolation.
theorem ellipse_frame_denominator {n : ℤ} (hn : 100 ≤ n) {g : Grid ℤ}
    (known : ∀ r : Fin 2, g r.castSucc = knownRoots n r.castSucc) (i j : I) :
    n^2 ≤ 5040690623948516418395135749897614019965380198400*(N g i j : ℤ) := by
  have frame (r : Fin 2) (hr : r.castSucc ≠ i) : n^2 ≤
      5040690623948516418395135749897614019965380198400*(N g i j : ℤ) := by
    let a := g r.castSucc (chartAxis j 0)
    let b := g r.castSucc j
    let c := g r.castSucc (chartAxis j 2)
    have span : n^2 ≤ c-a := by
      change n^2 ≤ g r.castSucc (chartAxis j 2)-g r.castSucc (chartAxis j 0)
      rw [known r]
      let s := n-100
      have sp : 0 ≤ s := by dsimp [s]; omega
      have eq : n=s+100 := by dsimp [s]; omega
      fin_cases r <;> fin_cases j
      all_goals
        first
        | change n^2 ≤ rawRoot n 4-rawRoot n 3
        | change n^2 ≤ rawRoot n 4-rawRoot n 0
        | change n^2 ≤ rawRoot n 3-rawRoot n 0
        | change n^2 ≤ rawRoot n 5-rawRoot n 1
        | change n^2 ≤ rawRoot n 5-rawRoot n 2
        | change n^2 ≤ rawRoot n 1-rawRoot n 2
        rw [eq]
        simp [rawRoot]
        apply sub_nonneg.mp
        ring_nf
        positivity
    have cp : 0 < c-a := (pow_pos (by omega : 0<n) 2).trans_le span
    let d := Int.gcd (b-a) (c-a)
    have den : rowDen g r.castSucc j=(c-a).natAbs/d := by
      unfold rowDen WholeSquareOuterSlopeDenominators.slope
      rw [← Int.cast_sub,← Int.cast_sub,←Rat.divInt_eq_div,Rat.den_divInt]
      simp [a,b,c,d,cp.ne',Int.gcd_comm]
    have dd (k : I) : (d : ℤ) ∣ g r.castSucc k-a := by
      obtain ⟨l,rfl⟩ := (chartAxis j).surjective k
      fin_cases l
      · change (d : ℤ) ∣ a-a
        simp
      · change (d : ℤ) ∣ g r.castSucc (chartAxis j 1)-a
        rw [WholeSquareOuterSlopeSignedGrid.chartAxis_omit]
        exact Int.gcd_dvd_left _ _
      · exact Int.gcd_dvd_right _ _
    have step {k l : I} : (d : ℤ) ∣ g r.castSucc k-g r.castSucc l := by
      rw [show g r.castSucc k-g r.castSucc l =
        (g r.castSucc k-a)-(g r.castSucc l-a) by ring]
      exact dvd_sub (dd k) (dd l)
    have s₁ := step (k:=1) (l:=0)
    have s₂ := step (k:=2) (l:=1)
    rw [known r] at s₁ s₂
    have dc := known_line_charge n r s₁ s₂
    have dcap : (d:ℤ) ≤ 5040690623948516418395135749897614019965380198400 := Int.le_of_dvd (by decide) dc
    have mul_den : (rowDen g r.castSucc j : ℤ)*(d:ℤ)=c-a := by
      have dn : d ∣ (c-a).natAbs := Int.ofNat_dvd_left.mp (Int.gcd_dvd_right _ _)
      rw [den,←Nat.cast_mul,Nat.div_mul_cancel dn,Int.natAbs_of_nonneg cp.le]
    have place : r.castSucc=chartAxis i 0 ∨ r.castSucc=chartAxis i 2 := by
      fin_cases r <;> fin_cases i <;> first | exact (hr rfl).elim | decide +kernel
    have dh : rowDen g r.castSucc j ∣ H g i j := by
      rw [H_eq]
      rcases place with h|h
      · rw [h]; exact Nat.dvd_lcm_left _ _
      · rw [h]; exact Nat.dvd_lcm_right _ _
    have dn := dh.trans (Nat.dvd_lcm_left (H g i j)
      (WholeSquareOuterSlopeAdaptiveDepth.V g i j))
    have cap : (rowDen g r.castSucc j : ℤ) ≤ (N g i j : ℤ) :=
      Int.le_of_dvd (by exact_mod_cast WholeSquareOuterSlopeAdaptiveDepth.N_pos g i j)
        (Int.natCast_dvd_natCast.mpr dn)
    calc
      _ ≤ c-a := span
      _ = (rowDen g r.castSucc j : ℤ)*(d:ℤ) := mul_den.symm
      _ ≤ _ := by
        simpa [mul_comm] using mul_le_mul cap dcap (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  by_cases e : i=0
  · exact frame 1 (by simp [e])
  · exact frame 0 (by simpa using Ne.symm e)

#print axioms ellipse_content_one
#print axioms ellipse_non_cube
#print axioms ellipse_frame_denominator

end OMA.SemiMagicCubes.WholeSquareCofactorContentSplit
