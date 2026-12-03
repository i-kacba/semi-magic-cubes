import WholeSquareTransversalDoubleNormGrid
import RootHeightCredit
import WholeSquareCrossNormCoupling

/-! Quadratic spread of the transversal products on a narrow grid. -/
namespace OMA.SemiMagicCubes.WholeSquareTransversalDoubleNorm

open ResearchClaims WholeSquarePrimitiveFiniteness WholeSquareScoreFermatDefects
open WholeSquareCyclicGrowth (a b c x y z)
open WholeSquareCanonicalCyclic (cycle trGrid)
open WholeSquareCrossNormCoupling (cube_identities X Q)
open WholeSquareRectangleDefectShape (gapGcd)

private theorem root_bounds {g : Grid ℤ} (hg : SortedRootGrid g) (i j : I) :
    g 0 0≤g i j ∧ g i j≤g 2 2 :=
  ⟨((hg.2.2.2.1 0).monotone (by omega)).trans ((hg.2.2.1 i).monotone (by omega)),
    ((hg.2.2.1 i).monotone (by omega)).trans ((hg.2.2.2.1 2).monotone (by omega))⟩

private theorem box_height {g : Grid ℤ} (hg : SortedRootGrid g)
    {i k j l : I} (ik : i<k) (jl : j<l) :
    3*g 0 0 ^ 4*(g i l*g k j-g i j*g k l) ≤ (g 2 2 ^ 3-g 0 0 ^ 3)^2 := by
  let a := g i j
  let b := g i l
  let c := g k j
  let d := g k l
  let m := g 0 0
  let F := g 2 2 ^ 3-m^3
  have mp : 0 < m := hg.2.1 0 0
  have e : a^3+d^3=b^3+c^3 := by
    change g i j^3+g k l^3=g i l^3+g k j^3
    linarith only [AxialSearch.rectangle hg i k j l]
  have low (i j : I) : m≤g i j := (root_bounds hg i j).1
  have upper (i j : I) : g i j≤g 2 2 := (root_bounds hg i j).2
  have mono := Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)
  have H : 0<b^3-a^3 := sub_pos.mpr (mono (hg.2.2.1 i jl))
  have V : 0<c^3-a^3 := sub_pos.mpr (mono (hg.2.2.2.1 j ik))
  have H' : b^3-a^3≤F := sub_le_sub (mono.monotone (upper i l)) (mono.monotone (low i j))
  have V' : c^3-a^3≤F := sub_le_sub (mono.monotone (upper k j)) (mono.monotone (low i j))
  have ab : m^2≤a*d := by
    rw [pow_two]
    exact mul_le_mul (low i j) (low k l) mp.le (hg.2.1 i j).le
  have bc : m^2≤b*c := by
    rw [pow_two]
    exact mul_le_mul (low i l) (low k j) mp.le (hg.2.1 i l).le
  have q : 3*m^4≤Q (a*d) (b*c) := by
    have A := pow_le_pow_left₀ (sq_nonneg m) ab 2
    have B := pow_le_pow_left₀ (sq_nonneg m) bc 2
    have C := mul_le_mul ab bc (sq_nonneg m) ((sq_nonneg m).trans ab)
    unfold Q
    nlinarith only [A,B,C]
  have mul := (cube_identities e).1
  have E : (b*c-a*d)*Q (a*d) (b*c)=(b^3-a^3)*(c^3-a^3) := by
    unfold X at mul
    linear_combination -mul
  have normpos : 0<Q (a*d) (b*c) :=
    (mul_pos (by decide : (0:ℤ)<3) (pow_pos mp 4)).trans_le q
  have step : 0<b*c-a*d := pos_of_mul_pos_left (E ▸ mul_pos H V) normpos.le
  change 3*m^4*(b*c-a*d) ≤ F^2
  calc
    _ ≤ Q (a*d) (b*c)*(b*c-a*d) := mul_le_mul_of_nonneg_right q step.le
    _ = (b^3-a^3)*(c^3-a^3) := by rw [mul_comm,E]
    _ ≤ F^2 := by rw [pow_two]; exact mul_le_mul H' V' V.le (H.le.trans H')

private theorem score_width {g : Grid ℤ} (hg : SortedRootGrid g) (i : I) :
    3*g 0 0 ^ 4*(z g-evenScores g i) ≤ g 2 2*(g 2 2 ^ 3-g 0 0 ^ 3)^2 := by
  let m := g 0 0
  let Z := g 2 2
  let F := Z^3-m^3
  have credit {i k j l r s : I} (ik : i<k) (jl : j<l) :
      3*m^4*(g r s*(g i l*g k j-g i j*g k l)) ≤ Z*F^2 := by
    calc
      _ = g r s*(3*m^4*(g i l*g k j-g i j*g k l)) := by ring
      _ ≤ g r s*F^2 := mul_le_mul_of_nonneg_left (box_height hg ik jl) (hg.2.1 r s).le
      _ ≤ _ := mul_le_mul_of_nonneg_right (root_bounds hg r s).2 (sq_nonneg F)
  have r₀ : z g-evenScores g 0=g 1 1*(g 0 2*g 2 0-g 0 0*g 2 2) := by
    change g 0 2*g 1 1*g 2 0-g 0 0*g 1 1*g 2 2=_
    ring
  have r₁ : z g-evenScores g 1=g 0 2*(g 1 1*g 2 0-g 1 0*g 2 1) := by
    change g 0 2*g 1 1*g 2 0-g 0 2*g 1 0*g 2 1=_
    ring
  have r₂ : z g-evenScores g 2=g 2 0*(g 0 2*g 1 1-g 0 1*g 1 2) := by
    change g 0 2*g 1 1*g 2 0-g 2 0*g 0 1*g 1 2=_
    ring
  fin_cases i
  · change 3*m^4*(z g-evenScores g 0)≤Z*F^2
    rw [r₀]
    exact credit (by decide) (by decide)
  · change 3*m^4*(z g-evenScores g 1)≤Z*F^2
    rw [r₁]
    exact credit (by decide) (by decide)
  · change 3*m^4*(z g-evenScores g 2)≤Z*F^2
    rw [r₂]
    exact credit (by decide) (by decide)

/-- The differences on the even transversal triple have quadratic
width, and its Fermat value has fourth-power width. -/
theorem fermat_cube_width {g : Grid ℤ} (hg : g ∈ candidates) :
    2*g 0 0 ^ 8*fermat (evenScores g) ≤ g 2 2 ^ 5*(g 2 2 ^ 3-g 0 0 ^ 3)^4 := by
  let m := g 0 0
  let Z := g 2 2
  let F := Z^3-m^3
  let d := evenScores g
  let K := 3*m^4
  let T := Z*F^2
  have gp : 0<K := by dsimp [K,m]; positivity [hg.1.2.1 0 0]
  have zp : 0<Z := hg.1.2.1 2 2
  have bound (i : I) : 0≤K*(z g-d i) ∧ K*(z g-d i)≤T := by
    obtain ⟨_,ax,_,xb,_,xc,_,bz,cz⟩ := WholeSquareCyclicGrowth.comparisons hg.1
    have p (i : I) : d i<z g := by
      fin_cases i
      · exact ax.trans (xb.trans bz)
      · exact bz
      · exact cz
    exact ⟨mul_nonneg gp.le (sub_nonneg.mpr (p i).le),score_width hg.1 i⟩
  have sq (i j : I) : (K*(d i-d j))^2≤T^2 := by
    have X : K*(d i-d j)=K*(z g-d j)-K*(z g-d i) := by ring
    have lo : 0≤T-K*(d i-d j) := by
      linarith only [X,(bound i).1,(bound j).2]
    have hi : 0≤T+K*(d i-d j) := by
      linarith only [X,(bound j).1,(bound i).2]
    nlinarith only [mul_nonneg lo hi]
  have U : 2*K^2*norm d≤3*T^2 := by
    calc
      _ = (K*(d 0-d 1))^2+(K*(d 0-d 2))^2+(K*(d 1-d 2))^2 := by
        linear_combination K^2*(norm_identity d)
      _ ≤ _ := by linarith only [sq 0 1,sq 0 2,sq 1 2]
  have S : sum d≤3*Z^3 := by
    change evenScores g 0+evenScores g 1+evenScores g 2≤3*g 2 2 ^ 3
    linarith only [even_score_cap hg 0,even_score_cap hg 1,even_score_cap hg 2]
  have lower : 0<sum d := sum_pos (fun i => (physical_order hg i 0).1)
  have L : 2*K^2*fermat d≤(3*Z^3)*(3*T^2) := calc
    _ = sum d*(2*K^2*norm d) := by rw [factor]; ring
    _ ≤ sum d*(3*T^2) := mul_le_mul_of_nonneg_left U lower.le
    _ ≤ _ := mul_le_mul_of_nonneg_right S (by positivity)
  change 2*m^8*fermat d≤ Z^5*F^4
  dsimp only [K,T] at L
  nlinarith only [L]

theorem fermat_root_width {g : Grid ℤ} (hg : g ∈ candidates) (comparable : g 2 2≤2*g 0 0) :
    fermat (evenScores g) ≤ 10368*g 2 2 ^ 5*(g 2 2-g 0 0)^4 := by
  let m := g 0 0
  let Z := g 2 2
  let W := Z-m
  let L := fermat (evenScores g)
  have mp : 0 < m := hg.1.2.1 0 0
  have zp : 0<Z := hg.1.2.1 2 2
  have wp : 0≤W := sub_nonneg.mpr (root_bounds hg.1 0 0).2
  have h : m≤Z := (root_bounds hg.1 0 0).2
  have f : Z^3-m^3≤3*Z^2*W := by
    rw [show Z^3-m^3=(Z^2+Z*m+m^2)*W by dsimp [W]; ring]
    have u := pow_le_pow_left₀ mp.le h 2
    have v := mul_le_mul_of_nonneg_left h zp.le
    exact mul_le_mul_of_nonneg_right (by nlinarith only [u,v]) wp
  have f₀ : 0≤Z^3-m^3 := sub_nonneg.mpr (pow_le_pow_left₀ mp.le h 3)
  have δ := pow_le_pow_left₀ f₀ f 4
  have m8 : Z^8≤(2*m)^8 := pow_le_pow_left₀ zp.le comparable 8
  have lpos : 0<L := (common_value hg).1
  have wd : 2*m^8*L≤Z^5*(Z^3-m^3)^4 := fermat_cube_width hg
  have last : Z^8*(2*L)≤Z^8*(20736*Z^5*W^4) := calc
    _ ≤ (2*m)^8*(2*L) := mul_le_mul_of_nonneg_right m8 (by positivity)
    _ = 256*(2*m^8*L) := by ring
    _ ≤ 256*(Z^5*(Z^3-m^3)^4) := mul_le_mul_of_nonneg_left wd (by decide)
    _ ≤ 256*(Z^5*(3*Z^2*W)^4) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left δ (pow_nonneg zp.le 5)) (by decide)
    _ = _ := by ring
  have less := (mul_le_mul_iff_right₀ (pow_pos zp 8)).mp last
  change L≤10368*Z^5*W^4
  linarith only [less]

/-- Any fourth-power divisor of the common Fermat value is below the
quadratic threshold on a sufficiently narrow comparable grid. -/
theorem narrow_fourth_credit {g : Grid ℤ} (hg : g ∈ candidates) {D : ℤ}
    (comparable : g 2 2≤2*g 0 0)
    (narrow : 10368*(g 2 2-g 0 0)^4<g 2 2 ^ 3)
    (credit : D^4 ∣ fermat (evenScores g)) :
    D<g 2 2 ^ 2 := by
  let Z := g 2 2
  have zp : 0<Z := hg.1.2.1 2 2
  have low := Int.le_of_dvd (common_value hg).1 credit
  have upper := (fermat_root_width hg comparable).trans_lt
    (show 10368*Z^5*(Z-g 0 0)^4<Z^8 from by
      have n := mul_lt_mul_of_pos_left narrow (pow_pos zp 5)
      nlinarith only [n])
  by_contra! h
  have h₄ := pow_le_pow_left₀ (sq_nonneg Z) h 4
  rw [←pow_mul] at h₄
  exact (not_lt_of_ge (h₄.trans low)) upper

/-- The subproduct of axial prime powers with three distinct residues on
both transversal triples is strictly below the quadratic threshold. -/
theorem balanced_block_height {g : Grid ℤ} (hg : g ∈ candidates) {D : ℕ} (dp : 0<D)
    (dg : (D:ℤ) ∣ gapGcd g)
    (phase : ∀ p : ℕ, p.Prime → p ∣ D → Balanced p (evenScores g) ∧ Balanced p (oddScores g)) :
    (D:ℤ)^2 ≤ 3*g 2 2 ^ 3 ∧ (D:ℤ)<g 2 2 ^ 2 := by
  let Z := g 2 2
  have cap := (Int.le_of_dvd (RootDeterminant.det_pos_int hg.1) (grid_balanced_block hg dp dg phase)).trans
    (RootHeightCredit.det_le_three_cubes hg.1)
  refine ⟨cap,?_⟩
  have big : 3<Z := by
    have a := hg.1.2.1 0 0
    have b := hg.1.2.2.1 0 (show (0:I)<1 by decide)
    have c := hg.1.2.2.1 0 (show (1:I)<2 by decide)
    have d : g 0 2<g 1 2 := hg.1.2.2.2.1 2 (show (0:I)<1 by decide)
    have e : g 1 2<g 2 2 := hg.1.2.2.2.1 2 (show (1:I)<2 by decide)
    change 3<g 2 2
    omega
  have C : 3*Z^3<Z^4 := by
    have h := mul_lt_mul_of_pos_right big (pow_pos (hg.1.2.1 2 2) 3)
    rw [←pow_succ'] at h
    exact h
  by_contra! h
  have t := pow_le_pow_left₀ (sq_nonneg Z) h 2
  rw [←pow_mul] at t
  exact (not_lt_of_ge (t.trans cap)) C

#print axioms fermat_cube_width
#print axioms fermat_root_width
#print axioms narrow_fourth_credit
#print axioms balanced_block_height

end OMA.SemiMagicCubes.WholeSquareTransversalDoubleNorm
