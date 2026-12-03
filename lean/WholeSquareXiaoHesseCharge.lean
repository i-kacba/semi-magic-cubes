import WholeSquareXiaoHesseDenominator

/-! The Hesse denominator excess on full grids and its supporting axial gaps. -/
namespace OMA.SemiMagicCubes.WholeSquareXiaoHesseCharge
open ResearchClaims WholeSquareXiaoMatching WholeSquareXiaoHeight
open WholeSquareTwistMenuDescent (commonRow commonCol)
open scoped BigOperators

abbrev Full (g : Grid ℤ) := g∈WholeSquarePrimitiveFiniteness.candidates

def hesseExcess {g : Grid ℤ} (hg : Full g) : ℕ :=
  WholeSquareXiaoHesseDenominator.Data.excess (gridData hg)

theorem hesse_excess_eq {g : Grid ℤ} (hg : Full g) :
    hesseExcess hg=WholeSquareXiaoHesseDenominator.Data.hesseDen (gridData hg) /
      (WholeSquareXiaoHesseDenominator.Data.hesseDen (gridData hg)).gcd (budget g) := by
  unfold hesseExcess WholeSquareXiaoHesseDenominator.Data.excess
  rw [WholeSquareXiaoHesseDenominator.grid_residue_product hg]

theorem excess_dvd_common_sum {g : Grid ℤ} (hg : Full g) : hesseExcess hg ∣ (gridData hg).S :=
  WholeSquareXiaoHesseDenominator.Data.excess_dvd_sum (gridData hg)

theorem height_with_hesse_excess {g : Grid ℤ} (hg : Full g) :
    (g 2 2)^6 ≤ 3*(hesseExcess hg:ℤ)*(budget g:ℤ)^9 :=
  grid_with_scale_bound hg _
    (WholeSquareXiaoHesseDenominator.Data.excess_pos (gridData hg))
    (WholeSquareXiaoHesseDenominator.Data.scale_cube_dvd_excess (gridData hg))

private def opposite (g : Grid ℤ) (i : I) := SixGaps.gap g (2-i)

private theorem pair_avoids (i : I) : (indexPair (2-i)).1≠i ∧ (indexPair (2-i)).2≠i := by
  fin_cases i <;> decide

private theorem remaining_index (i : I) : i+1≠i := by fin_cases i <;> decide

private theorem opposite_rectangle_cross : ∀ i j x y : I,
    x≠commonRow i j → y≠commonCol i j → y-x=i ∨ y+x=j := by
  decide

private theorem opposite_dvd {g : Grid ℤ} (hg : SixGaps.AdditiveCubes g) {d : ℤ}
    {i j : I} (h : ∀ x y, x≠i → y≠j → d∣(g x y)^3) : d∣opposite g i := by
  let pair := indexPair (2-i)
  have e : opposite g i=(g pair.2 (j+1))^3-(g pair.1 (j+1))^3 := by
    change (g pair.2 0)^3-(g pair.1 0)^3=_
    linarith only [hg pair.2 (j+1),hg pair.1 (j+1)]
  rw [e]
  exact dvd_sub (h _ _ (pair_avoids i).2 (remaining_index j))
    (h _ _ (pair_avoids i).1 (remaining_index j))

/-- The two gaps are the ones opposite the common cell of the two
stripped transversals. The intersection cube pays twice the depth. -/
theorem excess_prime_location {g : Grid ℤ} (hg : Full g) {p : ℕ} (hp : p.Prime) :
    let n := (hesseExcess hg).factorization p
    ∃ i j : I, (0<n → p∣(gridData hg).u i ∧ p∣(gridData hg).v j) ∧
      (p:ℤ)^n∣SixGaps.gap g (2-commonRow i j) ∧
      (p:ℤ)^n∣SixGaps.gap (SixGaps.transpose g) (2-commonCol i j) ∧
      (p:ℤ)^(2*n)∣(cross g i j)^3 := by
  let X := gridData hg
  let n := (hesseExcess hg).factorization p
  obtain ⟨i,j,hi,hj,_⟩ := WholeSquareXiaoHesseDenominator.Data.excess_depth X hp
  change n ≤ 3*(X.u i).factorization p at hi
  change n ≤ 3*(X.v j).factorization p at hj
  have ud : p^n∣(X.u i)^3 := (hp.pow_dvd_iff_le_factorization (pow_ne_zero _ (X.up i).ne')).mpr
    (by simpa only [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] using hi)
  have vd : p^n∣(X.v j)^3 := (hp.pow_dvd_iff_le_factorization (pow_ne_zero _ (X.vp j).ne')).mpr
    (by simpa only [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] using hj)
  have u : (p:ℤ)^n∣(X.u i:ℤ)^3 := by exact_mod_cast ud
  have v : (p:ℤ)^n∣(X.v j:ℤ)^3 := by exact_mod_cast vd
  have hr (k : I) : (p:ℤ)^n∣(X.root i k)^3 := by
    rw [X.factor,mul_pow,mul_pow]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left u _) _
  have hc (k : I) : (p:ℤ)^n∣(X.root k j)^3 := by
    rw [X.factor,mul_pow,mul_pow]
    exact dvd_mul_of_dvd_right v _
  have comp (x y : I) (hx : x≠commonRow i j) (hy : y≠commonCol i j) :
      (p:ℤ)^n∣(g x y)^3 := by
    rw [←cross_back g x y]
    rcases opposite_rectangle_cross i j x y hx hy with a|b
    · rw [a]; exact hr _
    · rw [b]; exact hc _
  have main : SixGaps.AdditiveCubes g := hg.1.2.2.2.2
  have tr : SixGaps.AdditiveCubes (SixGaps.transpose g) := fun x y => by
    simpa only [SixGaps.transpose,add_comm (g y 0 ^ 3) (g 0 x ^ 3)] using main y x
  refine ⟨i,j,?_,opposite_dvd main comp,opposite_dvd tr (fun x y hx hy => comp y x hy hx),?_⟩
  · intro hn
    have a : 1≤(X.u i).factorization p := by omega
    have b : 1≤(X.v j).factorization p := by omega
    exact ⟨(hp.dvd_iff_one_le_factorization (X.up i).ne').mpr a,
      (hp.dvd_iff_one_le_factorization (X.vp j).ne').mpr b⟩
  · change (p:ℤ)^(2*n)∣(X.root i j)^3
    rw [show 2*n=n+n by omega,pow_add,X.factor,mul_pow,mul_pow]
    exact mul_dvd_mul (dvd_mul_of_dvd_left u _) v

def axisLcm (g : Grid ℤ) : ℕ := (Finset.univ : Finset I).lcm (fun s => (SixGaps.gap g s).natAbs)

private theorem axisLcm_dvd_product (g : Grid ℤ) :
    (axisLcm g:ℤ)∣∏ s, SixGaps.gap g s := by
  apply Int.natAbs_dvd_natAbs.mp
  rw [Int.natAbs_natCast]
  apply Finset.lcm_dvd
  intro s hs
  exact Int.natAbs_dvd_natAbs.mpr (Finset.dvd_prod_of_mem _ hs)

theorem excess_dvd_axis_lcms {g : Grid ℤ} (hg : Full g) :
    hesseExcess hg ∣ (axisLcm g).gcd (axisLcm (SixGaps.transpose g)) := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p k hp h
  have nn := (WholeSquareXiaoHesseDenominator.Data.excess_pos (gridData hg)).ne'
  have hk := (hp.pow_dvd_iff_le_factorization nn).mp h
  obtain ⟨i,j,_,v,w,_⟩ := excess_prime_location hg hp
  have get (f : Grid ℤ) (s : I) (d : (p:ℤ)^(hesseExcess hg).factorization p ∣ SixGaps.gap f s) :
      p^k∣axisLcm f := by
    have d' : p^(hesseExcess hg).factorization p∣(SixGaps.gap f s).natAbs := by
      simpa only [Int.natAbs_pow,Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr d
    exact (pow_dvd_pow _ hk).trans (d'.trans (Finset.dvd_lcm (Finset.mem_univ s)))
  exact Nat.dvd_gcd (get _ _ v) (get _ _ w)

theorem excess_dvd_axis_budget {g : Grid ℤ} (hg : Full g) :
    hesseExcess hg ∣ ((gridData hg).S).gcd ((axisLcm g).gcd (axisLcm (SixGaps.transpose g))) :=
  Nat.dvd_gcd (excess_dvd_common_sum hg) (excess_dvd_axis_lcms hg)

theorem excess_square_dvd_delta {g : Grid ℤ} (hg : Full g) :
    (hesseExcess hg:ℤ)^2 ∣ SixGaps.gapProduct g := by
  have left : (hesseExcess hg:ℤ) ∣ ∏ s, SixGaps.gap g s :=
    (Int.natCast_dvd_natCast.mpr ((excess_dvd_axis_lcms hg).trans (Nat.gcd_dvd_left _ _))).trans
      (axisLcm_dvd_product g)
  have right : (hesseExcess hg:ℤ) ∣ ∏ s, SixGaps.gap (SixGaps.transpose g) s :=
    (Int.natCast_dvd_natCast.mpr ((excess_dvd_axis_lcms hg).trans (Nat.gcd_dvd_right _ _))).trans
      (axisLcm_dvd_product (SixGaps.transpose g))
  rw [pow_two,SixGaps.gapProduct]
  exact mul_dvd_mul left right

/-- If every prime of the excess is carried at the same crossed position,
that single cell bounds the whole excess. -/
theorem excess_single_position {g : Grid ℤ} (hg : Full g) (i j : I)
    (fixed : ∀ p : ℕ, p.Prime → p∣hesseExcess hg →
      p∣(gridData hg).u i ∧ p∣(gridData hg).v j) :
    (hesseExcess hg:ℤ)^2 ∣ (cross g i j)^3 := by
  rw [←Int.natAbs_dvd_natAbs,Int.natAbs_pow,Int.natAbs_natCast]
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p k hp h
  let n := (hesseExcess hg).factorization p
  have nn := (WholeSquareXiaoHesseDenominator.Data.excess_pos (gridData hg)).ne'
  have hk := (hp.pow_dvd_iff_le_factorization (pow_ne_zero 2 nn)).mp h
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at hk
  change k ≤ 2*n at hk
  by_cases hz : n=0
  · have eq : k=0 := by omega
    simp [eq]
  have hQ : p∣hesseExcess hg := (hp.dvd_iff_one_le_factorization nn).mpr (Nat.pos_of_ne_zero hz)
  obtain ⟨r,c,dep,_,_,cell⟩ := excess_prime_location hg hp
  have cur := dep (Nat.pos_of_ne_zero hz)
  have dst := fixed p hp hQ
  have ri := (gridData hg).unique_left hp cur.1 dst.1
  have cj := (gridData hg).unique_right hp cur.2 dst.2
  rw [ri,cj] at cell
  have d : p^(2*n) ∣ (cross g i j).natAbs^3 := by
    simpa only [Int.natAbs_pow,Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr cell
  rw [Int.natAbs_pow]
  exact (pow_dvd_pow _ hk).trans d

theorem excess_single_position_height {g : Grid ℤ} (hg : Full g) (i j : I)
    (fixed : ∀ p : ℕ, p.Prime → p∣hesseExcess hg →
      p∣(gridData hg).u i ∧ p∣(gridData hg).v j) :
    (hesseExcess hg:ℤ)^2 ≤ (g 2 2)^3 := by
  have pos : 0<cross g i j := (gridData hg).root_pos i j
  have small : cross g i j≤g 2 2 := by
    unfold cross
    exact ((hg.1.2.2.1 _).monotone (by omega)).trans
      ((hg.1.2.2.2.1 2).monotone (by omega))
  exact (Int.le_of_dvd (pow_pos pos 3) (excess_single_position hg i j fixed)).trans
    ((Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).monotone small)

private theorem arm_cross : ∀ i j x y : I,
    ((x=commonRow i j ∧ y≠commonCol i j) ∨ (x≠commonRow i j ∧ y=commonCol i j)) →
      y-x≠i ∧ y+x≠j := by decide

private theorem pair_contains : ∀ s i : I, s≠2-i → (indexPair s).1=i ∨ (indexPair s).2=i := by
  decide

private theorem pair_ne : ∀ s : I, (indexPair s).1≠(indexPair s).2 := by decide

private theorem incident_gap_unit {g : Grid ℤ} (hg : SixGaps.AdditiveCubes g) {d : ℤ}
    {i j : I} (center : d∣(g i j)^3) (arms : ∀ x, x≠i → ¬d∣(g x j)^3)
    (s : I) (hs : s≠2-i) : ¬d∣SixGaps.gap g s := by
  let a := (indexPair s).1
  let b := (indexPair s).2
  have e : SixGaps.gap g s=(g b j)^3-(g a j)^3 := by
    change (g b 0)^3-(g a 0)^3=_
    linarith only [hg b j,hg a j]
  rw [e]
  intro h
  rcases pair_contains s i hs with ha|hb
  · have bn : b≠i := fun h' => pair_ne s (ha.trans h'.symm)
    have da : d∣(g a j)^3 := by simpa only [a,ha] using center
    exact arms b bn (by simpa only [sub_add_cancel] using dvd_add h da)
  · have an : a≠i := fun h' => pair_ne s (h'.trans hb.symm)
    have db : d∣(g b j)^3 := by simpa only [b,hb] using center
    exact arms a an (by simpa only [sub_sub_cancel] using dvd_sub db h)

/-- At an excess prime, the other four gaps are units. -/
theorem excess_incident_gap_units {g : Grid ℤ} (hg : Full g) {p : ℕ} (hp : p.Prime)
    (hQ : p∣hesseExcess hg) :
    ∃ i j : I, (∀ s : I, s≠2-commonRow i j → ¬(p:ℤ)∣SixGaps.gap g s) ∧
      (∀ s : I, s≠2-commonCol i j → ¬(p:ℤ)∣SixGaps.gap (SixGaps.transpose g) s) := by
  let X := gridData hg
  obtain ⟨i,j,hd,_,_,hpivot⟩ := excess_prime_location hg hp
  have qpos := WholeSquareXiaoHesseDenominator.Data.excess_pos X
  have q : 1≤(hesseExcess hg).factorization p := (hp.dvd_iff_one_le_factorization qpos.ne').mp hQ
  obtain ⟨u,v⟩ := hd q
  have center : (p:ℤ)∣(g (commonRow i j) (commonCol i j))^3 := by
    change (p:ℤ)∣(cross g i j)^3
    have k : 1≤2*(hesseExcess hg).factorization p := by omega
    have d := (pow_dvd_pow (p:ℤ) k).trans hpivot
    simpa only [pow_one] using d
  have arm (x y : I)
      (hy : (x=commonRow i j ∧ y≠commonCol i j) ∨ (x≠commonRow i j ∧ y=commonCol i j)) :
      ¬(p:ℤ)∣(g x y)^3 := by
    intro h
    obtain ⟨h₁,h₂⟩ := arm_cross i j x y hy
    apply X.complementary_unit hp u v h₁ h₂
    change (p:ℤ)∣cross g (y-x) (y+x)
    rw [cross_back]
    exact (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow h
  have add : SixGaps.AdditiveCubes g := hg.1.2.2.2.2
  have tr : SixGaps.AdditiveCubes (SixGaps.transpose g) := fun x y => by
    simpa only [SixGaps.transpose,add_comm (g y 0 ^ 3) (g 0 x ^ 3)] using add y x
  exact ⟨i,j,incident_gap_unit add center (fun x hx => arm x _ (Or.inr ⟨hx,rfl⟩)),
    incident_gap_unit tr center (fun y hy => arm _ y (Or.inl ⟨rfl,hy⟩))⟩

def axisCommon (g : Grid ℤ) : ℕ := (Finset.univ : Finset I).gcd (fun s => (SixGaps.gap g s).natAbs)

theorem excess_coprime_axis_common {g : Grid ℤ} (hg : Full g) :
    (hesseExcess hg).Coprime (axisCommon g*axisCommon (SixGaps.transpose g)) := by
  apply Nat.coprime_of_dvd
  intro p hp hQ bad
  obtain ⟨i,j,v,h⟩ := excess_incident_gap_units hg hp hQ
  have step (f : Grid ℤ) (s : I) (d : p∣axisCommon f) : (p:ℤ)∣SixGaps.gap f s := by
    have e : p∣(SixGaps.gap f s).natAbs := d.trans (Finset.gcd_dvd (Finset.mem_univ s))
    exact Int.natAbs_dvd_natAbs.mp (by simpa only [Int.natAbs_natCast] using e)
  rcases hp.prime.dvd_mul.mp bad with d|d
  · exact v ((2-commonRow i j)+1) (remaining_index _) (step g _ d)
  · exact h ((2-commonCol i j)+1) (remaining_index _) (step (SixGaps.transpose g) _ d)

private theorem axisCommon_dvd_lcm (g : Grid ℤ) : axisCommon g∣axisLcm g := by
  have d : axisCommon g∣(SixGaps.gap g 0).natAbs := Finset.gcd_dvd (Finset.mem_univ 0)
  exact d.trans (Finset.dvd_lcm (Finset.mem_univ 0))

theorem excess_dvd_reduced_axis_budget {g : Grid ℤ} (hg : Full g) :
    let f := SixGaps.transpose g
    let L := (gridData hg).S
    hesseExcess hg ∣ (L/L.gcd (axisCommon g*axisCommon f)).gcd
      ((axisLcm g/axisCommon g).gcd (axisLcm f/axisCommon f)) := by
  let f := SixGaps.transpose g
  let L := (gridData hg).S
  let C := L.gcd (axisCommon g*axisCommon f)
  have cp := excess_coprime_axis_common hg
  have axis := excess_dvd_axis_lcms hg
  have sum : hesseExcess hg∣L/C := by
    apply (cp.coprime_dvd_right (Nat.gcd_dvd_right _ _)).dvd_of_dvd_mul_right
    rw [Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]
    exact excess_dvd_common_sum hg
  have rem (s : Grid ℤ) (c : (hesseExcess hg).Coprime (axisCommon s)) (d : hesseExcess hg∣axisLcm s) :
      hesseExcess hg∣axisLcm s/axisCommon s := by
    apply c.dvd_of_dvd_mul_right
    rwa [Nat.div_mul_cancel (axisCommon_dvd_lcm s)]
  exact Nat.dvd_gcd sum (Nat.dvd_gcd
    (rem g (cp.coprime_dvd_right (dvd_mul_right _ _)) (axis.trans (Nat.gcd_dvd_left _ _)))
    (rem f (cp.coprime_dvd_right (dvd_mul_left _ _)) (axis.trans (Nat.gcd_dvd_right _ _))))

#print axioms hesse_excess_eq
#print axioms height_with_hesse_excess
#print axioms excess_prime_location
#print axioms excess_incident_gap_units
#print axioms excess_dvd_reduced_axis_budget
#print axioms excess_dvd_axis_budget
#print axioms excess_square_dvd_delta
#print axioms excess_single_position
#print axioms excess_single_position_height
end OMA.SemiMagicCubes.WholeSquareXiaoHesseCharge
