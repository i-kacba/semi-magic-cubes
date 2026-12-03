import WholeSquarePolarHeight
import WholeSquareAdaptiveLineRadical
import CubeProgressions

/-! Exact cube completion and a mixed height bound at one marked cross. -/
namespace OMA.SemiMagicCubes.WholeSquarePolarCrossCode

open ResearchClaims PrimitiveRoots WholeSquarePhysicalScale WholeSquareArrangementCross
open WholeSquareSingleLineHeight WholeSquareAdaptiveLineRadical WholeSquarePolarHeight

abbrev J := Fin 3

private theorem cube_int : StrictMono (fun x : ℤ => x^3) := Odd.strictMono_pow (by decide : Odd 3)
private theorem cube_rat : StrictMono (fun x : ℚ => x^3) := Odd.strictMono_pow (by decide : Odd 3)

/-- At a physical cross, positivity and the exact cubes at the four off-cross
cells suffice. The positive cube progression theorem supplies distinctness. -/
theorem cross_extension_iff (i j : J) (a b : J → ℤ) {t : ℤ}
    (ai : a i=t) (bj : b j=t) (sa : StrictMono a) (sb : StrictMono b)
    (ap : ∀ k,0<a k) (bp : ∀ l,0<b l) :
    (∃ g : Grid ℤ, SortedRootGrid g ∧ (∀ k,g k j=a k) ∧ (∀ l,g i l=b l)) ↔
      ∀ k l, k≠i → l≠j → ∃ z : ℤ,0<z ∧ z^3=a k^3+b l^3-t^3 := by
  constructor
  · rintro ⟨g,hg,hc,hr⟩ k l _ _
    have r := AxialSearch.rectangle hg k i l j
    rw [hc k,hc i,hr l,ai] at r
    exact ⟨g k l,hg.2.1 k l,by linarith only [r]⟩
  · intro test
    have all (k l : J) : ∃ z : ℤ,0<z ∧ z^3=a k^3+b l^3-t^3 := by
      by_cases ki : k=i
      · subst k
        exact ⟨b l,bp l,by rw [ai]; ring⟩
      by_cases lj : l=j
      · subst l
        exact ⟨a k,ap k,by rw [bj]; ring⟩
      exact test k l ki lj
    choose g gp ge using all
    have ra : StrictMono (fun k : J => (a k:ℚ)^3) := by
      intro k l kl
      apply cube_rat
      exact_mod_cast sa kl
    have rb : StrictMono (fun l : J => (b l:ℚ)^3-(t:ℚ)^3) := by
      intro k l kl
      apply sub_lt_sub_right
      apply cube_rat
      exact_mod_cast sb kl
    have qe (k l : J) : (g k l:ℚ)^3=(a k:ℚ)^3+((b l:ℚ)^3-(t:ℚ)^3) := by
      have e : g k l^3=a k^3+(b l^3-t^3) := by linarith only [ge k l]
      exact_mod_cast e
    have joint := CubeProgressions.translated_cells_injective
      (fun k : J => (a k:ℚ)^3) (fun l : J => (b l:ℚ)^3-(t:ℚ)^3) ra.injective rb.injective
      (fun k l => ⟨(g k l:ℚ),qe k l⟩)
      (fun k l => by rw [←qe]; exact pow_ne_zero 3 (by exact_mod_cast (gp k l).ne'))
    refine ⟨g,⟨?_,gp,?_,?_,?_⟩,?_,?_⟩
    · intro k m l n e
      have eq : (a k:ℚ)^3+((b l:ℚ)^3-(t:ℚ)^3) = (a m:ℚ)^3+((b n:ℚ)^3-(t:ℚ)^3) := by
        rw [←qe,←qe,e]
      exact Prod.mk.inj (joint (a₁:=(k,l)) (a₂:=(m,n)) eq)
    · intro k l n ln
      apply cube_int.lt_iff_lt.mp
      linarith only [ge k l,ge k n,cube_int (sb ln)]
    · intro l k m km
      apply cube_int.lt_iff_lt.mp
      linarith only [ge k l,ge m l,cube_int (sa km)]
    · intro k l
      linarith only [ge k l,ge 0 0,ge k 0,ge 0 l]
    · intro k
      apply cube_int.injective
      have e := ge k j
      rw [bj] at e
      linarith only [e]
    · intro l
      apply cube_int.injective
      have e := ge i l
      rw [ai] at e
      linarith only [e]

private theorem row_endpoint_pos {g : Grid ℤ} (hg : SortedRootGrid g) (i j : J) :
    0 < (rowRoot g i j:ℤ) := by
  have h := hg.2.1 i j
  let L := rowLine hg i
  change 0<L.a j
  change 0 < g L.r j at h
  rw [L.eq] at h
  exact pos_of_mul_pos_right h L.pos.le

/-- The physical cube array encoded by the normalized row and column at a mark. -/
def crossCode (u v : J → ℕ) (i j : J) : Grid ℤ :=
  let t : ℤ := Nat.lcm (u j) (v i)
  fun k l => ((t/(v i:ℤ))*(v k:ℤ))^3+((t/(u j:ℤ))*(u l:ℤ))^3-t^3

theorem crossCode_eq {g : Grid ℤ} (hg : SortedRootGrid g) (pr : Primitive g) (i j k l : J) :
    g k l^3 = crossCode (rowRoot g i) (fun r => colRoot g r j) i j k l := by
  let L := rowLine hg i
  let M := rowLine (AxialSearch.transpose_grid hg) j
  let t : ℤ := Nat.lcm (rowRoot g i j) (colRoot g i j)
  have et : g i j = t := by
    have e := congrArg (fun n : ℕ => (n:ℤ)) (cell_reconstruction hg pr i j).1
    simpa only [Int.natAbs_of_nonneg (hg.2.1 i j).le] using e
  have er (s : J) : g i s = L.d*(rowRoot g i s:ℤ) := L.eq s
  have ec (r : J) : g r j = M.d*(colRoot g r j:ℤ) := M.eq r
  have p := row_endpoint_pos hg i j
  have q : 0 < (colRoot g i j:ℤ) := row_endpoint_pos (AxialSearch.transpose_grid hg) j i
  have d : t/(rowRoot g i j:ℤ) = L.d := by
    rw [←et,er j,Int.mul_ediv_cancel _ p.ne']
  have e : t/(colRoot g i j:ℤ) = M.d := by
    rw [←et,ec i,Int.mul_ediv_cancel _ q.ne']
  change g k l^3 = ((t/(colRoot g i j:ℤ))*(colRoot g k j:ℤ))^3+
    ((t/(rowRoot g i j:ℤ))*(rowRoot g i l:ℤ))^3-t^3
  rw [d,e,←ec k,←er l,←et]
  linarith only [AxialSearch.rectangle hg k i l j]

/-- For primitive grids the two marked line shapes determine the entire grid. -/
theorem cross_injective {g h : Grid ℤ} (hg : SortedRootGrid g) (hh : SortedRootGrid h)
    (pg : Primitive g) (ph : Primitive h) (i j : J)
    (rows : rowRoot g i = rowRoot h i)
    (cols : (fun r => colRoot g r j) = fun r => colRoot h r j) : g=h := by
  funext k l
  apply cube_int.injective
  change g k l^3 = h k l^3
  rw [crossCode_eq hg pg i j k l,crossCode_eq hh ph i j k l,rows,cols]

private theorem content_scaled (d : ℕ) (u : J → ℕ) :
    lineContent (fun j => d*u j) = d*lineContent u := by
  simp [lineContent,Nat.gcd_mul_left]

private theorem primitive_of_contents {g : Grid ℤ} (i j : J)
    (cop : (rowScale g i).Coprime (colScale g j)) : Primitive g := by
  intro p hp all
  have h (r c : J) : p ∣ (g r c).natAbs := by
    simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr (all r c)
  have d : p ∣ rowScale g i := Nat.dvd_gcd (h i 0) (Nat.dvd_gcd (h i 1) (h i 2))
  have e : p ∣ colScale g j := Nat.dvd_gcd (h 0 j) (Nat.dvd_gcd (h 1 j) (h 2 j))
  exact hp.not_dvd_one (cop.gcd_eq_one ▸ Nat.dvd_gcd d e)

/-- At the least common corner scale, the off-cross cubes are the exact
test for the extension of a primitive row and primitive column. -/
theorem normalized_cross_extension_iff (i j : J) (u v : J → ℕ)
    (up : ∀ l, 0<u l) (vp : ∀ k, 0<v k) (us : StrictMono u) (vs : StrictMono v)
    (pu : lineContent u=1) (pv : lineContent v=1) :
    (∃ g : Grid ℤ, SortedRootGrid g ∧ Primitive g ∧ rowRoot g i=u ∧ (fun k => colRoot g k j)=v) ↔
      ∀ k l, k≠i → l≠j → ∃ z : ℤ,0<z ∧ z^3=crossCode u v i j k l := by
  constructor
  · rintro ⟨g,hg,pr,hr,hc⟩ k l _ _
    refine ⟨g k l,hg.2.1 k l,?_⟩
    rw [crossCode_eq hg pr i j k l,hr,hc]
  · intro test
    let p := u j
    let q := v i
    let s := Nat.gcd p q
    let t := Nat.lcm p q
    let d := q/s
    let e := p/s
    have pp : 0<p := up j
    have qp : 0<q := vp i
    have tp : 0<t := Nat.lcm_pos pp qp
    have dt : d*p=t := by
      change q/Nat.gcd p q*p=Nat.lcm p q
      rw [mul_comm,Nat.lcm_eq_mul_div,Nat.mul_div_assoc _ (Nat.gcd_dvd_right ..)]
    have et : e*q=t := by
      change p/Nat.gcd p q*q=Nat.lcm p q
      rw [mul_comm,←Nat.mul_div_assoc _ (Nat.gcd_dvd_left p q),Nat.mul_comm q p,Nat.lcm_eq_mul_div]
    have dp : 0<d := by
      by_contra! h
      exact tp.ne' (dt.symm.trans (by rw [Nat.eq_zero_of_le_zero h,zero_mul]))
    have ep : 0<e := by
      by_contra! h
      exact tp.ne' (et.symm.trans (by rw [Nat.eq_zero_of_le_zero h,zero_mul]))
    have cop : d.Coprime e := (Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left q pp)).symm
    let a (k : J) : ℤ := (e:ℤ)*(v k:ℤ)
    let b (l : J) : ℤ := (d:ℤ)*(u l:ℤ)
    have ai : a i=(t:ℤ) := by
      change (e:ℤ)*(q:ℤ)=(t:ℤ)
      exact_mod_cast et
    have bj : b j=(t:ℤ) := by
      change (d:ℤ)*(p:ℤ)=(t:ℤ)
      exact_mod_cast dt
    have ep' : 0 < (e:ℤ) := by exact_mod_cast ep
    have dp' : 0 < (d:ℤ) := by exact_mod_cast dp
    have sa : StrictMono a := fun k l h => mul_lt_mul_of_pos_left (by exact_mod_cast vs h) ep'
    have sb : StrictMono b := fun k l h => mul_lt_mul_of_pos_left (by exact_mod_cast us h) dp'
    have ap (k : J) : 0<a k := mul_pos ep' (by exact_mod_cast vp k)
    have bp (l : J) : 0<b l := mul_pos dp' (by exact_mod_cast up l)
    have tdp : (t:ℤ)/(p:ℤ) = (d:ℤ) := by
      rw [←show (d:ℤ)*(p:ℤ)=t by exact_mod_cast dt,Int.mul_ediv_cancel _ (by exact_mod_cast pp.ne')]
    have tep : (t:ℤ)/(q:ℤ) = (e:ℤ) := by
      rw [←show (e:ℤ)*(q:ℤ)=t by exact_mod_cast et,Int.mul_ediv_cancel _ (by exact_mod_cast qp.ne')]
    have C (k l : J) : crossCode u v i j k l = a k^3+b l^3-(t:ℤ)^3 := by
      change (((t:ℤ)/(q:ℤ))*(v k:ℤ))^3+(((t:ℤ)/(p:ℤ))*(u l:ℤ))^3-(t:ℤ)^3 = _
      rw [tdp,tep]
    obtain ⟨g,hg,hc,hr⟩ := (cross_extension_iff i j a b ai bj sa sb ap bp).mpr
      (fun k l ki lj => C k l ▸ test k l ki lj)
    have r : row g i = fun l => d*u l := by
      funext l
      unfold row
      rw [hr]
      simp [b,Int.natAbs_mul]
    have c : col g j = fun k => e*v k := by
      funext k
      unfold col
      rw [hc]
      simp [a,Int.natAbs_mul]
    have rd : rowScale g i=d := by
      change lineContent (row g i)=d
      rw [r,content_scaled,pu,mul_one]
    have ce : colScale g j=e := by
      change lineContent (col g j)=e
      rw [c,content_scaled,pv,mul_one]
    refine ⟨g,hg,primitive_of_contents i j (by rw [rd,ce]; exact cop),?_,?_⟩
    · funext l
      unfold rowRoot
      rw [r,rd]
      exact Nat.mul_div_cancel_left _ dp
    · funext k
      unfold colRoot
      rw [c,ce]
      exact Nat.mul_div_cancel_left _ ep

/-- A ratio within a perpendicular line determines one relative width of
the parallel translation. Its reduced denominator covers that width. -/
theorem width_dvd_perpendicular_den {g : Grid ℤ} (hg : SortedRootGrid g) (L : Line g)
    (k j : J) : width g L.d k ∣ ((g k j:ℚ)/g L.r j).den := by
  let r : ℚ := (g k j:ℚ)/g L.r j
  let a : ℤ := L.a j
  have dn : (L.d:ℚ)≠0 := by exact_mod_cast L.pos.ne'
  have gn : (g L.r j:ℚ)≠0 := by exact_mod_cast (hg.2.1 L.r j).ne'
  have e : (g L.r j:ℚ)=(L.d:ℚ)*(a:ℚ) := by exact_mod_cast L.eq j
  have h : root g L.d k j = (a:ℚ)*r := by
    unfold root r
    field_simp [dn,gn]
    linear_combination (g k j:ℚ)*e
  have h' : (a:ℚ)*r = Rat.divInt (a*r.num) r.den := by
    rw [Rat.divInt_eq_div,Int.cast_mul,Int.cast_natCast,mul_div_assoc,Rat.num_div_den]
  have div := Rat.den_dvd (a*r.num) (r.den:ℤ)
  rw [←h',←h,same_width hg L] at div
  change width g L.d k ∣ r.den
  exact_mod_cast div

/-- The ratio of the two primitive entries at a single mark. -/
def crossRatio (g : Grid ℤ) (i j : J) : ℚ :=
  Rat.divInt (colRoot g i j : ℤ) (rowRoot g i j : ℤ)

theorem cross_ratio_eq {g : Grid ℤ} (hg : SortedRootGrid g) (pr : Primitive g) (i j : J) :
    crossRatio g i j = Rat.divInt (rowScale g i : ℤ) (colScale g j : ℤ) := by
  let d : ℤ := rowScale g i
  let e : ℤ := colScale g j
  let c : ℤ := crossGcd g i j
  have p : 0 < e := (rowLine (AxialSearch.transpose_grid hg) j).pos
  have ar : (rowRoot g i j:ℤ)=e*c := by
    dsimp only [e,c]
    exact_mod_cast (cell_reconstruction hg pr i j).2.1
  have ac : (colRoot g i j:ℤ)=d*c := by
    dsimp only [d,c]
    exact_mod_cast (cell_reconstruction hg pr i j).2.2
  have cp : 0 < c := by
    apply pos_of_mul_pos_right ?_ p.le
    rw [←ar]
    exact row_endpoint_pos hg i j
  change crossRatio g i j = Rat.divInt d e
  unfold crossRatio
  rw [ar,ac,Rat.divInt_eq_div,Rat.divInt_eq_div]
  push_cast
  exact mul_div_mul_right _ _ (by exact_mod_cast cp.ne')

theorem cross_ratio_num {g : Grid ℤ} (hg : SortedRootGrid g) (pr : Primitive g) (i j : J) :
    (crossRatio g i j).num = (rowScale g i : ℤ) := by
  have p : 0 < (colScale g j : ℤ) := (rowLine (AxialSearch.transpose_grid hg) j).pos
  have cop : Int.gcd (colScale g j : ℤ) (rowScale g i : ℤ) = 1 := by
    simpa [Int.gcd] using (cross_contents_coprime hg pr i j).symm.gcd_eq_one
  rw [cross_ratio_eq hg pr i j,Rat.num_divInt,Int.sign_eq_one_of_pos p,one_mul,cop]
  simp

private theorem height_from_row_max {g : Grid ℤ} (hg : SortedRootGrid g) (i : J) :
    g 2 2^2 < g i 2^3 := by
  let z := g 2 2
  let w := g 2 0
  have wp : 0<w := hg.2.1 2 0
  have wz : w<z := hg.2.2.1 2 (by decide)
  have one : 1≤z-w := by omega
  have a := mul_le_mul_of_nonneg_right one (sq_nonneg z)
  have b := mul_pos (sub_pos.mpr wz) (mul_pos wp (add_pos (wp.trans wz) wp))
  have r := AxialSearch.rectangle hg 2 i 2 0
  have pp := pow_pos (hg.2.1 i 0) 3
  change z^3+g i 0^3=g i 2^3+w^3 at r
  change z^2 < g i 2^3
  nlinarith only [a,b,r,pp]

private theorem row_endpoint_bound {g : Grid ℤ} (hg : SortedRootGrid g) (i : J) :
    (rowHeight g i : ℤ) < 3*(lineLast g i)^2 := by
  let L := rowLine hg i
  have eq : g i 2 = L.d*L.a 2 := L.eq 2
  have h : (rowHeight g i : ℤ) = g i 2 / content (g i 0) (g i 1) (g i 2) := by
    change L.a 2 = g i 2 / L.d
    rw [eq,Int.mul_ediv_cancel_left _ L.pos.ne']
  have b := inverse_height (hg.2.1 i 0)
    (hg.2.2.1 i (by decide : (0:J)<1)) (hg.2.2.1 i (by decide : (1:J)<2))
  rw [h]
  exact b.2.2.1.trans_lt b.2.2.2.1

/-- One polar coordinate and just the numerator of the cross ratio suffice
for an effective mixed height bound. -/
theorem mixed_height {g : Grid ℤ} (hg : SortedRootGrid g) (pr : Primitive g) (i j : J) :
    g 2 2^2 < 27*((crossRatio g i j).num*(lineLast g i)^2)^3 := by
  let L := rowLine hg i
  let d := L.d
  let x := L.a 2
  have eq : g i 2 = d*x := L.eq 2
  have v : x < 3*(lineLast g i)^2 := row_endpoint_bound hg i
  have a := height_from_row_max hg i
  have H := cube_int (mul_lt_mul_of_pos_left v L.pos)
  rw [eq] at a
  rw [cross_ratio_num hg pr i j]
  change g 2 2^2 < 27*(d*(lineLast g i)^2)^3
  calc
    _ < (d*x)^3 := a
    _ < (d*(3*(lineLast g i)^2))^3 := H
    _ = _ := by ring

/-- An upper bound on the magnitude of the cross ratio alone suffices at the
chosen line. No reduced denominator is needed for this estimate. -/
theorem magnitude_bound {g : Grid ℤ} (hg : SortedRootGrid g) (pr : Primitive g) (i j : J)
    {R : ℚ} (cap : crossRatio g i j ≤ R) :
    (g 2 2:ℚ)^2 < (R*(rowRoot g i j:ℚ)*(rowHeight g i:ℚ))^3 := by
  have d0 : (0 : ℤ) < (rowScale g i : ℤ) := (rowLine hg i).pos
  have e0 : (0 : ℤ) < (colScale g j : ℤ) := (rowLine (AxialSearch.transpose_grid hg) j).pos
  have dp : 0 < (rowScale g i : ℚ) := by exact_mod_cast d0
  have ep : 0 < (colScale g j : ℚ) := by exact_mod_cast e0
  have xx : 0 < (rowHeight g i : ℚ) := by exact_mod_cast row_endpoint_pos hg i 2
  have eq : (g i 2 : ℚ) = (rowScale g i : ℚ)*(rowHeight g i : ℚ) := by
    have e : g i 2 = (rowScale g i : ℤ)*(rowHeight g i : ℤ) := (rowLine hg i).eq 2
    exact_mod_cast e
  have dcap : (rowScale g i : ℚ)/(colScale g j : ℚ) ≤ R := by
    simpa only [cross_ratio_eq hg pr i j,Rat.divInt_eq_div,Int.cast_natCast] using cap
  have rp := (div_pos dp ep).trans_le dcap
  have ecap : colScale g j ≤ rowRoot g i j := by
    have h : 0 < rowRoot g i j := by exact_mod_cast row_endpoint_pos hg i j
    apply Nat.le_of_dvd h
    rw [(cell_reconstruction hg pr i j).2.1]
    exact dvd_mul_right _ _
  have ecap' : (colScale g j : ℚ) ≤ (rowRoot g i j : ℚ) := by exact_mod_cast ecap
  have dcap' := ((div_le_iff₀ ep).mp dcap).trans (mul_le_mul_of_nonneg_left ecap' rp.le)
  have M : (g i 2:ℚ) ≤ R*(rowRoot g i j:ℚ)*(rowHeight g i:ℚ) := by
    rw [eq]
    exact mul_le_mul_of_nonneg_right dcap' xx.le
  have H : (g 2 2:ℚ)^2 < (g i 2:ℚ)^3 := by exact_mod_cast height_from_row_max hg i
  exact H.trans_le (cube_rat.monotone M)

#print axioms cross_extension_iff
#print axioms crossCode_eq
#print axioms cross_injective
#print axioms normalized_cross_extension_iff
#print axioms width_dvd_perpendicular_den
#print axioms cross_ratio_eq
#print axioms cross_ratio_num
#print axioms mixed_height
#print axioms magnitude_bound
#print axioms WholeSquarePhysicalScale.cell_reconstruction
#print axioms WholeSquareArrangementCross.cross_contents_coprime
#print axioms WholeSquarePolarHeight.inverse_height
#print axioms CubeProgressions.translated_cells_injective

end OMA.SemiMagicCubes.WholeSquarePolarCrossCode
