import WholeSquareOuterSlopeCharts
import WholeSquareOuterSlopePrime

/-! Primitive normalization in the two charts that use the original ninth root as a corner. -/
namespace OMA.SemiMagicCubes.WholeSquareOuterSlopeSignedGrid

open ResearchClaims PrimitiveRoots WholeSquareOuterSlopeCharts WholeSquareOuterSlopeGrid
open WholeSquareOuterSlopeCertificate WholeSquareOuterSlopePrime

def low : Axis := Equiv.swap 0 1
def high : Axis := Equiv.swap 1 2
def middle : Axis := Equiv.refl _
def Valid (e : Axis) : Prop := e=low ∨ e=high ∨ e=middle
def chartAxis (i : Fin 3) : Axis := ![low,middle,high] i
theorem chartAxis_valid (i : Fin 3) : Valid (chartAxis i) := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inl rfl)

theorem chartAxis_omit (i : Fin 3) : chartAxis i 1=i := by
  fin_cases i <;> decide

def lastIndex (i : Fin 3) : Fin 3 := if i=2 then 1 else 2

theorem chartAxis_last (i : Fin 3) : chartAxis i 2=lastIndex i := by
  fin_cases i <;> decide

theorem le_lastIndex {i r : Fin 3} (h : r≠i) : r≤lastIndex i := by
  fin_cases i <;> fin_cases r <;> first | contradiction | decide

@[simp] theorem middle_apply (i : Fin 3) : middle i=i := rfl
@[simp] theorem low0 : low 0=1 := by decide
@[simp] theorem low1 : low 1=0 := by decide
@[simp] theorem low2 : low 2=2 := by decide
@[simp] theorem high0 : high 0=0 := by decide
@[simp] theorem high1 : high 1=2 := by decide
@[simp] theorem high2 : high 2=1 := by decide

private theorem endpoint_order {e : Axis} (he : Valid e) : e 0<e 2 := by
  rcases he with rfl|rfl|rfl <;> decide

def hDen (g : Grid ℤ) (e f : Axis) : ℕ := (hSlope g e f 0).den.lcm (hSlope g e f 2).den
def vDen (g : Grid ℤ) (e f : Axis) : ℕ := (vSlope g e f 0).den.lcm (vSlope g e f 2).den
def hNum (g : Grid ℤ) (e f : Axis) (i : Fin 3) : ℤ := numerator (hSlope g e f i) (hDen g e f)
def vNum (g : Grid ℤ) (e f : Axis) (j : Fin 3) : ℤ := numerator (vSlope g e f j) (vDen g e f)
def hCost (g : Grid ℤ) (e f : Axis) : ℤ := (hDen g e f:ℤ)+|hNum g e f 0|+|hNum g e f 2|
def vCost (g : Grid ℤ) (e f : Axis) : ℤ := (vDen g e f:ℤ)+|vNum g e f 0|+|vNum g e f 2|
def chartBudget (g : Grid ℤ) (e f : Axis) : ℤ := hCost g e f*vCost g e f
def mass (g : Grid ℤ) (e f : Axis) : ℤ := content g (e 1) (f 1)

theorem hDen_pos (g : Grid ℤ) (e f : Axis) : 0<hDen g e f :=
  Nat.lcm_pos (hSlope g e f 0).den_pos (hSlope g e f 2).den_pos
theorem vDen_pos (g : Grid ℤ) (e f : Axis) : 0<vDen g e f :=
  Nat.lcm_pos (vSlope g e f 0).den_pos (vSlope g e f 2).den_pos

theorem phys_strict {g : Grid ℤ} (hg : SortedRootGrid g) {i k : Fin 3} (ik : i<k) :
    rowSlope g k < rowSlope g i := by
  let V := g k 0^3-g i 0^3
  have vp : 0<V := sub_pos.mpr
    ((Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)) (hg.2.2.2.1 0 ik))
  have lev (j : Fin 3) : g k j^3=g i j^3+V := by
    dsimp [V]
    linear_combination AxialSearch.rectangle hg k i j 0
  exact WholeSquareOuterSlopeFibers.ordered_slopes (hg.2.2.1 i) (hg.2.2.1 k)
    (hg.2.1 i 0) (hg.2.1 k 0) vp lev

private theorem phys_frac {g : Grid ℤ} (hg : SortedRootGrid g) (i : Fin 3) :
    0<rowSlope g i ∧ rowSlope g i<1 := by
  have h : (g i 0:ℚ)<g i 1 := by exact_mod_cast hg.2.2.1 i (by decide : (0:Fin 3)<1)
  have k : (g i 1:ℚ)<g i 2 := by exact_mod_cast hg.2.2.1 i (by decide : (1:Fin 3)<2)
  have t := sub_pos.mpr (h.trans k)
  unfold rowSlope WholeSquareOuterSlopeDenominators.slope
  exact ⟨div_pos (sub_pos.mpr h) t,(div_lt_one t).mpr (sub_lt_sub_right k _)⟩

theorem low_ratio {g : Grid ℤ} (hg : SortedRootGrid g) (e : Axis) (i : Fin 3) :
    hSlope g e low i = rowSlope g (e i)/(rowSlope g (e i)-1) := by
  have h : (g (e i) 0:ℚ)<g (e i) 1 := by exact_mod_cast hg.2.2.1 (e i) (by decide : (0:Fin 3)<1)
  have k : (g (e i) 1:ℚ)<g (e i) 2 := by exact_mod_cast hg.2.2.1 (e i) (by decide : (1:Fin 3)<2)
  have nd := sub_ne_zero.mpr (phys_frac hg (e i)).2.ne
  apply (eq_div_iff nd).mpr
  simp only [hSlope,rowSlope,low0,low1,low2,WholeSquareOuterSlopeDenominators.slope]
  field_simp [sub_ne_zero.mpr k.ne',sub_ne_zero.mpr (h.trans k).ne']
  ring

theorem high_ratio {g : Grid ℤ} (hg : SortedRootGrid g) (e : Axis) (i : Fin 3) :
    hSlope g e high i = 1/(rowSlope g (e i)) := by
  have nd := (phys_frac hg (e i)).1.ne'
  apply (eq_div_iff nd).mpr
  simp only [hSlope,rowSlope,high0,high1,high2,WholeSquareOuterSlopeDenominators.slope]
  have h : (g (e i) 0:ℚ)<g (e i) 1 := by exact_mod_cast hg.2.2.1 (e i) (by decide : (0:Fin 3)<1)
  have k : (g (e i) 0:ℚ)<g (e i) 2 := by exact_mod_cast hg.2.2.1 (e i) (by decide : (0:Fin 3)<2)
  field_simp [sub_ne_zero.mpr h.ne',sub_ne_zero.mpr k.ne']

private theorem hDistinct {g : Grid ℤ} (hg : SortedRootGrid g) {e f : Axis}
    (he : Valid e) (hf : Valid f) :
    hSlope g e f 0≠hSlope g e f 2 := by
  have h := phys_strict hg (endpoint_order he)
  intro x
  rcases hf with rfl|rfl|rfl
  · rw [low_ratio hg,low_ratio hg] at x
    have d0 := sub_ne_zero.mpr (phys_frac hg (e 0)).2.ne
    have d2 := sub_ne_zero.mpr (phys_frac hg (e 2)).2.ne
    exact h.ne' (by have z := (div_eq_div_iff d0 d2).mp x; nlinarith only [z])
  · rw [high_ratio hg,high_ratio hg] at x
    have d0 := (phys_frac hg (e 0)).1.ne'
    have d2 := (phys_frac hg (e 2)).1.ne'
    exact h.ne' (by have z := (div_eq_div_iff d0 d2).mp x; linarith only [z])
  · exact h.ne' x

private theorem hNontrivial {g : Grid ℤ} (hg : SortedRootGrid g) (e f : Axis) (i : Fin 3) :
    hSlope g e f i≠0 ∧ hSlope g e f i≠1 := by
  have ne (j k : Fin 3) (jk : j≠k) : (g (e i) (f j):ℚ)≠g (e i) (f k) := by
    intro eq
    have eq' : g (e i) (f j)=g (e i) (f k) := by exact_mod_cast eq
    exact (f.injective.ne jk) (hg.1 eq').2
  have dz := sub_ne_zero.mpr (ne 2 0 (by decide))
  unfold hSlope WholeSquareOuterSlopeDenominators.slope
  exact ⟨div_ne_zero (sub_ne_zero.mpr (ne 1 0 (by decide))) dz,fun h => by
    have hh := (div_eq_iff dz).mp h
    exact ne 1 2 (by decide) (by linarith only [hh])⟩

/-- Represent the corner normalization and its exact edge interpolations. -/
structure Frame (g : Grid ℤ) (e f : Axis) where
  d : SignedPerimeter (hDen g e f:ℤ) (vDen g e f:ℤ)
  mp : 0 < mass g e f
  p0 : d.p=hNum g e f 0
  p2 : d.r=hNum g e f 2
  a0 : d.a=vNum g e f 0
  a2 : d.c=vNum g e f 2
  r0 : d.r≠0
  rh : d.r≠(hDen g e f:ℤ)
  pr : d.p≠d.r
  ac : d.a≠d.c
  c00 : mass g e f*d.A=g (e 0) (f 0)
  c02 : mass g e f*(d.A+d.u)=g (e 0) (f 2)
  c20 : mass g e f*d.C=g (e 2) (f 0)
  c22 : mass g e f*(d.C+d.v)=g (e 2) (f 2)
  h01 : mass g e f*((hDen g e f:ℤ)*d.A+d.p*d.u)=(hDen g e f:ℤ)*g (e 0) (f 1)
  v10 : mass g e f*((vDen g e f:ℤ)*d.A+d.a*(d.C-d.A))=(vDen g e f:ℤ)*g (e 1) (f 0)
  v12 : mass g e f*((vDen g e f:ℤ)*(d.A+d.u)+d.c*(d.C+d.v-(d.A+d.u)))=
    (vDen g e f:ℤ)*g (e 1) (f 2)

theorem signed_frame {g : Grid ℤ} (hg : SortedRootGrid g) {e f : Axis}
    (he : Valid e) (hf : Valid f) : Nonempty (Frame g e f) := by
  let x (i j : Fin 3) := g (e i) (f j)
  let H := hDen g e f
  let V := vDen g e f
  let p := hNum g e f 0
  let r := hNum g e f 2
  let a := vNum g e f 0
  let c := vNum g e f 2
  have rrect (i j : Fin 3) : x i j^3+x 0 0^3=x 0 j^3+x i 0^3 :=
    AxialSearch.rectangle hg (e i) (e 0) (f j) (f 0)
  have oH (i : Fin 3) : x i 0 < x i 2 := hg.2.2.1 (e i) (endpoint_order hf)
  have oV (j : Fin 3) : x 0 j < x 2 j := hg.2.2.2.1 (f j) (endpoint_order he)
  have d0 : (hSlope g e f 0).den∣H := Nat.dvd_lcm_left _ _
  have d2 : (hSlope g e f 2).den∣H := Nat.dvd_lcm_right _ _
  have e0 : (vSlope g e f 0).den∣V := Nat.dvd_lcm_left _ _
  have e2 : (vSlope g e f 2).den∣V := Nat.dvd_lcm_right _ _
  have Hp : (0:ℚ)<(H:ℚ) := by exact_mod_cast hDen_pos g e f
  have Vp : (0:ℚ)<(V:ℚ) := by exact_mod_cast vDen_pos g e f
  have p0q : (p:ℚ)=hSlope g e f 0*H := num_eq d0
  have p2q : (r:ℚ)=hSlope g e f 2*H := num_eq d2
  have a0q : (a:ℚ)=vSlope g e f 0*V := num_eq e0
  have a2q : (c:ℚ)=vSlope g e f 2*V := num_eq e2
  have r0 : r≠0 := by
    intro er
    have er' : (r:ℚ)=0 := by exact_mod_cast er
    rw [er'] at p2q
    exact mul_ne_zero (hNontrivial hg e f 2).1 Hp.ne' p2q.symm
  have rh : r≠(H:ℤ) := by
    intro er
    have er' : (r:ℚ)=(H:ℚ) := by exact_mod_cast er
    have hh : hSlope g e f 2=1 :=
      mul_right_cancel₀ Hp.ne' (by rw [←p2q,er',one_mul])
    exact (hNontrivial hg e f 2).2 hh
  have pr : p≠r := by
    intro er
    have er' : (p:ℚ)=(r:ℚ) := by exact_mod_cast er
    exact hDistinct hg he hf (mul_right_cancel₀ Hp.ne' (by rw [←p0q,←p2q,er']))
  have ac : a≠c := by
    intro er
    have er' : (a:ℚ)=(c:ℚ) := by exact_mod_cast er
    have e : vSlope g e f 0=vSlope g e f 2 :=
      mul_right_cancel₀ Vp.ne' (by rw [←a0q,←a2q,er'])
    exact hDistinct (AxialSearch.transpose_grid hg) hf he e
  obtain ⟨m,A,B,C,D,mp,aa,bb,cc,dd,primitive⟩ :=
    normalized_corners (x 0 0) (x 0 2) (x 2 0) (x 2 2) (hg.2.1 _ _)
  let u := B-A
  let v := D-C
  have ap : 0<A := pos_of_mul_pos_right (aa ▸ hg.2.1 _ _) mp.le
  have asc : A<C := lt_of_mul_lt_mul_left (by rw [aa,cc]; exact oV 0) mp.le
  have up : 0<u := sub_pos.mpr (lt_of_mul_lt_mul_left (by rw [aa,bb]; exact oH 0) mp.le)
  have vp : 0<v := sub_pos.mpr (lt_of_mul_lt_mul_left (by rw [cc,dd]; exact oH 2) mp.le)
  have eu : A+u=B := by dsimp [u]; ring
  have ev : C+v=D := by dsimp [v]; ring
  have m01 : m*((H:ℤ)*A+p*u)=(H:ℤ)*x 0 1 := scaled_midpoint (oH 0) aa bb d0
  have m21 : m*((H:ℤ)*C+r*v)=(H:ℤ)*x 2 1 := scaled_midpoint (oH 2) cc dd d2
  have m10 : m*((V:ℤ)*A+a*(C-A))=(V:ℤ)*x 1 0 := scaled_midpoint (oV 0) aa cc e0
  have m12 : m*((V:ℤ)*B+c*(D-B))=(V:ℤ)*x 1 2 := scaled_midpoint (oV 2) bb dd e2
  have hm : m^3≠0 := pow_ne_zero _ mp.ne'
  have o : outer A C u v=0 := by
    apply (mul_eq_zero.mp (show m^3*outer A C u v=0 from ?_)).resolve_left hm
    calc _ = (m*B)^3-(m*A)^3-(m*D)^3+(m*C)^3 := by unfold outer quad; dsimp [u,v]; ring
      _ = _ := by rw [aa,bb,cc,dd]; linear_combination -rrect 2 2
  have h : p*u*scaledQuad p H A u-r*v*scaledQuad r H C v=0 := by
    apply (mul_eq_zero.mp (show m^3*(p*u*scaledQuad p H A u-r*v*scaledQuad r H C v)=0 from ?_)).resolve_left hm
    calc _ = (m*((H:ℤ)*A+p*u))^3-(H:ℤ)^3*(m*A)^3 -
              (m*((H:ℤ)*C+r*v))^3+(H:ℤ)^3*(m*C)^3 := by unfold scaledQuad; ring
      _ = _ := by rw [m01,m21,aa,cc]; linear_combination -(H:ℤ)^3*rrect 2 1
  have hV : (((V:ℤ)-a)*A+a*C)^3-(((V:ℤ)-c)*(A+u)+c*(C+v))^3 +
      (V:ℤ)^3*((A+u)^3-A^3)=0 := by
    rw [eu,ev]
    apply (mul_eq_zero.mp (show m^3*((((V:ℤ)-a)*A+a*C)^3-(((V:ℤ)-c)*B+c*D)^3 +
        (V:ℤ)^3*(B^3-A^3))=0 from ?_)).resolve_left hm
    calc _ = (m*((V:ℤ)*A+a*(C-A)))^3-(m*((V:ℤ)*B+c*(D-B)))^3+
              (V:ℤ)^3*((m*B)^3-(m*A)^3) := by ring
      _ = _ := by rw [m10,m12,bb,aa]; linear_combination -(V:ℤ)^3*rrect 1 2
  have ed (i j : Fin 3) (hi : i≠1) (hj : j≠1) : m∣x i j := by
    fin_cases i <;> fin_cases j <;> try contradiction
    · exact ⟨A,aa.symm⟩
    · exact ⟨B,bb.symm⟩
    · exact ⟨C,cc.symm⟩
    · exact ⟨D,dd.symm⟩
  have mto : m∣mass g e f := by
    rw [mass,← Int.natAbs_dvd_natAbs]
    simp only [Int.natAbs_natCast]
    apply Finset.dvd_gcd
    rintro ⟨i,j⟩ ij
    have rr := (Finset.mem_filter.mp ij).2
    obtain ⟨i,rfl⟩ := e.surjective i
    obtain ⟨j,rfl⟩ := f.surjective j
    exact Int.natAbs_dvd_natAbs.mpr (ed i j (fun h => rr.1 (congrArg e h))
      (fun h => rr.2 (congrArg f h)))
  have tom : mass g e f∣m := by
    obtain ⟨w,z,y,t,k⟩ := primitive
    have eq : m=w*x 0 0+z*x 2 0+y*x 0 2+t*x 2 2 := by
      linear_combination -m*k+w*aa+z*cc+y*bb+t*dd
    have hit (i j : Fin 3) (hi : i≠1) (hj : j≠1) : mass g e f∣x i j :=
      content_dvd g (e.injective.ne hi) (f.injective.ne hj)
    rw [eq]
    exact dvd_add (dvd_add (dvd_add ((hit 0 0 (by decide) (by decide)).mul_left _)
      ((hit 2 0 (by decide) (by decide)).mul_left _))
      ((hit 0 2 (by decide) (by decide)).mul_left _)) ((hit 2 2 (by decide) (by decide)).mul_left _)
  have mp' : 0 < mass g e f := by
    have d : (content g (e 1) (f 1):ℤ) ∣ g (e 0) (f 0) :=
      content_dvd g (e.injective.ne (by decide)) (f.injective.ne (by decide))
    change (0:ℤ) < (content g (e 1) (f 1):ℤ)
    exact_mod_cast Nat.pos_of_dvd_of_pos (Int.natCast_dvd.mp d)
      (Int.natAbs_pos.mpr (hg.2.1 (e 0) (f 0)).ne')
  have em : m=mass g e f := le_antisymm (Int.le_of_dvd mp' mto) (Int.le_of_dvd mp tom)
  refine ⟨⟨⟨A,C,u,v,p,r,a,c,ap,asc,up,vp,?_,o,h,hV⟩,mp',rfl,rfl,rfl,rfl,
    r0,rh,pr,ac,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · simpa only [eu,ev] using primitive
  all_goals rw [←em]
  · exact aa
  · simpa only [eu] using bb
  · exact cc
  · simpa only [ev] using dd
  · exact m01
  · exact m10
  · simpa only [eu,ev] using m12

#print axioms signed_frame

end OMA.SemiMagicCubes.WholeSquareOuterSlopeSignedGrid
