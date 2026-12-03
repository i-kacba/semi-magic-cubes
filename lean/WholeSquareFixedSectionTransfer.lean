import WholeSquareFixedSectionEffective
import WholeSquarePolarCompletion
import WholeSquareNineCornerCharts

/-! Scale transfers for the minimum-complement fixed-section chart. -/
namespace OMA.SemiMagicCubes.WholeSquareFixedSectionTransfer

open ResearchClaims PrimitiveRoots
open WholeSquareCanonicalAbelianIntegral (gcd3)
open WholeSquareFixedSectionEffective
open WholeSquarePolarThue (ThueBound bugeaudGyoryBound)

theorem minimum_exterior {a s e X U : ℤ}
    (xp : 0<X) (up : 0<U) (ep : 0<e)
    (hx : X<s*a) (hu : U<s*a)
    (eq : e^3+(s*a)^3=X^3+U^3) :
    (s*a)^2 < (min X U)^3 := by
  have x := AxialSearch.square_lt_cube_gap up hu
  have u := AxialSearch.square_lt_cube_gap xp hx
  rcases le_total X U with h|h
  · rw [min_eq_left h]
    linarith only [x,eq,pow_pos ep 3]
  · rw [min_eq_right h]
    linarith only [u,eq,pow_pos ep 3]

/-- Every larger complementary root costs at least its full physical
height in the new section parameter. -/
theorem other_section_lower {a s e X U e' N' : ℤ}
    (xp : 0<X) (up : 0<U) (ep : 0<e)
    (hx : X<s*a) (hu : U<s*a)
    (eq : e^3+(s*a)^3=X^3+U^3) (side : min X U≤e') (sec : e'≤N') :
    (s*a)^2<(N')^3 :=
  (minimum_exterior xp up ep hx hu eq).trans_le
    ((Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).monotone (side.trans sec))

private theorem gcd3_scale {t s x y : ℤ} (t0 : 0 ≤ t) :
    gcd3 (t*s) (t*x) (t*y)=t*gcd3 s x y := by
  unfold gcd3
  rw [Int.gcd_mul_left,Nat.cast_mul,←Int.eq_natAbs_of_nonneg t0,
    Int.gcd_mul_left,Nat.cast_mul,←Int.eq_natAbs_of_nonneg t0]

/-- A rectangle obtained by changing one direction is still divisible by
the thickness of the opposite strip. Its excess scale divides the gcd
of its two retained original corner coefficients. -/
theorem adjacent_rectangle_scale {s u v a b t : ℤ} (sp : 0 ≤ s)
    (tu : t∣u) (tv : t∣v) (ta : t∣s*a) (tb : t∣s*b) :
    t∣gcd3 s u v*(Int.gcd a b:ℤ) := by
  let c : ℤ := Int.gcd a b
  have de : (Int.gcd (s*a) (s*b):ℤ)=s*c := by
    rw [Int.gcd_mul_left,Nat.cast_mul,←Int.eq_natAbs_of_nonneg sp]
  have z : t∣s*c := de ▸ Int.dvd_coe_gcd ta tb
  change t ∣ gcd3 s u v*c
  rw [mul_comm,←gcd3_scale (show 0 ≤ c by positivity)]
  exact Int.dvd_coe_gcd (Int.dvd_coe_gcd (by simpa only [mul_comm] using z) (tu.mul_left _)) (tv.mul_left _)

/-- The retained primitive shape bounds the complementary intrinsic
denominator, with the old retained-side gcd as its only loss. -/
theorem adjacent_shape_cap {s H h t c a M : ℤ}
    (hp : 0<h) (cp : 0<c) (mp : 0 ≤ M)
    (base : s=h*H) (scale : t∣h*c) (height : s*a≤t*M) :
    a*H≤c*M := by
  have st := Int.le_of_dvd (mul_pos hp cp) scale
  apply (mul_le_mul_iff_right₀ hp).mp
  have u := mul_le_mul_of_nonneg_right st mp
  rw [base] at height
  nlinarith only [height,u]

/-- If the new rectangle contains the former minimum, bounding its
primitive shape immediately bounds the old physical scale. -/
theorem centred_shape_cap {s a e t M B : ℤ}
    (ep : 0<e) (ac : 1≤a) (sp : 0 ≤ s) (mp : 0 ≤ M)
    (scale : t∣e) (height : s*a≤t*M) (eB : e≤B) :
    s≤B*M := by
  have st := Int.le_of_dvd ep scale
  have u := mul_le_mul_of_nonneg_right (st.trans eB) mp
  have w := mul_le_mul_of_nonneg_left ac sp
  nlinarith only [height,u,w]

/-- The factor left in the new section after its physical complement
is removed is bounded by the fixed old side gcd. -/
theorem adjacent_section_cap {t h' j' k' e' N' j c : ℤ}
    (jp : 0<j) (cp : 0<c) (ep : 0<e')
    (hh : 1≤h') (jj : j≤j') (kk : 1≤k')
    (scale : t∣j*c) (restore : t=h'*j'*k') (sectionEq : N'=e'*k') :
    e'≤N' ∧ N'≤c*e' := by
  have st := Int.le_of_dvd (mul_pos jp cp) scale
  have jj0 : 0≤j' := (le_of_lt jp).trans jj
  have hj : j'≤h'*j' := le_mul_of_one_le_left jj0 hh
  have kj := mul_le_mul_of_nonneg_right (jj.trans hj) (by omega : 0≤k')
  have kcap : k'≤c := (mul_le_mul_iff_right₀ jp).mp (by
    rw [restore] at st
    exact kj.trans st)
  rw [sectionEq]
  exact ⟨by simpa using mul_le_mul_of_nonneg_left kk ep.le,
    by simpa only [mul_comm] using mul_le_mul_of_nonneg_right kcap ep.le⟩

/-- If one denominator is given in a finite range, a monic cubic Thue
equation with right side the fixed physical minimum bounds the other. -/
theorem monic_transfer {B : ℕ → ℕ → ℕ} (thue : ThueBound B)
    {a s h H X u e : ℤ} {M : ℕ}
    (hp : 0<h) (ep : 0<e) (em : e≤(M:ℤ))
    (Xp : 0<X) (lt : X<a*H)
    (sH : s=h*H)
    (eq : e^3+(s*a)^3=(h*X)^3+u^3) :
    let D := (a^3*H^3-X^3).toNat
    0<D ∧ D≤(a^3*H^3).toNat ∧ h≤(B D M:ℤ) := by
  dsimp only
  let δ := a^3*H^3-X^3
  let D := δ.toNat
  have cb : StrictMono (fun z : ℤ => z^3) := Odd.strictMono_pow (by decide)
  have dp : 0<δ := by
    have x := cb lt
    dsimp [δ]
    nlinarith only [x]
  have castD : (D:ℤ)=δ := Int.toNat_of_nonneg dp.le
  have Dp : 0<D := by exact_mod_cast (show (0:ℤ)<(D:ℤ) from castD ▸ dp)
  have dcap : D≤(a^3*H^3).toNat := Int.toNat_le_toNat (by dsimp [δ]; linarith only [pow_pos Xp 3])
  have nc (z : ℤ) : z^3 ≠ (D:ℤ) := by
    intro p
    have no := thue_gap_noncube (a:=((a*H:ℤ):ℚ)) (x:=(X:ℚ))
      (by exact_mod_cast (Xp.trans lt).ne') (by exact_mod_cast Xp.ne')
      (by exact_mod_cast lt.ne)
    apply no
    refine ⟨z,?_⟩
    rw [castD] at p
    push_cast
    exact_mod_cast (show z^3=(a*H)^3-X^3 by dsimp [δ] at p; rw [mul_pow]; exact p)
  refine ⟨Dp,dcap,thue D M u h e Dp nc hp ep em ?_⟩
  rw [castD]
  rw [sH] at eq
  dsimp [δ]
  linear_combination -eq

/-- The uniform monic Thue bound over the finite coefficient range induced
by one bounded primitive denominator. -/
def coefficientCap (B : ℕ → ℕ → ℕ) (D M : ℕ) : ℕ :=
  (Finset.range (D^3+1)).sup (fun n => B n M)

theorem one_denominator_box {B : ℕ → ℕ → ℕ} (thue : ThueBound B)
    {a h H s X u e : ℤ} {C M D : ℕ}
    (hp : 0<h) (Hp : 0<H) (ep : 0<e) (em : e≤(M:ℤ))
    (Xp : 0<X) (lt : X<a*H) (HC : H≤(C:ℤ)) (aHC : a*H≤(D:ℤ))
    (sH : s=h*H) (eq : e^3+(s*a)^3=(h*X)^3+u^3) :
    s≤(C*coefficientCap B D M:ℕ) := by
  obtain ⟨_,cap,bnd⟩ := monic_transfer thue hp ep em Xp lt sH eq
  have powcap : a^3*H^3≤(D:ℤ)^3 := by
    rw [←mul_pow]
    exact (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).monotone aHC
  have mem : (a^3*H^3-X^3).toNat ∈ Finset.range (D^3+1) := by
    apply Finset.mem_range.mpr
    have cap' := cap.trans (Int.toNat_le_toNat powcap)
    simpa only [←Nat.cast_pow,Int.toNat_natCast,Nat.lt_succ_iff] using cap'
  have sup : B (a^3*H^3-X^3).toNat M≤coefficientCap B D M :=
    Finset.le_sup (f:=fun n => B n M) mem
  rw [sH,Nat.cast_mul,mul_comm (C:ℤ)]
  exact mul_le_mul (bnd.trans (by exact_mod_cast sup)) HC Hp.le (by positivity)

open WholeSquareCanonicalPrimitive (transProd)
open WholeSquareCanonicalFibres (content computed_budget)
open WholeSquareCyclicContent (strip_iff flip_strip_dvd_content strip_dvd_content
  integral_factors transProd_factored)
open WholeSquareTransversalWidths (normalized)
open ResearchClaims (SortedRootGrid)

/-- Physical order of the bottom-right chart. -/
def bottomRight (a b c d s X Y U V e : ℤ) : Grid ℤ :=
  ![![e,X,Y], ![U,s*a,s*b], ![V,s*c,s*d]]

theorem strip_factors {a b c d s X Y U V e h j : ℤ}
    (hs : h∣s) (hx : h∣X) (hy : h∣Y) (js : j∣s) (ju : j∣U) (jv : j∣V) :
    h ∣ (content (bottomRight a b c d s X Y U V e):ℤ) ∧
    j ∣ (content (bottomRight a b c d s X Y U V e):ℤ) := by
  let g := bottomRight a b c d s X Y U V e
  constructor
  · apply dvd_trans _ (flip_strip_dvd_content g 0)
    apply (strip_iff (WholeSquareCyclicContent.flip g) 0 h).mpr
    intro k l hk
    fin_cases k <;> fin_cases l <;>
      first | contradiction | exact hx | exact hy | exact dvd_mul_of_dvd_left hs _
  · apply dvd_trans _ (strip_dvd_content g 0)
    apply (strip_iff g 0 j).mpr
    intro k l hk
    fin_cases k <;> fin_cases l <;>
      first | contradiction | exact ju | exact jv | exact dvd_mul_of_dvd_left js _

/-- Bounded section gives the full normalized score required by polar
completion. The divisor in this statement is the opposite-product content. -/
theorem full_score {a b c d s X Y U V e h j q N : ℤ}
    {g : Grid ℤ} (grid : g=bottomRight a b c d s X Y U V e)
    (hg : SortedRootGrid g) (pr : Primitive g)
    (hp : 0<h) (jp : 0<j) (qp : 0<q) (ep : 0<e)
    (bc : 0<b*c) (sc : s=h*j*q) (ns : N=e*q)
    (hx : h∣X) (hy : h∣Y) (ju : j∣U) (jv : j∣V) (cop : IsCoprime h j) :
    ∃ γ : ℤ, 0<γ ∧ (content g:ℤ)=h*j*γ ∧
      normalized g (Equiv.swap 1 2)*γ^2=b*c*N*q ∧
      normalized g (Equiv.swap 1 2)≤b*c*N^2 := by
  have Gp := (computed_budget (g:=g) ⟨hg,pr⟩).1
  have hs : h∣s := ⟨j*q,by rw [sc,mul_assoc]⟩
  have js : j∣s := ⟨h*q,by rw [sc]; ring⟩
  have factors : h∣(content g:ℤ) ∧ j∣(content g:ℤ) := by
    rw [grid]
    exact strip_factors hs hx hy js ju jv
  obtain ⟨γ,hG⟩ := cop.mul_dvd factors.1 factors.2
  have γp := pos_of_mul_pos_right (hG ▸ Gp) (mul_pos hp jp).le
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  obtain ⟨_,_,fac⟩ := integral_factors hg pr
  have exactScore : (content g:ℤ)^2*normalized g σ=transProd g σ :=
    Int.mul_ediv_cancel' ⟨_,transProd_factored hg pr fac σ⟩
  have tr : transProd g σ=e*(s*b)*(s*c) := by
    rw [grid]
    have z0 : σ 0 = 0 := by decide
    have z1 : σ 1 = 2 := by decide
    have z2 : σ 2 = 1 := by decide
    simp only [transProd,z0,z1,z2]
    rfl
  have core : normalized g σ*γ^2=b*c*N*q := by
    rw [tr,hG,sc] at exactScore
    apply mul_left_cancel₀ (pow_pos (mul_pos hp jp) 2).ne'
    rw [ns]
    linear_combination exactScore
  have score0 : 0≤normalized g σ :=
    (pos_of_mul_pos_left (core ▸ mul_pos (mul_pos bc (ns ▸ mul_pos ep qp)) qp)
      (sq_nonneg γ)).le
  have γ1 : 1≤γ^2 := by nlinarith only [show 1≤γ by omega, sq_nonneg (γ-1)]
  have qN : q≤N := by
    rw [ns]
    simpa using mul_le_mul_of_nonneg_right (show 1≤e by omega) qp.le
  have Np : 0<N := ns ▸ mul_pos ep qp
  refine ⟨γ,γp,hG,core,?_⟩
  calc normalized g σ = normalized g σ*1 := by ring
    _ ≤ normalized g σ*γ^2 := mul_le_mul_of_nonneg_left γ1 score0
    _ = b*c*N*q := core
    _ ≤ b*c*N*N := mul_le_mul_of_nonneg_left qN (mul_nonneg bc.le Np.le)
    _ = b*c*N^2 := by ring

/-- The numerators of either elliptic pair have the displayed single
denominator in lowest terms, even after considering each root on its own. -/
theorem scale_side_gcd {s x y Δ : ℤ} (eq : y^3-x^3=Δ*s^3) :
    gcd3 s x y = (Int.gcd s x : ℤ) := by
  let t : ℤ := Int.gcd s x
  have ts : t∣s := Int.gcd_dvd_left ..
  have tx : t∣x := Int.gcd_dvd_right ..
  have ty : t∣y := by
    apply (Int.pow_dvd_pow_iff (by decide : (3:ℕ)≠0)).mp
    rw [show y^3=x^3+Δ*s^3 by linarith only [eq]]
    exact dvd_add (pow_dvd_pow_of_dvd tx 3)
      (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd ts 3) Δ)
  unfold gcd3
  exact (Int.gcd_eq_left_iff_dvd (show 0 ≤ t by positivity)).mpr ty

/-- A supplied cap for either intrinsic denominator bounds both
denominators and the maximum root of the same physical grid. -/
theorem two_denominator_box {B : ℕ → ℕ → ℕ} (thue : ThueBound B)
    {a d s e X U h j H J : ℤ} {C M D : ℕ}
    (hp : 0<h) (jp : 0<j) (Hp : 0<H) (Jp : 0<J) (ep : 0<e) (em : e≤(M:ℤ))
    (Xp : 0<X) (Up : 0<U) (xl : X<s*a) (ul : U<s*a)
    (hx : h∣X) (ju : j∣U) (sH : s=h*H) (sJ : s=j*J)
    (eq : e^3+(s*a)^3=X^3+U^3)
    (cap : (H≤(C:ℤ) ∧ a*H≤(D:ℤ)) ∨ (J≤(C:ℤ) ∧ a*J≤(D:ℤ)))
    (d0 : 0 ≤ d) :
    let S : ℤ := (C*coefficientCap B D M:ℕ)
    s≤S ∧ H≤S ∧ J≤S ∧ s*d≤S*d := by
  have auxiliary {v L z u : ℤ} (vp : 0<v) (Lp : 0<L) (zp : 0<z) (zl : z<s*a)
      (dv : v∣z) (sL : s=v*L) (e' : e^3+(s*a)^3=z^3+u^3)
      (LC : L≤(C:ℤ)) (aLC : a*L≤(D:ℤ)) : s≤(C*coefficientCap B D M:ℕ) := by
    obtain ⟨t,ht⟩ := dv
    rw [ht] at zp zl e'
    have hlt : t<a*L := (mul_lt_mul_iff_right₀ vp).mp (by
      rw [sL] at zl
      simpa only [mul_assoc,mul_left_comm,mul_comm] using zl)
    exact one_denominator_box thue vp Lp ep em (pos_of_mul_pos_right zp vp.le)
      hlt LC aLC sL e'
  have ss : s≤(C*coefficientCap B D M:ℕ) := by
    rcases cap with ⟨hc,ha⟩|⟨hc,ha⟩
    · exact auxiliary hp Hp Xp xl hx sH eq hc ha
    · exact auxiliary (u:=X) jp Jp Up ul ju sJ (by linarith only [eq]) hc ha
  have hS : H ≤ s := by
    rw [sH]
    simpa using mul_le_mul_of_nonneg_right (show 1≤h by omega) Hp.le
  have jS : J ≤ s := by
    rw [sJ]
    simpa using mul_le_mul_of_nonneg_right (show 1≤j by omega) Jp.le
  exact ⟨ss,hS.trans ss,jS.trans ss,mul_le_mul_of_nonneg_right ss d0⟩

open WholeSquareNineCornerCharts (scale scale_dvd_iff)

private theorem scale_int_dvd (g : Grid ℤ) {i j r c : Fin 3} (hr : r≠i) (hc : c≠j) :
    (scale g i j : ℤ) ∣ g r c :=
  (scale_dvd_iff g i j _).mp dvd_rfl _ _ hr hc

/-- The two alternative charts changing the omitted column only.
Replacing the omitted row only is the transpose of this statement. -/
theorem same_rows_scale {a b c d s X Y U V e : ℤ} (sp : 0 ≤ s)
    (l : Fin 3) (hl : l≠0) :
    let g := bottomRight a b c d s X Y U V e
    let j := gcd3 s U V
    let c₀ : ℤ := if l=1 then Int.gcd b d else Int.gcd a c
    j ∣ (scale g 0 l : ℤ) ∧ (scale g 0 l : ℤ) ∣ j*c₀ := by
  dsimp only
  let g := bottomRight a b c d s X Y U V e
  let j := gcd3 s U V
  have d0 : j∣(Int.gcd s U:ℤ) := Int.gcd_dvd_left ..
  have ds := d0.trans (Int.gcd_dvd_left s U)
  have du := d0.trans (Int.gcd_dvd_right s U)
  have dv : j∣V := Int.gcd_dvd_right ..
  have dvj : j ∣ (scale g 0 l : ℤ) := by
    unfold j gcd3
    rw [Int.natCast_dvd_natCast]
    apply (scale_dvd_iff g 0 l _).mpr
    intro r k hr _
    fin_cases r <;> fin_cases k <;>
      first | contradiction | exact du | exact dv | exact dvd_mul_of_dvd_left ds _
  refine ⟨dvj,?_⟩
  have tU : (scale g 0 l : ℤ)∣U := scale_int_dvd g (r:=1) (c:=0) (by decide) (Ne.symm hl)
  have tV : (scale g 0 l : ℤ)∣V := scale_int_dvd g (r:=2) (c:=0) (by decide) (Ne.symm hl)
  fin_cases l
  · contradiction
  · exact adjacent_rectangle_scale sp tU tV
      (scale_int_dvd g (r:=1) (c:=2) (by decide) (by decide))
      (scale_int_dvd g (r:=2) (c:=2) (by decide) (by decide))
  · exact adjacent_rectangle_scale sp tU tV
      (scale_int_dvd g (r:=1) (c:=1) (by decide) (by decide))
      (scale_int_dvd g (r:=2) (c:=1) (by decide) (by decide))

/-- The four charts changing both omitted indices contain the physical
minimum and hence have scale dividing it. -/
theorem both_axes_scale {a b c d s X Y U V e : ℤ} {i j : Fin 3} (hi : i≠0) (hj : j≠0) :
    (scale (bottomRight a b c d s X Y U V e) i j : ℤ)∣e :=
  scale_int_dvd _ (r:=0) (c:=0) hi.symm hj.symm

/-- The nonminimum orientations cannot inherit a bounded section
parameter along an unbounded physical scale. -/
theorem other_complement_growth {a b c d s X Y U V e N' : ℤ}
    {g : Grid ℤ} (grid : g=bottomRight a b c d s X Y U V e)
    (hg : SortedRootGrid g) {r c' : Fin 3} (other : r≠0 ∨ c'≠0)
    (newSection : g r c'≤N') : (s*a)^2<(N')^3 := by
  have ep : 0<e := by simpa [grid,bottomRight] using hg.2.1 0 0
  have xp : 0<X := by simpa [grid,bottomRight] using hg.2.1 0 1
  have up : 0<U := by simpa [grid,bottomRight] using hg.2.1 1 0
  have xl : X<s*a := by
    simpa [grid,bottomRight] using (hg.2.2.2.1 1) (by decide : (0:Fin 3)<1)
  have ul : U<s*a := by
    simpa [grid,bottomRight] using (hg.2.2.1 1) (by decide : (0:Fin 3)<1)
  have eq : e^3+(s*a)^3=X^3+U^3 := by
    have eq₀ := hg.2.2.2.2 1 1
    rw [grid] at eq₀
    change (s*a)^3+e^3=U^3+X^3 at eq₀
    linarith only [eq₀]
  apply other_section_lower xp up ep xl ul eq _ newSection
  rcases other with hr|hc
  · have u₀ : U=g 1 0 := by rw [grid]; rfl
    calc min X U ≤ U := min_le_right _ _
      _ = g 1 0 := u₀
      _ ≤ g r 0 := (hg.2.2.2.1 0).monotone (by omega)
      _ ≤ g r c' := (hg.2.2.1 r).monotone (by omega)
  · have x₀ : X=g 0 1 := by rw [grid]; rfl
    calc min X U ≤ X := min_le_left _ _
      _ = g 0 1 := x₀
      _ ≤ g 0 c' := (hg.2.2.1 0).monotone (by omega)
      _ ≤ g r c' := (hg.2.2.2.1 c').monotone (by omega)

open WholeSquarePolarHeight (lineLast)
open WholeSquarePolarThue (thueMenuBound)

/-- The section supplies the full score input of the polar cutoff. A
polar bound can mark any of the six physical lines. -/
theorem polar_cutoff_of_section {a b c d s X Y U V e h j q N : ℤ}
    {g : Grid ℤ} (grid : g=bottomRight a b c d s X Y U V e)
    (hg : SortedRootGrid g) (pr : Primitive g)
    (hp : 0<h) (jp : 0<j) (qp : 0<q) (ep : 0<e)
    (bc : 0<b*c) (sc : s=h*j*q) (ns : N=e*q)
    (hx : h∣X) (hy : h∣Y) (ju : j∣U) (jv : j∣V) (cop : IsCoprime h j)
    (thue : ThueBound bugeaudGyoryBound) {P B K : ℕ} (nB : N≤(B:ℤ))
    (kB : b*c*(B:ℤ)^2≤(K:ℤ))
    (small : ∃ i, lineLast g i≤(P:ℤ) ∨ lineLast (fun a b => g b a) i≤(P:ℤ)) :
    g 2 2 < (3*(P:ℤ)^2)^2*(thueMenuBound bugeaudGyoryBound (3*P^2) K:ℤ)^3 := by
  obtain ⟨_,_,_,_,bound⟩ := full_score grid hg pr hp jp qp ep bc sc ns hx hy ju jv cop
  have Np : 0<N := ns ▸ mul_pos ep qp
  have scB : normalized g (Equiv.swap 1 2)≤(K:ℤ) :=
    (bound.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ Np.le nB 2) bc.le)).trans kB
  exact WholeSquarePolarCompletion.height_of_any_polar_and_transversal hg pr thue small
    ⟨Equiv.swap 1 2,scB⟩

#print axioms minimum_exterior
#print axioms other_section_lower
#print axioms adjacent_rectangle_scale
#print axioms adjacent_shape_cap
#print axioms centred_shape_cap
#print axioms adjacent_section_cap
#print axioms monic_transfer
#print axioms one_denominator_box
#print axioms strip_factors
#print axioms full_score
#print axioms scale_side_gcd
#print axioms two_denominator_box
#print axioms same_rows_scale
#print axioms both_axes_scale
#print axioms other_complement_growth
#print axioms polar_cutoff_of_section

end OMA.SemiMagicCubes.WholeSquareFixedSectionTransfer
