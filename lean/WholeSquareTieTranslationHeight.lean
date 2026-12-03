import WholeSquareTieTranslationPrimitive

/-! Scale splitting and height bounds in the two tied shape charts. -/
namespace OMA.SemiMagicCubes.WholeSquareTieTranslation

open ResearchClaims WholeSquarePrimitiveFiniteness

theorem corner_ratio {s : Shape} (hs : Admissible s) {G : ℤ} {g : Grid ℤ}
    (hg : SortedRootGrid g) (Gp : 0 < G) (m : Matches s G g) (h : Holds .diagonal g) :
    ((g 2 2:ℚ)/g 0 0)^3 = ((s.c:ℚ)*s.d)/((s.a:ℚ)*s.b) := by
  have a : 0<s.a := hs.1 0
  have b : 0<s.b := hs.1 1
  have e := (linear_tie hg Gp m .diagonal).mp h
  have w := m 2 2
  change g 2 2^3=g 0 0^3+G*((s.a+s.c)+(s.b+s.d)) at w
  have eq : s.a*s.b*g 2 2^3=s.c*s.d*g 0 0^3 := by
    rw [w]
    unfold coefficient constant span at e
    linear_combination -e
  have nz : (g 0 0:ℚ)≠0 := by exact_mod_cast (hg.2.1 0 0).ne'
  have ab : (s.a:ℚ)*s.b≠0 := by exact_mod_cast (mul_pos a b).ne'
  rw [div_pow]
  apply (div_eq_div_iff (pow_ne_zero _ nz) ab).mpr
  exact_mod_cast (show g 2 2^3*(s.a*s.b)=s.c*s.d*g 0 0^3 by linear_combination eq)

theorem transverse_ratio {s : Shape} (hs : Admissible s) {G : ℤ} {g : Grid ℤ}
    (hg : SortedRootGrid g) (Gp : 0 < G) (m : Matches s G g) (h : Holds .offDiagonal g) :
    ((g 2 0:ℚ)/g 0 2)^3 = ((s.c:ℚ)*s.b)/((s.a:ℚ)*s.d) := by
  have a : 0<s.a := hs.1 0
  have d : 0<s.d := hs.1 3
  have e := (linear_tie hg Gp m .offDiagonal).mp h
  have u := m 2 0
  have v := m 0 2
  change g 2 0^3=g 0 0^3+G*((s.a+s.c)+0) at u
  change g 0 2^3=g 0 0^3+G*(0+(s.b+s.d)) at v
  have eq : g 2 0^3*(s.a*s.d)=s.c*s.b*g 0 2^3 := by
    rw [u,v]
    unfold coefficient constant at e
    linear_combination e
  have nz : (g 0 2:ℚ)≠0 := by exact_mod_cast (hg.2.1 0 2).ne'
  have ad : (s.a:ℚ)*s.d≠0 := by exact_mod_cast (mul_pos a d).ne'
  rw [div_pow]
  exact (div_eq_div_iff (pow_ne_zero _ nz) ad).mpr (by exact_mod_cast eq)

/-- Separating the common root factor gives the same integral cofactor in
    the normalized gap and in the difference of the reduced cubes. -/
theorem ratio_scale_split {s : Shape} {t : ℚ} {i j k l : I} {w n d : ℤ} (wp : 0<w)
    (hx : (w*d)^3=cell s t i j) (hy : (w*n)^3=cell s t k l) :
    ∃ B : ℤ, offset s k l-offset s i j = w^3*B ∧ n^3-d^3=(t.den:ℤ)*B ∧
      IsCoprime (w^3) (t.den:ℤ) := by
  have a : w^3 ∣ cell s t i j := hx ▸ (by
    rw [mul_pow]
    exact dvd_mul_right _ _)
  have cp := (cell_den_coprime s t i j).of_isCoprime_of_dvd_left a
  obtain ⟨B,hB⟩ := common_cube_dvd_offset hx hy (dvd_mul_right _ _) (dvd_mul_right _ _)
  have e : w^3*(n^3-d^3) = (t.den:ℤ)*(offset s k l-offset s i j) := by
    rw [mul_sub,←mul_pow,←mul_pow,hy,hx]
    unfold cell
    ring
  refine ⟨B,hB,?_ ,cp⟩
  apply mul_left_cancel₀ (pow_ne_zero _ wp.ne')
  rw [e,hB]
  ring

private theorem cap_polynomial {s : Shape} (hs : Admissible s) (e : Tie) :
    4*|constant s e+coefficient s e*span s| ≤ (span s)^3 := by
  have ap : 0 < s.a := hs.1 0
  have bp : 0 < s.b := hs.1 1
  have cp : 0 < s.c := hs.1 2
  have dp : 0 < s.d := hs.1 3
  have Mp : 0 < span s := by unfold span; positivity
  have bound {x y z : ℤ} (xp : 0≤x) (yp : 0≤y) (zp : 0≤z)
      (xy : x+y ≤ span s) (zM : z ≤ span s) : 4*x*y*z ≤ (span s)^3 := by
    have e : 4*x*y ≤ (x+y)^2 := by nlinarith only [sq_nonneg (x-y)]
    have f := (pow_le_pow_left₀ (add_nonneg xp yp) xy 2)
    have h := mul_le_mul (e.trans f) zM zp (sq_nonneg (span s))
    nlinarith only [h]
  cases e
  · rw [show constant s .diagonal+coefficient s .diagonal*span s = s.c*s.d*span s by
      unfold constant coefficient; ring,abs_of_nonneg (by positivity)]
    simpa only [mul_assoc] using bound cp.le dp.le Mp.le (by unfold span; linarith only [ap,bp]) le_rfl
  · rw [show constant s .offDiagonal+coefficient s .offDiagonal*span s =
      s.a*s.d*(s.b+s.d)-s.c*s.b*(s.a+s.c) by unfold constant coefficient span; ring]
    have f := bound ap.le dp.le (add_nonneg bp.le dp.le)
      (by unfold span; linarith only [bp,cp]) (by unfold span; linarith only [ap,cp])
    have h := bound cp.le bp.le (add_nonneg ap.le cp.le)
      (by unfold span; linarith only [ap,dp]) (by unfold span; linarith only [bp,dp])
    have x : 0 ≤ (s.a*s.d*(s.b+s.d)) := by positivity
    have y : 0 ≤ (s.c*s.b*(s.a+s.c)) := by positivity
    by_cases q : 0 ≤ (s.a*s.d*(s.b+s.d)-s.c*s.b*(s.a+s.c))
    · rw [abs_of_nonneg q]
      linarith only [f,y]
    · rw [abs_of_neg (lt_of_not_ge q)]
      linarith only [h,x]

/-- Every tied primitive lift has an explicit height upper bound wholly in
    its reduced four-gap shape. -/
theorem height_of_span {s : Shape} (hs : Admissible s) {G : ℤ} {g : Grid ℤ} (hg : g ∈ candidates)
    (Gp : 0<G) (m : Matches s G g) {e : Tie} (h : Holds e g) :
    4*g 2 2^3 ≤ (span s)^3 := by
  let t := translation s e
  obtain ⟨dn,tr⟩ := translation_eq hs hg.1 Gp m h
  obtain ⟨_,eq⟩ := primitive_scale hg Gp m tr
  have den : (t.den:ℤ) ∣ coefficient s e := by
    have he : Rat.divInt (constant s e) (coefficient s e)=t := by
      rw [Rat.divInt_eq_div]; rfl
    rw [←he]
    exact Rat.den_dvd _ _
  obtain ⟨k,ke⟩ := den
  have kn : k ≠ 0 := by
    intro e
    apply dn
    rw [ke,e,mul_zero]
  have num : constant s e = t.num*k := by
    apply Int.cast_injective (α:=ℚ)
    push_cast
    have hc : t*(coefficient s e:ℚ) = (constant s e:ℚ) := by
      unfold t translation
      rw [div_mul_cancel₀ _ (by exact_mod_cast dn : (coefficient s e:ℚ)≠0)]
    rw [←hc,ke]
    push_cast
    rw [←mul_assoc,Rat.mul_den_eq_num]
  have c22 : cell s t 2 2=t.num+(t.den:ℤ)*span s := by
    change t.num+(t.den:ℤ)*((s.a+s.c)+(s.b+s.d))=_
    unfold span
    ring
  have mul : constant s e+coefficient s e*span s=k*g 2 2^3 := by
    rw [num,ke,eq 2 2,c22]
    ring
  have top : 0 ≤ g 2 2^3 := pow_nonneg (hg.1.2.1 2 2).le _
  have f := cap_polynomial hs e
  rw [mul,abs_mul,abs_of_nonneg top] at f
  have q := mul_le_mul_of_nonneg_right (Int.one_le_abs kn) top
  linarith only [q,f]

theorem finite_of_span (B : ℤ) :
    {g ∈ candidates | ∃ (s : Shape) (G : ℤ) (e : Tie),
      Admissible s ∧ 0<G ∧ Matches s G g ∧ Holds e g ∧ span s ≤ B}.Finite := by
  have box : {g : Grid ℤ | ∀ i j, g i j ∈ Set.Icc (1:ℤ) B}.Finite :=
    Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => Set.finite_Icc _ _
  apply box.subset
  rintro g ⟨hg,s,G,e,hs,Gp,m,h,bd⟩ i j
  have top := height_of_span hs hg Gp m h
  have le : g 2 2 ≤ span s := by
    apply (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).le_iff_le.mp
    have p : 0≤g 2 2^3 := pow_nonneg (hg.1.2.1 2 2).le _
    linarith only [top,p]
  refine ⟨hg.1.2.1 i j,?_⟩
  exact (((hg.1.2.2.1 i).monotone (Fin.le_last j)).trans
    ((hg.1.2.2.2.1 2).monotone (Fin.le_last i))).trans (le.trans bd)

#print axioms ratio_scale_split
#print axioms corner_ratio
#print axioms transverse_ratio
#print axioms height_of_span
#print axioms finite_of_span

end OMA.SemiMagicCubes.WholeSquareTieTranslation
