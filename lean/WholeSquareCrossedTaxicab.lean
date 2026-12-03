import ThreeRationalTranslates

/-! Simultaneous taxicab equalities at a normalized maximal corner. -/
namespace OMA.SemiMagicCubes.WholeSquareCrossedTaxicab

open CubeProgressions ThreeRationalTranslates

private theorem cube_mono : StrictMono (fun x : ℚ => x^3) :=
  Odd.strictMono_pow (R := ℚ) (by decide : Odd 3)

/-- The two alternate coordinates obtained from the tangent formula on a
    fixed cube-difference curve. -/
def stepY (y w : ℚ) : ℚ := w*(2*y^3-w^3)/(y^3+w^3)
def stepW (y w : ℚ) : ℚ := y*(2*w^3-y^3)/(y^3+w^3)

theorem step_preserves_gap {y w : ℚ} (hn : y^3+w^3 ≠ 0) :
    stepY y w ^ 3 - stepW y w ^ 3 = y^3-w^3 := by
  unfold stepY stepW
  field_simp [hn]
  ring

theorem step_descends {y w : ℚ} (hw : 0<w) (hwy : w<y) (near : y^3<2*w^3) :
    0 < stepW y w ∧ stepW y w < stepY y w ∧ stepY y w < w := by
  have hy : 0<y := hw.trans hwy
  have gap := cube_mono hwy
  have den : 0 < y^3+w^3 := add_pos (pow_pos hy _) (pow_pos hw _)
  have wpos : 0 < stepW y w := div_pos (mul_pos hy (sub_pos.mpr near)) den
  have lt1 : stepW y w < stepY y w := cube_mono.lt_iff_lt.mp (by
    linarith [step_preserves_gap den.ne'])
  refine ⟨wpos,lt1,?_⟩
  unfold stepY
  apply (div_lt_iff₀ den).mpr
  exact mul_lt_mul_of_pos_left (by linarith) hw

theorem near_one_twice {x : ℚ} (hx : 99/100<x) (h1 : x<1) :
    let y₀ := stepY 1 x
    let w₀ := stepW 1 x
    let y₁ := stepY y₀ w₀
    let w₁ := stepW y₀ w₀
    0<w₁ ∧ w₁<y₁ ∧ y₁<w₀ ∧ w₀<y₀ ∧ y₀<x ∧
      x^3+y₀^3-1=w₀^3 ∧ x^3+y₁^3-1=w₁^3 := by
  dsimp only
  have xp : 0 < x := by linarith
  have xCubeLow : 97/100 < x^3 := lt_trans (by norm_num) (cube_mono hx)
  have xCubeHi : x^3 < 1 := by simpa using cube_mono h1
  have s₀ := step_descends xp h1 (show (1:ℚ)^3<2*x^3 by norm_num; linarith)
  have den : 0 < 1+x^3 := by positivity
  have numY : x*(2-x^3)<103/100 := by
    have g := mul_lt_mul_of_pos_right h1 (show 0<2-x^3 by linarith)
    linarith
  have rel : (9/10:ℚ)*stepY 1 x < stepW 1 x := by
    have ineq : (9/10:ℚ)*(x*(2-x^3)) < 2*x^3-1 := by
      linarith only [xCubeLow,numY]
    have frac := (div_lt_div_iff_of_pos_right den).mpr ineq
    simpa only [stepY, stepW, one_pow, one_mul, mul_one, mul_div_assoc] using frac
  have cubed : ((9/10:ℚ)*stepY 1 x)^3 < stepW 1 x ^ 3 := cube_mono rel
  rw [mul_pow] at cubed
  have yy : 0 < stepY 1 x := s₀.1.trans s₀.2.1
  have wy : stepY 1 x ^ 3 < 2*stepW 1 x ^ 3 := by
    have coeff : 0 < ((2:ℚ)*(9/10)^3-1)*stepY 1 x ^ 3 :=
      mul_pos (by norm_num) (pow_pos yy _)
    nlinarith only [cubed, coeff]
  obtain ⟨n₀,n₁,n₂⟩ := step_descends s₀.1 s₀.2.1 wy
  have first := step_preserves_gap (y := 1) (w := x) (by simpa using den.ne')
  have second := step_preserves_gap (y := stepY 1 x) (w := stepW 1 x)
    (add_pos (pow_pos yy 3) (pow_pos s₀.1 3)).ne'
  norm_num only [one_pow] at first
  exact ⟨n₀,n₁,n₂,s₀.2.1,s₀.2.2,by linarith,by linarith⟩

private theorem stepY_one (x : ℚ) (hp : 0<x) :
    stepY 1 x = 3*(x/(1+x^3))-x := by
  have hn : (1:ℚ)+x^3 ≠ 0 := (by positivity : 0 < 1+x^3).ne'
  unfold stepY
  norm_num only [one_pow]
  field_simp [hn]
  ring

theorem stepY_near_one_strictAnti : StrictAntiOn (stepY 1) (Set.Ioo (99/100 : ℚ) 1) := by
  intro x hx y hy hxy
  change (99/100:ℚ) < x ∧ x < 1 at hx
  change (99/100:ℚ) < y ∧ y < 1 at hy
  have xp : 0<x := by linarith
  have yp : 0<y := by linarith
  have prod : (1:ℚ)<x*y*(x+y) := by
    calc
      (1:ℚ) < (99/100)*(99/100)*(99/100+99/100) := by norm_num
      _ < x*y*(x+y) := by gcongr <;> linarith
  have numer : y*(1+x^3)<x*(1+y^3) := by
    have q := mul_pos (sub_pos.mpr hxy) (sub_pos.mpr prod)
    have e : x*(1+y^3)-y*(1+x^3) = (y-x)*(x*y*(x+y)-1) := by ring
    linarith
  have frac : y/(1+y^3)<x/(1+x^3) := (div_lt_div_iff₀ (by positivity) (by positivity)).mpr numer
  rw [stepY_one x xp, stepY_one y yp]
  linarith

/-- The first projected taxicab curve is parametrized by homogeneous quartics. -/
theorem projected_quartic_identity (s r : ℚ) :
    (s*(r^3+s^3))^3 + (s*(2*r^3-s^3))^3 =
      (r*(r^3+s^3))^3 + (r*(2*s^3-r^3))^3 := by
  ring

theorem projected_quartic_basepoint_free {F : Type*} [Field F] [CharZero F] {s r : F}
    (nonzero : s≠0 ∨ r≠0) :
    ¬ (s*(r^3+s^3)=0 ∧ s*(2*r^3-s^3)=0 ∧ r*(r^3+s^3)=0 ∧ r*(2*s^3-r^3)=0) := by
  rintro ⟨sx,sy,rx,ry⟩
  rcases nonzero with sn|rn
  · have h₀ := (mul_eq_zero.mp sx).resolve_left sn
    have h₁ := (mul_eq_zero.mp sy).resolve_left sn
    exact (pow_ne_zero 3 sn) (by linear_combination (2*h₀-h₁)/3 : s^3=0)
  · have h₀ := (mul_eq_zero.mp rx).resolve_left rn
    have h₁ := (mul_eq_zero.mp ry).resolve_left rn
    exact (pow_ne_zero 3 rn) (by linear_combination (2*h₀-h₁)/3 : r^3=0)

/-- Only the affine normalization and denominator bounds enter this finite menu. -/
def smallRationals (B : ℕ) : Set ℚ := {q | 0<q ∧ q<1 ∧ q.den≤B}

theorem smallRationals_finite (B : ℕ) : (smallRationals B).Finite := by
  have fin : (Set.Icc (0:ℤ) (B:ℤ) ×ˢ Set.Icc (1:ℕ) B).Finite :=
    (Set.finite_Icc _ _).prod (Set.finite_Icc _ _)
  apply (fin.image (fun (n,d) => (n:ℚ)/(d:ℚ))).subset
  intro q hq
  obtain ⟨hq0,hq1,hden⟩ := hq
  have hd : (0:ℚ)<q.den := by exact_mod_cast q.den_pos
  have hn : 0≤q.num := Rat.num_nonneg.mpr hq0.le
  have hnd : q.num < (q.den : ℤ) := by
    have h := (div_lt_iff₀ hd).mp (show (q.num:ℚ)/q.den<1 by rwa [Rat.num_div_den])
    rw [one_mul] at h
    exact_mod_cast h
  have hdB : (q.den:ℤ) ≤ B := by exact_mod_cast hden
  exact ⟨(q.num,q.den), ⟨⟨hn,hnd.le.trans hdB⟩,⟨q.den_pos,hden⟩⟩, Rat.num_div_den q⟩

/-- Two taxicab equalities sharing the pair `(x,1)` allow both normalized
    edge denominators simultaneously to exceed arbitrary thresholds. `x'`
    occupies the unused position of the first edge. -/
theorem two_surfaces_unbounded (M N : ℕ) :
    ∃ x x' y₀ y₁ w₀ w₁ : ℚ,
      0<w₁ ∧ w₁<y₁ ∧ y₁<w₀ ∧ w₀<y₀ ∧ y₀<x ∧ x<x' ∧ x'<1 ∧
      M < (x.den.lcm x'.den) ∧ N < (y₀.den.lcm y₁.den) ∧
      x^3+y₀^3-1=w₀^3 ∧ x^3+y₁^3-1=w₁^3 := by
  let I := Set.Ioo (99/100:ℚ) 1
  let bad : Set ℚ := {x | x∈I ∧ stepY 1 x ∈ smallRationals N}
  have hbad : bad.Finite := by
    apply Set.Finite.of_injOn (f := stepY 1) (ht := smallRationals_finite N)
    · exact fun _ hx => hx.2
    · exact stepY_near_one_strictAnti.injOn.mono (fun _ hx => hx.1)
  have inf : I.Infinite := Set.Ioo_infinite (by norm_num)
  obtain ⟨x, hI, hn⟩ := (inf.sdiff ((smallRationals_finite M).union hbad)).nonempty
  have xx : 0<x := by have := hI.1; linarith
  obtain ⟨a,b,c,d,e,f,g⟩ := near_one_twice hI.1 hI.2
  let y₀ := stepY 1 x
  let y₁ := stepY y₀ (stepW 1 x)
  let x' := (x+1)/2
  have hy₀ : 0<y₀ := (a.trans b).trans (c.trans d)
  have hy₁ : 0<y₁ := a.trans b
  have xden : M<x.den := lt_of_not_ge (fun h => hn (Or.inl ⟨xx,hI.2,h⟩))
  have yden : N<y₀.den := lt_of_not_ge (fun h => hn (Or.inr ⟨hI,⟨hy₀,e.trans hI.2,h⟩⟩))
  have hxD := Nat.le_of_dvd (Nat.lcm_pos x.den_pos x'.den_pos) (Nat.dvd_lcm_left x.den x'.den)
  have hyD := Nat.le_of_dvd (Nat.lcm_pos y₀.den_pos y₁.den_pos) (Nat.dvd_lcm_left y₀.den y₁.den)
  exact ⟨x,x',y₀,y₁,stepW 1 x,stepW y₀ (stepW 1 x),a,b,c,d,e,
    by dsimp [x']; linarith [hI.2],by dsimp [x']; linarith [hI.2],
    xden.trans_le hxD,yden.trans_le hyD,f,g⟩

/-- The two taxicab equations at one crossing coordinate when the opposing
    positive edge has both coordinates fixed. -/
def Completes (x₀ x₁ y : ℚ) : Prop :=
  0<y ∧ ∃ w₀ w₁ : ℚ, 0<w₀ ∧ 0<w₁ ∧ x₀^3+y^3-1=w₀^3 ∧ x₁^3+y^3-1=w₁^3

theorem completes_iff {x₀ x₁ y : ℚ} (order : x₀<x₁) (h1 : x₁<1) :
    Completes x₀ x₁ y ↔ x₀^3+y^3-1 ∈ starts (x₁^3-x₀^3) (1-x₀^3) := by
  have hH : 0 < x₁^3-x₀^3 := sub_pos.mpr (cube_mono order)
  have hx0 : x₀^3 < 1 := by simpa using cube_mono (order.trans h1)
  constructor
  · rintro ⟨hy,w₀,w₁,hw₀,hw₁,eq₀,eq₁⟩
    exact ⟨eq₀.symm ▸ pow_pos hw₀ _,⟨w₀,eq₀.symm⟩,⟨w₁,by linarith⟩,⟨y,by ring⟩⟩
  · rintro ⟨pos,⟨w₀,e₀⟩,⟨w₁,e₁⟩,_⟩
    have py : 0 < y := cube_mono.lt_iff_lt.mp (by norm_num; linarith)
    have p₀ : 0<w₀ := cube_mono.lt_iff_lt.mp (by norm_num; linarith)
    have p₁ : 0<w₁ := cube_mono.lt_iff_lt.mp (by norm_num; linarith)
    exact ⟨py,w₀,w₁,p₀,p₁,e₀.symm,by linarith⟩

/-- The genus-ten finiteness input is external to these implications. -/
def ShiftFiniteness : Prop := ∀ H K : ℚ, 0<H → H<K → (starts H K).Finite

theorem fixed_edge_finite (F : ShiftFiniteness) {x₀ x₁ : ℚ} (lt : x₀<x₁) (last : x₁<1) :
    {y | Completes x₀ x₁ y}.Finite := by
  have hp := sub_pos.mpr (cube_mono lt)
  have hk : x₁^3-x₀^3<1-x₀^3 := by have q := cube_mono last; norm_num at q; linarith
  apply Set.Finite.of_injOn (f := fun y => x₀^3+y^3-1) (ht := F _ _ hp hk)
  · exact fun _ h => (completes_iff lt last).mp h
  · intro y _ z _ eq
    exact cube_mono.injective (by linarith)

/-- A bound for the denominator of one positive edge implies a finite menu
    for every completing root on the other edge, conditional on Faltings. -/
theorem bounded_edge_finite (F : ShiftFiniteness) (M : ℕ) :
    {y | ∃ x₀∈smallRationals M, ∃ x₁∈smallRationals M, x₀<x₁ ∧ Completes x₀ x₁ y}.Finite := by
  let one (x₀ x₁ : ℚ) := {y | x₀<x₁ ∧ Completes x₀ x₁ y}
  have hh : (⋃ x₀ ∈ smallRationals M, ⋃ x₁ ∈ smallRationals M, one x₀ x₁).Finite :=
    (smallRationals_finite M).biUnion fun x₀ _ =>
      (smallRationals_finite M).biUnion fun x₁ hx₁ => by
        by_cases ord : x₀<x₁
        · exact (fixed_edge_finite F ord hx₁.2.1).subset (fun _ hy => hy.2)
        · exact Set.finite_empty.subset (fun _ hy => (ord hy.1).elim)
  refine hh.subset ?_
  rintro y ⟨x₀,h₀,x₁,h₁,lt,cy⟩
  exact Set.mem_iUnion₂.mpr ⟨x₀,h₀,Set.mem_iUnion₂.mpr ⟨x₁,h₁,lt,cy⟩⟩

/-- The conclusion is a bound function in the first endpoint denominator.
    No effectivity or independence from that denominator follows. -/
theorem other_denominator_bound (F : ShiftFiniteness) (M : ℕ) : ∃ B : ℕ,
    ∀ x₀ x₁ y₀ y₁ : ℚ, 0<x₀ → x₀<x₁ → x₁<1 → x₀.den.lcm x₁.den≤M →
      Completes x₀ x₁ y₀ → Completes x₀ x₁ y₁ → y₀.den.lcm y₁.den≤B := by
  obtain ⟨N,hN⟩ := ((bounded_edge_finite F M).image Rat.den).bddAbove
  refine ⟨N*N,?_⟩
  intro x₀ x₁ y₀ y₁ p ord top bound c₀ c₁
  have hpos := Nat.lcm_pos x₀.den_pos x₁.den_pos
  have hx₀ : x₀ ∈ smallRationals M := ⟨p,ord.trans top,
    (Nat.le_of_dvd hpos (Nat.dvd_lcm_left x₀.den x₁.den)).trans bound⟩
  have hx₁ : x₁ ∈ smallRationals M := ⟨p.trans ord,top,
    (Nat.le_of_dvd hpos (Nat.dvd_lcm_right x₀.den x₁.den)).trans bound⟩
  have yBound (y : ℚ) (h : Completes x₀ x₁ y) : y.den ≤ N :=
    hN ⟨y,⟨x₀,hx₀,x₁,hx₁,ord,h⟩,rfl⟩
  have leProd := Nat.le_of_dvd (Nat.mul_pos y₀.den_pos y₁.den_pos) (Nat.lcm_dvd_mul y₀.den y₁.den)
  exact leProd.trans (Nat.mul_le_mul (yBound y₀ c₀) (yBound y₁ c₁))

/-- Two height-transition inequalities would yield an absolute cap if their
    cross-coefficients have product strictly smaller than one. -/
theorem height_contraction {x y A B p q : ℝ} (hp : 0≤p) (hq : 0≤q)
    (subcritical : p*q<1) (a : x≤A+p*y) (b : y≤B+q*x) :
    x ≤ (A+p*B)/(1-p*q) ∧ y ≤ (B+q*A)/(1-p*q) := by
  have h := sub_pos.mpr subcritical
  constructor
  · apply (le_div_iff₀ h).mpr
    nlinarith only [a,mul_le_mul_of_nonneg_left b hp]
  · apply (le_div_iff₀ h).mpr
    nlinarith only [b,mul_le_mul_of_nonneg_left a hq]

#print axioms step_preserves_gap
#print axioms step_descends
#print axioms near_one_twice
#print axioms stepY_near_one_strictAnti
#print axioms projected_quartic_identity
#print axioms projected_quartic_basepoint_free
#print axioms smallRationals_finite
#print axioms two_surfaces_unbounded
#print axioms completes_iff
#print axioms fixed_edge_finite
#print axioms bounded_edge_finite
#print axioms other_denominator_bound
#print axioms height_contraction

end OMA.SemiMagicCubes.WholeSquareCrossedTaxicab
