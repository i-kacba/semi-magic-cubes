import WholeSquareRootStepProduct
import WholeSquareNineCornerCharts
import WholeSquareShiftFinitenessBridge

/-! The normalized width of one rectangle and the exact ninth-root surface. -/
namespace OMA.SemiMagicCubes.WholeSquareRectangleWidth

open ResearchClaims WholeSquarePrimitiveFiniteness
open WholeSquareLocalGapContent (Corners box)
open WholeSquareNineCornerCharts (left right scale normalized P Q)
open WholeSquareShiftFinitenessBridge (SmoothSexticFiniteness points no_multiple_root)

def differences (r : Corners) : ℤ :=
  Int.gcd (r.b-r.a) (Int.gcd (r.c-r.a) (r.d-r.a) : ℤ)

def width (r : Corners) : ℤ := (r.d-r.a)/differences r

def Ordered (r : Corners) : Prop :=
  0<r.a ∧ r.a<r.b ∧ r.a<r.c ∧ r.b<r.d ∧ r.c<r.d ∧ r.b≠r.c

private def stretch (s : ℤ) (r : Corners) : Corners :=
  ⟨s*r.a,s*r.b,s*r.c,s*r.d⟩

private theorem clear_content (r : Corners) : stretch r.content r.reduced = r := by
  have ab := Int.gcd_dvd_left (Int.gcd r.a r.b : ℤ) (Int.gcd r.c r.d : ℤ)
  have cd := Int.gcd_dvd_right (Int.gcd r.a r.b : ℤ) (Int.gcd r.c r.d : ℤ)
  cases r
  simp only [stretch,Corners.reduced,Corners.mk.injEq]
  exact ⟨Int.mul_ediv_cancel' (ab.trans (Int.gcd_dvd_left ..)),
    Int.mul_ediv_cancel' (ab.trans (Int.gcd_dvd_right ..)),
    Int.mul_ediv_cancel' (cd.trans (Int.gcd_dvd_left ..)),
    Int.mul_ediv_cancel' (cd.trans (Int.gcd_dvd_right ..))⟩

private theorem content_stretch (s : ℤ) (sp : 0 ≤ s) (r : Corners) :
    (stretch s r).content = s*r.content := by
  simp [stretch,Corners.content,Int.gcd,Int.natAbs_mul,Nat.gcd_mul_left,
    Int.natAbs_of_nonneg sp]

private theorem diff_stretch (s : ℤ) (sp : 0 ≤ s) (r : Corners) :
    differences (stretch s r) = s*differences r := by
  simp [stretch,differences,←mul_sub,Int.gcd,Int.natAbs_mul,Nat.gcd_mul_left,
    Int.natAbs_of_nonneg sp]

private theorem diff_divisors (r : Corners) :
    differences r ∣ r.b-r.a ∧ differences r ∣ r.c-r.a ∧ differences r ∣ r.d-r.a := by
  exact ⟨Int.gcd_dvd_left ..,(Int.gcd_dvd_right ..).trans (Int.gcd_dvd_left ..),
    (Int.gcd_dvd_right ..).trans (Int.gcd_dvd_right ..)⟩

private theorem diff_pos {r : Corners} (h : Ordered r) : 0<differences r := by
  unfold differences
  exact_mod_cast Int.gcd_pos_of_ne_zero_left _ (sub_ne_zero.mpr h.2.1.ne')

theorem reduction {r : Corners} (h : Ordered r) (cube : r.additive) :
    Ordered r.reduced ∧ r.reduced.additive ∧ r.reduced.content=1 ∧
      width r.reduced=width r := by
  let s := r.content
  let t := r.reduced
  have sp : 0<s := Corners.content_pos h.1
  have eq : stretch s t=r := clear_content r
  have ord : Ordered t := by
    rw [←eq] at h
    simpa [Ordered,stretch,mul_pos_iff_of_pos_left sp,mul_lt_mul_iff_right₀ sp,sp.ne'] using h
  have add : t.additive := by
    rw [←eq] at cube
    simpa [Corners.additive,stretch,mul_pow,←mul_add,sp.ne'] using cube
  have c1 : t.content=1 := by
    have e := content_stretch s sp.le t
    rw [eq] at e
    apply mul_left_cancel₀ sp.ne'
    simpa using e.symm
  have w : width r = width t := by
    have d := diff_pos ord
    have ec : differences r=s*differences t := eq ▸ diff_stretch s sp.le t
    have ev : r.d-r.a=s*(t.d-t.a) := by
      rw [←eq]; simp [stretch,mul_sub]
    have w1 : differences r*width r=r.d-r.a := Int.mul_ediv_cancel' (diff_divisors r).2.2
    have w2 : differences t*width t=t.d-t.a := Int.mul_ediv_cancel' (diff_divisors t).2.2
    apply mul_left_cancel₀ (show differences r≠0 by rw [ec]; exact mul_ne_zero sp.ne' d.ne')
    calc
      _ = r.d-r.a := w1
      _ = s*(t.d-t.a) := ev
      _ = s*(differences t*width t) := by rw [w2]
      _ = _ := by rw [ec,mul_assoc]
  exact ⟨ord,add,c1,w.symm⟩

/-- All four edges share the local difference content, and the primitive
corner hypothesis allows its square to be charged to the mixed difference. -/
theorem square_divides_mixed {r : Corners} (cube : r.additive) (prim : r.content=1) :
    (differences r)^2 ∣ r.mixed := by
  obtain ⟨b,c,d⟩ := diff_divisors r
  have edge {u v : ℤ} (hu : differences r∣u-r.a) (hv : differences r∣v-r.a) :
      differences r∣u-v := by simpa using dvd_sub hu hv
  have cp : IsCoprime (differences r) r.d := by
    apply RationalGapDenominator.isCoprime_of_primes
    intro p hp hpd dp
    have ap : (p:ℤ) ∣ r.a := by simpa using dvd_sub dp (hpd.trans d)
    have bp : (p:ℤ) ∣ r.b := by simpa using dvd_add (hpd.trans b) ap
    have cp : (p:ℤ) ∣ r.c := by simpa using dvd_add (hpd.trans c) ap
    have div : (p:ℤ) ∣ r.content := Int.dvd_coe_gcd (Int.dvd_coe_gcd ap bp) (Int.dvd_coe_gcd cp dp)
    rw [prim] at div
    exact (Nat.prime_iff_prime_int.mp hp).not_isUnit (isUnit_of_dvd_one div)
  have dn : 0≤differences r := by unfold differences; positivity
  have co : IsCoprime (Int.gcd (differences r) (differences r):ℤ) r.d := by
    simpa [Int.gcd,Int.natAbs_of_nonneg dn,Int.toNat_of_nonneg dn] using cp
  simpa only [pow_two,Corners.mixed] using
    WholeSquareRootStepProduct.rectangle_product cube b (edge d c) c (edge d b) co

/-- The factor 5/8 comes from completing the square in the endpoint sum. -/
theorem primitive_height {r : Corners} (ord : Ordered r) (cube : r.additive)
    (prim : r.content=1) : 8*r.d < 5*(width r)^2 := by
  let S := r.a+r.d
  let L := r.d-r.a
  let D := r.mixed
  let T := r.b-r.c
  let G := differences r
  have sp : 0<S := add_pos ord.1 (ord.1.trans (ord.2.1.trans ord.2.2.2.1))
  have dp : 0<D := mixed_difference_pos _ _ _ _ ord.1 ord.2.1 ord.2.2.1 cube
  have gp : 0<G := diff_pos ord
  have e : 3*S*L^2 = 3*S*(S*D+D^2)+D^3+3*(S+D)*T^2 := by
    dsimp [S,L,D,T,Corners.mixed]
    unfold Corners.additive at cube
    linear_combination 4*cube
  have lt : S*D+D^2<L^2 := by
    apply (mul_lt_mul_iff_right₀ (mul_pos (by decide : (0:ℤ)<3) sp)).mp
    have pSD := mul_pos (by decide : (0:ℤ)<3) (add_pos sp dp)
    nlinarith only [e,pow_pos dp 3,mul_nonneg pSD.le (sq_nonneg T)]
  have sharp : 8*D*r.d < 5*L^2 := by
    have h : 2*D*r.d=D*(S+L) := by dsimp [S,L]; ring
    nlinarith only [h,lt,sq_nonneg (L-2*D)]
  have g2 : G^2≤D := Int.le_of_dvd dp (square_divides_mixed cube prim)
  have eq : G*width r=L := Int.mul_ediv_cancel' (diff_divisors r).2.2
  have dpos := ord.1.trans (ord.2.1.trans ord.2.2.2.1)
  apply (mul_lt_mul_iff_right₀ (pow_pos gp 2)).mp
  calc
    G^2*(8*r.d) ≤ 8*D*r.d := by
      nlinarith only [mul_le_mul_of_nonneg_right g2 dpos.le]
    _ < 5*L^2 := sharp
    _ = G^2*(5*(width r)^2) := by rw [←eq]; ring

/-- The width statistic on actual roots bounds the largest scaled-down root. -/
theorem reduced_height {r : Corners} (ord : Ordered r) (cube : r.additive) :
    8*r.reduced.d < 5*(width r)^2 := by
  obtain ⟨o,a,p,w⟩ := reduction ord cube
  simpa only [w] using primitive_height o a p

private theorem width_data {r : Corners} (o : Ordered r) (cube : r.additive)
    (pr : r.content=1) :
    ∃ B C W D : ℤ, 0<B ∧ 0<C ∧ B<W ∧ C<W ∧ B≠C ∧ W=width r ∧
      D=B+C-W ∧ 6 ∣ D ∧ 0<D ∧ B^3+C^3<W^3 ∧
      r.b=r.a+differences r*B ∧ r.c=r.a+differences r*C ∧ r.d=r.a+differences r*W := by
  let G := differences r
  let B := (r.b-r.a)/G
  let C := (r.c-r.a)/G
  let W := width r
  let D := B+C-W
  have gp : 0<G := diff_pos o
  have hb : G*B=r.b-r.a := Int.mul_ediv_cancel' (diff_divisors r).1
  have hc : G*C=r.c-r.a := Int.mul_ediv_cancel' (diff_divisors r).2.1
  have hw : G*W=r.d-r.a := Int.mul_ediv_cancel' (diff_divisors r).2.2
  have bp : 0<B := pos_of_mul_pos_right (hb ▸ sub_pos.mpr o.2.1) gp.le
  have cp : 0<C := pos_of_mul_pos_right (hc ▸ sub_pos.mpr o.2.2.1) gp.le
  have bw : B<W := (mul_lt_mul_iff_right₀ gp).mp (by rw [hb,hw,sub_lt_sub_iff_right]; exact o.2.2.2.1)
  have cw : C<W := (mul_lt_mul_iff_right₀ gp).mp (by rw [hc,hw,sub_lt_sub_iff_right]; exact o.2.2.2.2.1)
  have wp := bp.trans bw
  have ne : B≠C := by
    intro e
    rw [e,hc] at hb
    exact o.2.2.2.2.2 (by omega)
  have gd : G*D=r.mixed := by unfold Corners.mixed; dsimp [D]; linarith only [hb,hc,hw]
  have dp : 0<D := pos_of_mul_pos_right
    (gd ▸ mixed_difference_pos _ _ _ _ o.1 o.2.1 o.2.2.1 cube) gp.le
  have gD : G∣D := by
    obtain ⟨k,hk⟩ := square_divides_mixed cube pr
    refine ⟨k,mul_left_cancel₀ gp.ne' ?_⟩
    rw [gd,hk]; ring
  have six : (6:ℤ)∣D := by
    have h6 : (6:ℤ) ∣ r.mixed := six_dvd_mixed_difference _ _ _ _ cube
    have dm : r.mixed ∣ D^2 := by rw [←gd,pow_two]; exact mul_dvd_mul gD (dvd_refl _)
    have p2 : Prime (2:ℤ) := (Nat.prime_iff_prime_int.mp Nat.prime_two)
    have p3 : Prime (3:ℤ) := (Nat.prime_iff_prime_int.mp Nat.prime_three)
    have h2 := p2.dvd_of_dvd_pow (n:=2) ((by decide : (2:ℤ)∣6).trans (h6.trans dm))
    have h3 := p3.dvd_of_dvd_pow (n:=2) ((by decide : (3:ℤ)∣6).trans (h6.trans dm))
    exact (show IsCoprime (2:ℤ) 3 from ⟨-1,1,by decide⟩).mul_dvd h2 h3
  have cubic : B^3+C^3<W^3 := by
    by_contra! h
    have hB := mul_lt_mul_of_pos_right bw (sq_pos_of_pos bp)
    have hC := mul_lt_mul_of_pos_right cw (sq_pos_of_pos cp)
    have sq : W^2<B^2+C^2 := by
      apply lt_of_mul_lt_mul_right _ wp.le
      nlinarith only [h,hB,hC]
    have ed : r.b=r.a+G*B := by omega
    have ec : r.c=r.a+G*C := by omega
    have ew : r.d=r.a+G*W := by omega
    have poly : 3*r.a^2*D =
        3*r.a*G*(W^2-B^2-C^2)+G^2*(W^3-B^3-C^3) := by
      apply mul_left_cancel₀ gp.ne'
      unfold Corners.additive at cube
      rw [ed,ec,ew] at cube
      dsimp [D]
      linear_combination -cube
    have l := mul_pos (mul_pos (by decide : (0:ℤ)<3) (sq_pos_of_pos o.1)) dp
    have a := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (mul_nonneg (by decide : (0:ℤ)≤3) o.1.le) gp.le)
      (show W^2-B^2-C^2≤0 by linarith only [sq])
    have b := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg G)
      (show W^3-B^3-C^3≤0 by linarith only [h])
    linarith only [l,a,b,poly]
  exact ⟨B,C,W,D,bp,cp,bw,cw,ne,rfl,rfl,six,dp,cubic,by change r.b=r.a+G*B; linarith only [hb],
    by change r.c=r.a+G*C; linarith only [hc],by change r.d=r.a+G*W; linarith only [hw]⟩

private theorem strict_cube_sum {B C W : ℤ} (bp : 0<B) (cp : 0<C)
    (h : B^3+C^3<W^3) : (B+C)^3<4*W^3 := by
  have e : 4*(B^3+C^3)-(B+C)^3=3*(B+C)*(B-C)^2 := by ring
  nlinarith only [e,h,mul_nonneg (show 0≤3*(B+C) by positivity) (sq_nonneg (B-C))]

theorem width_minimum {r : Corners} (o : Ordered r) (e : r.additive) : 11≤width r := by
  obtain ⟨rOrd,rAdd,rPrim,eq⟩ := reduction o e
  obtain ⟨B,C,W,D,bp,cp,bw,_,_,w,d,six,dp,h,_⟩ := width_data rOrd rAdd rPrim
  have wp := bp.trans bw
  have hi := strict_cube_sum bp cp h
  have D6 := Int.le_of_dvd dp six
  rw [←eq,←w]
  by_contra! bad
  have le : 8*W≤5*(B+C) := by omega
  have cube := (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).monotone le
  nlinarith only [hi,cube,pow_pos wp 3]

theorem minimal_shape {r : Corners} (o : Ordered r) (e : r.additive) (w : width r=11) :
    r.reduced=⟨1,9,10,12⟩ ∨ r.reduced=⟨1,10,9,12⟩ := by
  obtain ⟨rOrd,rAdd,rPrim,eq⟩ := reduction o e
  let t := r.reduced
  obtain ⟨B,C,W,D,bp,cp,bw,cw,ne,we,de,six,dp,h,eb,ec,ed⟩ := width_data rOrd rAdd rPrim
  have W11 : W=11 := we.trans (eq.trans w)
  have D6 := Int.le_of_dvd dp six
  have hi := strict_cube_sum bp cp h
  have Dh : D=6 := by
    by_contra! ee
    have L : (18:ℤ)≤B+C := by omega
    have cn := (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).monotone L
    rw [W11] at hi
    norm_num at cn hi
    omega
  have BC : (B=8 ∧ C=9) ∨ (B=9 ∧ C=8) := by
    rw [W11] at bw cw h
    have roster : (B=7 ∧ C=10) ∨ (B=8 ∧ C=9) ∨
        (B=9 ∧ C=8) ∨ (B=10 ∧ C=7) := by omega
    rcases roster with ⟨rfl,rfl⟩|h'|h'|⟨rfl,rfl⟩
    · norm_num at h
    · exact Or.inl h'
    · exact Or.inr h'
    · norm_num at h
  have gp : 0<differences t := diff_pos rOrd
  have ap : 0<t.a := rOrd.1
  change t.b=t.a+differences t*B at eb
  change t.c=t.a+differences t*C at ec
  change t.d=t.a+differences t*W at ed
  have f : 18*(differences t)*(t.a-differences t)*(t.a+5*differences t)=0 := by
    rcases BC with ⟨be,ce⟩ | ⟨be,ce⟩
    all_goals
      have id : t.a^3+t.d^3=t.b^3+t.c^3 := rAdd
      rw [eb,ec,ed,be,ce,W11] at id
      linear_combination -id
  have root : t.a=differences t := by
    rcases mul_eq_zero.mp f with f|f
    · exact sub_eq_zero.mp ((mul_eq_zero.mp f).resolve_left
        (mul_ne_zero (by decide) gp.ne'))
    · linarith only [f,ap,gp]
  have g1 : differences t=1 := by
    have div : differences t ∣ t.content := by
      change differences t ∣ (Int.gcd (Int.gcd t.a t.b : ℤ) (Int.gcd t.c t.d : ℤ):ℤ)
      refine Int.dvd_coe_gcd (Int.dvd_coe_gcd ?_ ?_) (Int.dvd_coe_gcd ?_ ?_)
      · rw [root]
      · rw [eb,root]; exact dvd_add (dvd_refl _) (dvd_mul_right _ _)
      · rw [ec,root]; exact dvd_add (dvd_refl _) (dvd_mul_right _ _)
      · rw [ed,root]; exact dvd_add (dvd_refl _) (dvd_mul_right _ _)
    change t.content=1 at rPrim
    rw [rPrim] at div
    have bound := Int.le_of_dvd (by decide : (0:ℤ)<1) div
    omega
  rw [g1] at root eb ec ed
  change Corners.mk t.a t.b t.c t.d=⟨1,9,10,12⟩ ∨
    Corners.mk t.a t.b t.c t.d=⟨1,10,9,12⟩
  rcases BC with ⟨be,ce⟩|⟨be,ce⟩
  · left; simp [root,eb,ec,ed,be,ce,W11]
  · right; simp [root,eb,ec,ed,be,ce,W11]

/-- Two marks on the actual abelian surface, with one common ninth root. -/
structure Completion where
  x : ℚ
  y : ℚ
  u : ℚ
  v : ℚ
  w : ℚ

def table (r : Corners) (p : Completion) : Grid ℚ :=
  ![![(r.a:ℚ),r.b,p.u],![(r.c:ℚ),r.d,p.v],![p.x,p.y,p.w]]

def surface (r : Corners) : Set Completion :=
  {p | p.y^3+(r.a:ℚ)^3=p.x^3+(r.b:ℚ)^3 ∧
       p.v^3+(r.a:ℚ)^3=p.u^3+(r.c:ℚ)^3 ∧
       p.w^3+(r.a:ℚ)^3=p.x^3+p.u^3 ∧
       (∀ i j, 0<table r p i j) ∧ (table r p).Injective2}

private theorem cubeInj : Function.Injective (fun x : ℚ => x^3) :=
  (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).injective

private def triples (H K : ℚ) : Set (ℚ × ℚ × ℚ) :=
  {p | p.2.1^3=p.1^3+H ∧ p.2.2^3=p.1^3+K ∧ p.2.2≠0}

private theorem finite_triples (F : SmoothSexticFiniteness) {H K : ℚ}
    (hn : H≠0) (kn : K≠0) (hk : H≠K) : (triples H K).Finite := by
  let mark (p : ℚ × ℚ × ℚ) : ℚ × ℚ :=
    let z := p.1*p.2.1/p.2.2
    (z,2*p.1^3+H-z^3)
  have disc : (4*K-2*H)^2≠4*H^2 := by
    intro e
    apply mul_ne_zero kn (sub_ne_zero.mpr hk.symm)
    linear_combination e/16
  have fs := F (4*K-2*H) (H^2) (no_multiple_root
    (by exact_mod_cast pow_ne_zero 2 hn) (by exact_mod_cast disc))
  apply Set.Finite.of_injOn (f:=mark) (ht:=fs)
  · rintro ⟨x,y,z⟩ ⟨hy,hz,zn⟩
    let u := x*y/z
    have e : u^3*(x^3+K)=x^3*(x^3+H) := by
      dsimp [u]; rw [←hz,div_pow,mul_pow,div_mul_cancel₀ _ (pow_ne_zero _ zn),hy]
    change (2*x^3+H-u^3)^2=u^6+(4*K-2*H)*u^3+H^2
    linear_combination -4*e
  · rintro ⟨x,y,z⟩ ⟨hy,hz,_⟩ ⟨a,b,c⟩ ⟨hb,hc,_⟩ e
    obtain ⟨eqX,eqY⟩ := Prod.mk.inj e
    have xa : x=a := cubeInj (by
      change 2*x^3+H-(x*y/z)^3=2*a^3+H-(a*b/c)^3 at eqY
      change x*y/z=a*b/c at eqX
      rw [eqX] at eqY
      linarith only [eqY])
    subst a
    have yb : y=b := cubeInj (hy.trans hb.symm)
    have zc : z=c := cubeInj (hz.trans hc.symm)
    rw [yb,zc]

private theorem table_ne {r : Corners} {p : Completion} (hp : p∈surface r)
    {i j k l : Fin 3} (ne : (i,j)≠(k,l)) : table r p i j≠table r p k l := by
  intro eq
  have ⟨a,b⟩ := hp.2.2.2.2 eq
  exact ne (Prod.ext a b)

/-- One fixed side coordinate cuts the surface to a smooth-sextic slice.
The proof uses the ninth-root equation on every point. -/
theorem finite_x (F : SmoothSexticFiniteness) (r : Corners) (x : ℚ) :
    {p∈surface r | p.x=x}.Finite := by
  by_cases a : x=(r.a:ℚ)
  · apply Set.finite_empty.subset
    rintro p ⟨hp,hx⟩
    exact (table_ne hp (by decide : ((2,0):Fin 3 × Fin 3)≠(0,0))) (hx.trans a)
  by_cases c : x=(r.c:ℚ)
  · apply Set.finite_empty.subset
    rintro p ⟨hp,hx⟩
    exact (table_ne hp (by decide : ((2,0):Fin 3 × Fin 3)≠(1,0))) (hx.trans c)
  by_cases ac : (r.a:ℚ)=r.c
  · apply Set.finite_empty.subset
    rintro p ⟨hp,_⟩
    exact (table_ne hp (by decide : ((0,0):Fin 3 × Fin 3)≠(1,0))) ac
  let H : ℚ := (r.c:ℚ)^3-(r.a:ℚ)^3
  let K : ℚ := x^3-(r.a:ℚ)^3
  have hn : H≠0 := sub_ne_zero.mpr (cubeInj.ne (fun e => ac e.symm))
  have kn : K≠0 := sub_ne_zero.mpr (cubeInj.ne a)
  have hk : H≠K := by intro e; exact c (cubeInj (by dsimp [H,K] at e; linarith only [e]))
  apply Set.Finite.of_injOn (f:=fun p : Completion => (p.u,p.v,p.w)) (ht:=finite_triples F hn kn hk)
  · rintro p ⟨hp,hx⟩
    have wp : 0<p.w := hp.2.2.2.1 2 2
    refine ⟨by dsimp [H]; linarith only [hp.2.1],?_,wp.ne'⟩
    dsimp [K]
    linarith only [hp.2.2.1, congrArg (fun z : ℚ => z^3) hx]
  · rintro ⟨xl,yl,ul,vl,wl⟩ ⟨hl,exl⟩ ⟨xr,yr,ur,vr,wr⟩ ⟨hr,exr⟩ em
    obtain ⟨ue,ve,we⟩ := by simpa only [Prod.mk.injEq] using em
    have xe : xl=xr := exl.trans exr.symm
    have ye : yl=yr := cubeInj (by
      have l : yl^3+(r.a:ℚ)^3=xl^3+(r.b:ℚ)^3 := hl.1
      have h : yr^3+(r.a:ℚ)^3=xr^3+(r.b:ℚ)^3 := hr.1
      linarith only [l,h, congrArg (fun z : ℚ => z^3) xe])
    rw [xe,ye,ue,ve,we]

private def transpose (p : Completion) : Completion := ⟨p.u,p.v,p.x,p.y,p.w⟩
private def transposeCorners (r : Corners) : Corners := ⟨r.a,r.c,r.b,r.d⟩

private theorem transpose_table (r : Corners) (p : Completion) (i j : Fin 3) :
    table (transposeCorners r) (transpose p) i j=table r p j i := by
  fin_cases i <;> fin_cases j <;> rfl

theorem finite_u (F : SmoothSexticFiniteness) (r : Corners) (u : ℚ) :
    {p∈surface r | p.u=u}.Finite := by
  apply Set.Finite.of_injOn (f:=transpose) (ht:=finite_x F (transposeCorners r) u)
  · rintro p ⟨hp,he⟩
    refine ⟨⟨hp.2.1,hp.1,?_,?_,?_⟩,he⟩
    · simpa only [transpose,transposeCorners,add_comm p.u p.x,add_comm (p.u^3) (p.x^3)] using hp.2.2.1
    · intro i j
      rw [transpose_table]
      exact hp.2.2.2.1 j i
    · intro i j k l e
      rw [transpose_table,transpose_table] at e
      obtain ⟨jc,ir⟩ := hp.2.2.2.2 e
      exact ⟨ir,jc⟩
  · intro p _ q _ e
    exact congrArg transpose e

/-- Fixing the normalized ninth root also gives a finite slice, including
the minimum chart. This projection uses the negative of one side root. -/
theorem finite_w (F : SmoothSexticFiniteness) {r : Corners} (ord : Ordered r) (w : ℚ) :
    {p∈surface r | p.w=w}.Finite := by
  by_cases wp : 0<w
  · let H : ℚ := (r.b:ℚ)^3-(r.a:ℚ)^3
    let K : ℚ := -(r.a:ℚ)^3-w^3
    have ap : 0<(r.a:ℚ) := by exact_mod_cast ord.1
    have bp : (r.a:ℚ)<r.b := by exact_mod_cast ord.2.1
    have hn : 0<H := sub_pos.mpr (by gcongr)
    have kn : K<0 := by dsimp [K]; nlinarith only [pow_pos ap 3,pow_pos wp 3]
    apply Set.Finite.of_injOn (f:=fun p : Completion => (p.x,p.y,-p.u))
      (ht:=finite_triples F hn.ne' kn.ne (ne_of_gt (kn.trans hn)))
    · rintro p ⟨hp,hw⟩
      have up : 0<p.u := hp.2.2.2.1 0 2
      refine ⟨by dsimp [H]; linarith only [hp.1],?_,neg_ne_zero.mpr up.ne'⟩
      dsimp [K]
      rw [show (-p.u)^3= -(p.u^3) by ring]
      linarith only [hp.2.2.1,congrArg (fun z : ℚ => z^3) hw]
    · rintro ⟨xl,yl,ul,vl,wl⟩ ⟨hl,exl⟩ ⟨xr,yr,ur,vr,wr⟩ ⟨hr,exr⟩ em
      obtain ⟨xe,ye,ue⟩ := by simpa only [Prod.mk.injEq,neg_inj] using em
      have we : wl=wr := exl.trans exr.symm
      have ve : vl=vr := cubeInj (by
        have l : vl^3+(r.a:ℚ)^3=ul^3+(r.c:ℚ)^3 := hl.2.1
        have h : vr^3+(r.a:ℚ)^3=ur^3+(r.c:ℚ)^3 := hr.2.1
        linarith only [l,h,congrArg (fun z : ℚ => z^3) ue])
      rw [xe,ye,ue,ve,we]
  · apply Set.finite_empty.subset
    rintro p ⟨hp,h⟩
    exact wp (h ▸ hp.2.2.2.1 2 2)

def rectangle (g : Grid ℤ) (i j : Fin 3) : Corners :=
  box g (left i) (right i) (left j) (right j)

private theorem pair_order (i : Fin 3) : left i<right i := by
  fin_cases i <;> decide

theorem grid_rectangle {g : Grid ℤ} (hg : SortedRootGrid g) (i j : Fin 3) :
    Ordered (rectangle g i j) ∧ (rectangle g i j).additive := by
  have ir := pair_order i
  have jr := pair_order j
  refine ⟨⟨hg.2.1 _ _,hg.2.2.1 _ jr,hg.2.2.2.1 _ ir,
    hg.2.2.2.1 _ ir,hg.2.2.1 _ jr,?_⟩,?_⟩
  · intro e
    exact ir.ne (hg.1 e).1
  · change g (left i) (left j)^3+g (right i) (right j)^3=
      g (left i) (right j)^3+g (right i) (left j)^3
    linarith only [AxialSearch.rectangle hg (left i) (right i) (left j) (right j)]

private def perm (i : Fin 3) : Fin 3 → Fin 3 := ![left i,right i,i]

private theorem perm_inj (i : Fin 3) : Function.Injective (perm i) := by
  fin_cases i <;> decide

private theorem perm_surj (i : Fin 3) : Function.Surjective (perm i) := by
  fin_cases i <;> decide

private theorem content_eq (g : Grid ℤ) (i j : Fin 3) :
    (rectangle g i j).content=(scale g i j:ℤ) := by
  simp [rectangle,box,Corners.content,scale,Int.gcd,Nat.gcd_assoc]

def completion (g : Grid ℤ) (i j : Fin 3) : Completion :=
  ⟨normalized g i j i (left j),normalized g i j i (right j),
    normalized g i j (left i) j,normalized g i j (right i) j,normalized g i j i j⟩

private theorem chart_table {g : Grid ℤ} (hg : SortedRootGrid g) (i j : Fin 3) :
    table (rectangle g i j).reduced (completion g i j) =
      fun k l => normalized g i j (perm i k) (perm j l) := by
  let r := rectangle g i j
  have s0 : (r.content:ℚ)≠0 := by
    exact_mod_cast (Corners.content_pos ((grid_rectangle hg i j).1.1)).ne'
  have cq {z q : ℤ} (e : r.content*z=q) : (z:ℚ)=(q:ℚ)/(scale g i j:ℚ) := by
    rw [←show (r.content:ℚ)=(scale g i j:ℚ) by exact_mod_cast content_eq g i j]
    apply (eq_div_iff s0).mpr
    exact_mod_cast (mul_comm z r.content).trans e
  have se := clear_content r
  have a := cq (congrArg Corners.a se)
  have b := cq (congrArg Corners.b se)
  have c := cq (congrArg Corners.c se)
  have d := cq (congrArg Corners.d se)
  funext k l
  fin_cases k <;> fin_cases l <;> first | exact a | exact b | exact c | exact d | rfl

theorem grid_completion {g : Grid ℤ} (hg : SortedRootGrid g) (i j : Fin 3) :
    completion g i j ∈ surface (rectangle g i j).reduced := by
  let t := table (rectangle g i j).reduced (completion g i j)
  have chart : t = _ := chart_table hg i j
  have recEq (a b c d : Fin 3) : t a c^3+t b d^3=t a d^3+t b c^3 := by
    rw [chart]
    simp only [normalized,div_pow,←add_div]
    congr 1
    have raw := AxialSearch.rectangle hg (perm i a) (perm i b) (perm j c) (perm j d)
    rw [add_comm (g (perm i b) (perm j c)^3)] at raw
    exact_mod_cast raw
  have sp : (0:ℚ)<(scale g i j:ℚ) := by exact_mod_cast WholeSquareNineCornerCharts.scale_pos hg i j
  have ve : t 1 2^3+t 0 0^3=t 0 2^3+t 1 0^3 := by linarith only [recEq 1 0 2 0]
  refine ⟨recEq 2 0 1 0,ve,recEq 2 0 2 0,?_,?_⟩
  · intro a b
    change 0<t a b
    rw [chart]
    exact div_pos (by exact_mod_cast hg.2.1 (perm i a) (perm j b)) sp
  · intro a c b d h
    change t a b=t c d at h
    rw [chart] at h
    have e := (div_left_inj' sp.ne').mp h
    have eq : g (perm i a) (perm j b)=g (perm i c) (perm j d) := by exact_mod_cast e
    obtain ⟨e1,e2⟩ := hg.1 eq
    exact ⟨perm_inj i e1,perm_inj j e2⟩

private theorem chart_inj (i j : Fin 3) :
    Set.InjOn (fun g : Grid ℤ => ((rectangle g i j).reduced,completion g i j)) candidates := by
  intro g hg h hh eq
  have tt := congrArg (fun q : Corners × Completion => table q.1 q.2) eq
  change table _ _ = table _ _ at tt
  rw [chart_table hg.1 i j,chart_table hh.1 i j] at tt
  have ee (r c : Fin 3) : normalized g i j r c=normalized h i j r c := by
    obtain ⟨a,rfl⟩ := perm_surj i r
    obtain ⟨b,rfl⟩ := perm_surj j c
    exact congrFun (congrFun tt a) b
  apply WholeSquareProjectiveUniform.normalize_inj hg hh
  funext r c
  have gn : (scale g i j:ℚ)≠0 := by exact_mod_cast (WholeSquareNineCornerCharts.scale_pos hg.1 i j).ne'
  have hn : (scale h i j:ℚ)≠0 := by exact_mod_cast (WholeSquareNineCornerCharts.scale_pos hh.1 i j).ne'
  have e := congrArg₂ (· / ·) (ee r c) (ee 0 0)
  simpa only [normalized,WholeSquareProjectiveUniform.normalize,div_div_div_cancel_right₀ gn,
    div_div_div_cancel_right₀ hn] using e

def minimumWidth (g : Grid ℤ) : ℤ :=
  (Finset.univ.image (fun p : Fin 3 × Fin 3 => width (rectangle g p.1 p.2))).min'
    (Finset.univ_nonempty.image _)

theorem minimum_width_le (g : Grid ℤ) (B : ℤ) :
    minimumWidth g≤B ↔ ∃ i j : Fin 3, width (rectangle g i j)≤B := by
  constructor
  · intro h
    obtain ⟨p,_,ep⟩ := Finset.mem_image.mp (Finset.min'_mem
      (Finset.univ.image (fun p : Fin 3 × Fin 3 => width (rectangle g p.1 p.2))) _)
    exact ⟨p.1,p.2,ep.trans_le h⟩
  · rintro ⟨i,j,h⟩
    exact (Finset.min'_le _ _ (Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩)).trans h

theorem grid_minimum_width {g : Grid ℤ} (hg : SortedRootGrid g) :
    11 ≤ minimumWidth g := by
  obtain ⟨i,j,h⟩ := (minimum_width_le g (minimumWidth g)).mp (le_refl _)
  obtain ⟨ord,eq⟩ := grid_rectangle hg i j
  exact (width_minimum ord eq).trans h

theorem grid_minimal_shape {g : Grid ℤ} (hg : SortedRootGrid g) (h : minimumWidth g=11) :
    ∃ i j : Fin 3, (rectangle g i j).reduced=⟨1,9,10,12⟩ ∨
      (rectangle g i j).reduced=⟨1,10,9,12⟩ := by
  obtain ⟨i,j,w⟩ := (minimum_width_le g 11).mp h.le
  obtain ⟨ord,eq⟩ := grid_rectangle hg i j
  exact ⟨i,j,minimal_shape ord eq (le_antisymm w (width_minimum ord eq))⟩

def smallShapes (B : ℤ) : Set Corners :=
  {r | Ordered r ∧ r.additive ∧ r.content=1 ∧ 8*r.d<5*B^2}

theorem finite_shapes (B : ℤ) : (smallShapes B).Finite := by
  let I := Set.Icc (1:ℤ) (5*B^2)
  let boxSet := I ×ˢ (I ×ˢ (I ×ˢ I))
  have boxFin : boxSet.Finite := by
    have fi : I.Finite := Set.finite_Icc _ _
    exact fi.prod (fi.prod (fi.prod fi))
  apply (boxFin.image (fun p : ℤ × ℤ × ℤ × ℤ => Corners.mk p.1 p.2.1 p.2.2.1 p.2.2.2)).subset
  rintro r ⟨ord,_,_,cap⟩
  obtain ⟨ap,ab,ac,bd,cd,_⟩ := ord
  refine ⟨(r.a,r.b,r.c,r.d),?_,by cases r; rfl⟩
  change (1≤r.a ∧ r.a≤5*B^2) ∧ (1≤r.b ∧ r.b≤5*B^2) ∧
    (1≤r.c ∧ r.c≤5*B^2) ∧ (1≤r.d ∧ r.d≤5*B^2)
  omega

theorem grid_shape {B : ℤ} {g : Grid ℤ} (hg : SortedRootGrid g) (i j : Fin 3)
    (bound : width (rectangle g i j)≤B) : (rectangle g i j).reduced∈smallShapes B := by
  obtain ⟨ord,eq⟩ := grid_rectangle hg i j
  obtain ⟨ord',eq',prim,_⟩ := reduction ord eq
  have pos := (show (0:ℤ)≤11 by decide).trans (width_minimum ord eq)
  have sq := pow_le_pow_left₀ pos bound 2
  exact ⟨ord',eq',prim,(reduced_height ord eq).trans_le (mul_le_mul_of_nonneg_left sq (by decide))⟩

/-- Finiteness of the rational completions of the explicitly finite shape box
implies finiteness of the entire primitive slice of bounded minimum width. -/
theorem finite_min_width (B : ℤ) {S : Corners → Set Completion}
    (finite : ∀ r∈smallShapes B, (S r).Finite) :
    {g∈candidates | ∃ i j : Fin 3, width (rectangle g i j)≤B ∧
        completion g i j∈S (rectangle g i j).reduced}.Finite := by
  let X := ⋃ r ∈ smallShapes B, (fun p => (r,p)) '' S r
  have xf : X.Finite := (finite_shapes B).biUnion fun r hr => (finite r hr).image _
  have f (i j : Fin 3) :
      {g∈candidates | width (rectangle g i j)≤B ∧
          completion g i j∈S (rectangle g i j).reduced}.Finite := by
    apply Set.Finite.of_injOn (ht:=xf) (f:=fun g => ((rectangle g i j).reduced,completion g i j))
    · rintro g ⟨hg,w,z⟩
      exact Set.mem_iUnion₂.mpr ⟨_,grid_shape hg.1 _ _ w,_,z,rfl⟩
    · exact (chart_inj i j).mono (fun _ hg => hg.1)
  apply (Set.finite_iUnion (fun i : Fin 3 => Set.finite_iUnion (f i))).subset
  rintro g ⟨hg,i,j,hw,hm⟩
  exact Set.mem_iUnion₂.mpr ⟨i,j,hg,hw,hm⟩

theorem finite_min_width_surface (B : ℤ)
    (finite : ∀ r∈smallShapes B, (surface r).Finite) :
    {g∈candidates | ∃ i j : Fin 3, width (rectangle g i j)≤B}.Finite := by
  exact (finite_min_width B finite).subset (fun g ⟨hg,i,j,w⟩ => ⟨hg,i,j,w,grid_completion hg.1 i j⟩)

def sideStarts (H : ℤ) (M : ℕ) : Set ℚ :=
  {x | 0<x ∧ x.den≤M ∧ ∃ y : ℚ, y^3-x^3=(H:ℚ)}

theorem finite_side_starts {H : ℤ} (hp : 0<H) (M : ℕ) : (sideStarts H M).Finite := by
  let I := Set.Icc (1:ℤ) (H*(M:ℤ)^3)
  let J := Set.Icc 1 M
  apply (((Set.finite_Icc _ _ : I.Finite).prod (Set.finite_Icc _ _ : J.Finite)).image
      (fun p : ℤ × ℕ => (p.1:ℚ)/p.2)).subset
  rintro x ⟨xp,dm,y,e⟩
  have den := WholeSquareCenterSlopeFilter.equal_den_of_cube_gap e
  have pden : (0:ℚ)<x.den := by exact_mod_cast x.den_pos
  have xn : (x.num:ℚ)=x*x.den := Rat.mul_den_eq_num x |>.symm
  have yn : (y.num:ℚ)=y*x.den := by rw [←den]; exact Rat.mul_den_eq_num y |>.symm
  have npos : (0:ℤ)<x.num := by exact_mod_cast (show (0:ℚ)<x.num by rw [xn]; positivity)
  have cm : StrictMono (fun q : ℤ => q^3) := Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)
  have gap : y.num^3-x.num^3=H*(x.den:ℤ)^3 := by
    apply Int.cast_injective (α:=ℚ)
    push_cast
    rw [xn,yn]
    linear_combination (x.den:ℚ)^3*e
  have ord : x.num<y.num := cm.lt_iff_lt.mp (by
    linarith only [gap,mul_pos hp (pow_pos (show (0:ℤ)<x.den by exact_mod_cast x.den_pos) 3)])
  have sq := AxialSearch.square_lt_cube_gap npos ord
  have lin : y.num≤y.num^2 := by
    nlinarith only [mul_nonneg (show 0≤y.num by omega) (show 0≤y.num-1 by omega)]
  have denLim : (x.den:ℤ)^3≤(M:ℤ)^3 := cm.monotone (by exact_mod_cast dm)
  have h := (lin.trans (sq.le.trans_eq gap)).trans (mul_le_mul_of_nonneg_left denLim hp.le)
  exact ⟨(x.num,x.den),⟨⟨by omega,ord.le.trans h⟩,x.den_pos,dm⟩,Rat.num_div_den x⟩

private theorem finite_completion_den (F : SmoothSexticFiniteness) {r : Corners}
    (ord : Ordered r) (M : ℕ) : {p∈surface r | p.x.den≤M ∨ p.u.den≤M}.Finite := by
  have h : 0<r.b^3-r.a^3 := sub_pos.mpr ((Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)) ord.2.1)
  have k : 0<r.c^3-r.a^3 := sub_pos.mpr ((Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)) ord.2.2.1)
  have fx := (finite_side_starts h M).biUnion fun x _ => finite_x F r x
  have fu := (finite_side_starts k M).biUnion fun u _ => finite_u F r u
  apply (fx.union fu).subset
  rintro p ⟨hp,dx|du⟩
  · left
    refine Set.mem_iUnion₂.mpr ⟨p.x,⟨hp.2.2.2.1 2 0,dx,p.y,?_⟩,hp,rfl⟩
    push_cast
    linarith only [hp.1]
  · right
    refine Set.mem_iUnion₂.mpr ⟨p.u,⟨hp.2.2.2.1 0 2,du,p.v,?_⟩,hp,rfl⟩
    push_cast
    linarith only [hp.2.1]

/-- At the same chosen rectangle, one bounded intrinsic side denominator
suffices for qualitative finiteness. The other denominator is unrestricted. -/
theorem finite_width_one_denominator (F : SmoothSexticFiniteness) (B : ℤ) (M : ℕ) :
    {g∈candidates | ∃ i j : Fin 3, width (rectangle g i j)≤B ∧
        (P g i j≤M ∨ Q g i j≤M)}.Finite := by
  let S (r : Corners) := {p∈surface r | p.x.den≤M ∨ p.u.den≤M}
  have fs : ∀ r∈smallShapes B, (S r).Finite := fun _ h => finite_completion_den F h.1 M
  exact (finite_min_width B fs).subset
    (fun g ⟨hg,i,j,w,d⟩ => ⟨hg,i,j,w,grid_completion hg.1 i j,d⟩)

/-- Four side entries are bounded by the two physical gaps. The ninth entry
is bounded by the sum of two side cubes, even when it is the largest root. -/
theorem height_of_rectangle {g : Grid ℤ} (hg : SortedRootGrid g) (i j : Fin 3) :
    g 2 2^2 < 4*((rectangle g i j).d)^3 := by
  let r := rectangle g i j
  let x := g i (left j)
  let y := g i (right j)
  let u := g (left i) j
  let v := g (right i) j
  let e := g i j
  let M := max r.d (max y v)
  have ord : Ordered r := (grid_rectangle hg i j).1
  obtain ⟨ap,ab,ac,bd,cd,_⟩ := ord
  have dp := ap.trans (ab.trans bd)
  have d2 : 1<r.d := by omega
  have dpow : r.d^2<r.d^3 := by
    nlinarith only [mul_pos (sq_pos_of_pos dp) (sub_pos.mpr d2)]
  have mp : 0<M := dp.trans_le (le_max_left ..)
  have xy : x<y := hg.2.2.1 i (pair_order j)
  have uv : u<v := hg.2.2.2.1 j (pair_order i)
  have mono := Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)
  have eqY : y^3-x^3=r.b^3-r.a^3 := by
    change g i (right j)^3-g i (left j)^3 =
      g (left i) (right j)^3-g (left i) (left j)^3
    linarith only [AxialSearch.rectangle hg i (left i) (right j) (left j)]
  have eqV : v^3-u^3=r.c^3-r.a^3 := by
    change g (right i) j^3-g (left i) j^3 =
      g (right i) (left j)^3-g (left i) (left j)^3
    linarith only [AxialSearch.rectangle hg (right i) (left i) j (left j)]
  have ys : y^2<r.d^3 := (AxialSearch.square_lt_cube_gap (hg.2.1 _ _) xy).trans
    (by rw [eqY]; linarith only [mono bd,pow_pos ap 3])
  have vs : v^2<r.d^3 := (AxialSearch.square_lt_cube_gap (hg.2.1 _ _) uv).trans
    (by rw [eqV]; linarith only [mono cd,pow_pos ap 3])
  have ms : M^2<r.d^3 := by
    rcases le_total r.d (max y v) with h|h
    · dsimp [M]
      rw [max_eq_right h]
      rcases le_total y v with h'|h'
      · rwa [max_eq_right h']
      · rwa [max_eq_left h']
    · simpa only [M,max_eq_left h] using dpow
  have yM : y≤M := (le_max_left ..).trans (le_max_right ..)
  have vM : v≤M := (le_max_right ..).trans (le_max_right ..)
  have xM : x≤M := xy.le.trans yM
  have uM : u≤M := uv.le.trans vM
  have nw : e^3+r.a^3=x^3+u^3 := by
    exact (AxialSearch.rectangle hg i (left i) j (left j)).trans (add_comm _ _)
  have eM : e<2*M := by
    by_contra! h
    nlinarith only [nw,mono.monotone h,mono.monotone xM,mono.monotone uM,pow_pos ap 3,pow_pos mp 3]
  have zd : g 2 2≤2*M := by
    obtain ⟨k,ek⟩ := perm_surj i 2
    obtain ⟨l,el⟩ := perm_surj j 2
    have eq : g 2 2=g (perm i k) (perm j l) := by rw [ek,el]
    rw [eq]
    have big : M≤2*M := by omega
    have dM : r.d≤2*M := (le_max_left ..).trans big
    fin_cases k <;> fin_cases l
    · exact (ab.trans bd).le.trans dM
    · exact bd.le.trans dM
    · exact uM.trans big
    · exact cd.le.trans dM
    · exact dM
    · exact vM.trans big
    · exact xM.trans big
    · exact yM.trans big
    · exact eM.le
  have zs := pow_le_pow_left₀ (hg.2.1 2 2).le zd 2
  nlinarith only [zs,ms]

theorem height_of_scale {g : Grid ℤ} (hg : SortedRootGrid g) (i j : Fin 3)
    {B S : ℤ} (w : width (rectangle g i j)≤B) (s : (scale g i j:ℤ)≤S) :
    g 2 2^2 < 4*(S*(5*B^2))^3 := by
  let r := rectangle g i j
  have sh := grid_shape hg i j w
  have sp : 0<(scale g i j:ℤ) := by exact_mod_cast WholeSquareNineCornerCharts.scale_pos hg i j
  have dp : 0<r.reduced.d := sh.1.1.trans (sh.1.2.1.trans sh.1.2.2.2.1)
  have v : 8*r.reduced.d<5*B^2 := sh.2.2.2
  have rb : r.reduced.d≤5*B^2 := by omega
  have comp : r.d=(scale g i j:ℤ)*r.reduced.d := by
    have e : r.content*r.reduced.d=r.d := congrArg Corners.d (clear_content r)
    rw [←content_eq]
    exact e.symm
  have cut : r.d≤S*(5*B^2) := by
    rw [comp]
    exact mul_le_mul s rb dp.le (sp.le.trans s)
  have mono := Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)
  exact (height_of_rectangle hg i j).trans_le
    (mul_le_mul_of_nonneg_left (mono.monotone cut) (by decide))

#print axioms finite_side_starts
#print axioms finite_width_one_denominator
#print axioms height_of_rectangle
#print axioms height_of_scale

#print axioms finite_x
#print axioms finite_u
#print axioms finite_w
#print axioms grid_rectangle
#print axioms grid_completion
#print axioms minimum_width_le
#print axioms grid_minimum_width
#print axioms grid_minimal_shape
#print axioms finite_shapes
#print axioms grid_shape
#print axioms finite_min_width
#print axioms finite_min_width_surface

#print axioms reduction
#print axioms square_divides_mixed
#print axioms primitive_height
#print axioms reduced_height
#print axioms width_minimum
#print axioms minimal_shape
end OMA.SemiMagicCubes.WholeSquareRectangleWidth
