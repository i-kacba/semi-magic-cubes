import WholeSquareCornerComplementProduct
import WholeSquareRectangleTorus
import WholeSquareSpectralModuli
import WholeSquareCyclicGrowth
import CubeProgressions

/-! The two complement factorizations on one reciprocal sextic. -/
namespace OMA.SemiMagicCubes.WholeSquareComplementSexticMarks

open ResearchClaims WholeSquarePrimitiveFiniteness
open WholeSquareProjectiveUniform (normalize_mem normalized)
open WholeSquareRectangleTorus (quotient Ordered grid_shape)
open WholeSquareCornerComplementProduct (level parameter mark marked)
open WholeSquareShiftFinitenessBridge (points)
open WholeSquareSpectralModuli (quotientCurve quotient_elliptic quotientJ)

def diagonal (g : Grid ℚ) : ℚ × ℚ := (quotient g 1 1, quotient g 2 2)
def crossed (g : Grid ℚ) : ℚ × ℚ := (quotient g 1 2, quotient g 2 1)

def reciprocal (P : ℚ × ℚ) : ℚ × ℚ := (P.1⁻¹, P.2/P.1^3)

theorem mark_swap {u v : ℚ} (hu : u ≠ 0) (hv : v ≠ 0) :
    mark (v,u) = reciprocal (mark (u,v)) := by
  apply Prod.ext
  · exact (inv_div _ _).symm
  · change 2*v^3-((v/u)^3+1) = (2*u^3-((u/v)^3+1))/(u/v)^3
    field_simp [hu,hv]
    ring

theorem mark_negative {u v : ℚ} (uv : 0 < u) (u1 : u < 1)
    (vp : 0 < v) (v1 : v < 1) : (mark (u,v)).2 < 0 := by
  let mono := Odd.strictMono_pow (R := ℚ) (by decide : Odd 3)
  have a : u^3 < 1 := by simpa using mono u1
  have b : 1 < (u/v)^3/u^3 := by
    rw [show (u/v)^3/u^3 = 1/v^3 by rw [div_pow]; field_simp [uv.ne',vp.ne']]
    apply (lt_div_iff₀ (pow_pos vp 3)).2
    simpa using mono v1
  have c := (lt_div_iff₀ (pow_pos uv 3)).1 b
  change 2*u^3-((u/v)^3+1) < 0
  linarith only [a,c]

theorem both_on_sextic {g : Grid ℚ} (hg : g ∈ normalized) :
    let Q := level (diagonal g).1 (diagonal g).2
    0 < Q ∧ Q < 1 ∧ mark (diagonal g) ∈ points (4*Q-2) 1 ∧
      mark (crossed g) ∈ points (4*Q-2) 1 := by
  obtain ⟨⟨dp,db,dc,ba,ca,a1⟩,hd⟩ := grid_shape hg
  let mono := Odd.strictMono_pow (R := ℚ) (by decide : Odd 3)
  let a := quotient g 1 1
  let d := quotient g 2 2
  let Q := level a d
  change 0 < Q ∧ Q < 1 ∧ mark (diagonal g) ∈ points (4*Q-2) 1 ∧
    mark (crossed g) ∈ points (4*Q-2) 1
  have da := db.trans ba
  have ap : 0 < a^3 := dp.trans da
  have aG : 0 < 1-a^3 := sub_pos.mpr a1
  have dG : 0 < 1-d^3 := sub_pos.mpr (da.trans a1)
  have q1 : Q < 1 := (mul_lt_mul_of_pos_right (sub_lt_self 1 ap) dG).trans
    (by simpa using sub_lt_self 1 dp)
  have nz {x : ℚ} (h : 0 < x^3) : x ≠ 0 :=
    (mono.lt_iff_lt.mp (by simpa using h)).ne'
  exact ⟨mul_pos aG dG,q1,marked (nz dp) rfl,marked (nz (dp.trans dc)) hd.symm⟩

theorem physical_marks {g : Grid ℤ} (hg : g ∈ candidates) :
    let q := WholeSquareProjectiveUniform.normalize g
    mark (diagonal q) ∈ points (4*parameter g-2) 1 ∧
      mark (crossed q) ∈ points (4*parameter g-2) 1 := by
  let q := WholeSquareProjectiveUniform.normalize g
  have nz (i j : Fin 3) : (g i j : ℚ) ≠ 0 := by exact_mod_cast (hg.1.2.1 i j).ne'
  have e (j : Fin 3) : quotient q j j = WholeSquareCanonicalFibres.ratio g j := by
    unfold q quotient WholeSquareProjectiveUniform.normalize WholeSquareCanonicalFibres.ratio
    field_simp [nz]
  have hL : level (diagonal q).1 (diagonal q).2 = parameter g := by
    change level (quotient q 1 1) (quotient q 2 2) = _
    rw [e,e]
    rfl
  have h := (both_on_sextic (normalize_mem hg)).2.2
  change mark (diagonal q) ∈ points (4*level (diagonal q).1 (diagonal q).2-2) 1 ∧
    mark (crossed q) ∈ points (4*level (diagonal q).1 (diagonal q).2-2) 1 at h
  exact hL ▸ h

theorem mark_separation {a b c d : ℚ} (h : Ordered (a^3) (b^3) (c^3) (d^3)) :
    0 < (mark (b,c)).1 ∧ 1 < (mark (a,d)).1 ∧
    (mark (b,c)).1 < (mark (a,d)).1 ∧ ((mark (b,c)).1)⁻¹ < (mark (a,d)).1 := by
  obtain ⟨dp,db,dc,ba,ca,_⟩ := h
  let mono := Odd.strictMono_pow (R := ℚ) (by decide : Odd 3)
  have pd : 0 < d := mono.lt_iff_lt.mp (by simpa using dp)
  have hdb := mono.lt_iff_lt.mp db
  have hdc := mono.lt_iff_lt.mp dc
  have hba := mono.lt_iff_lt.mp ba
  have hca := mono.lt_iff_lt.mp ca
  have pb := pd.trans hdb
  have pc := pd.trans hdc
  change 0 < b/c ∧ 1 < a/d ∧ b/c < a/d ∧ (b/c)⁻¹ < a/d
  rw [inv_div]
  refine ⟨div_pos pb pc,(one_lt_div pd).2 (hdb.trans hba),?_,?_⟩
  · apply (div_lt_div_iff₀ pc pd).2
    exact (mul_lt_mul_of_pos_right hba pd).trans (mul_lt_mul_of_pos_left hdc (pb.trans hba))
  · apply (div_lt_div_iff₀ pb pd).2
    exact (mul_lt_mul_of_pos_right hca pd).trans (mul_lt_mul_of_pos_left hdb (pc.trans hca))

theorem reciprocal_coordinate_strict {p q : ℚ} (pp : 0 < p) (qp : 0 < q)
    (h : q < p) (hi : q⁻¹ < p) : q+q⁻¹ < p+p⁻¹ := by
  have eq : p+p⁻¹-(q+q⁻¹)=(p-q)*(p-q⁻¹)/p := by
    field_simp [pp.ne',qp.ne']
    ring
  apply sub_pos.mp
  rw [eq]
  exact div_pos (mul_pos (sub_pos.mpr h) (sub_pos.mpr hi)) pp

theorem grid_orbit_separation {g : Grid ℚ} (hg : g ∈ normalized) :
    let p := mark (diagonal g)
    let q := mark (crossed g)
    q.1+q.1⁻¹ < p.1+p.1⁻¹ := by
  have h := mark_separation (grid_shape hg).1
  exact reciprocal_coordinate_strict (zero_lt_one.trans h.2.1) h.1 h.2.2.1 h.2.2.2

/-- On the negative ordinate branch the reciprocal coordinate detects
exactly the orbit under reciprocal inversion and ordinate sign. -/
theorem reciprocal_orbit {s : ℚ} {p q : ℚ × ℚ}
    (hp : p ∈ points s 1) (hq : q ∈ points s 1)
    (pp : 0 < p.1) (qp : 0 < q.1) (py : p.2 < 0) (qy : q.2 < 0) :
    q.1+q.1⁻¹ = p.1+p.1⁻¹ ↔ q=p ∨ q=reciprocal p := by
  have ordinates {a b : ℚ} (a0 : a<0) (b0 : b<0) (e : a^2=b^2) : a=b := by
    have prod : (a-b)*(a+b)=0 := by linear_combination e
    exact sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_right (by linarith))
  constructor
  · intro e
    have eq : (q.1-p.1)*(q.1-p.1⁻¹) = q.1*(q.1+q.1⁻¹-(p.1+p.1⁻¹)) := by
      field_simp [pp.ne',qp.ne']
      ring
    rw [e,sub_self,mul_zero] at eq
    change p.2^2=p.1^6+s*p.1^3+1 at hp
    change q.2^2=q.1^6+s*q.1^3+1 at hq
    rcases mul_eq_zero.mp eq with a | b
    · have h := sub_eq_zero.mp a
      exact Or.inl (Prod.ext h (ordinates qy py (by rw [hq,h,hp])))
    · have h := sub_eq_zero.mp b
      refine Or.inr (Prod.ext h (ordinates qy (div_neg_of_neg_of_pos py (pow_pos pp 3)) ?_))
      change q.2^2 = (p.2/p.1^3)^2
      rw [hq,h,div_pow,hp]
      field_simp [pp.ne']
      ring
  · rintro (rfl | rfl)
    · rfl
    · simp [reciprocal,add_comm]

theorem crossed_fixed {b c : ℚ} (hc : 0 < c) :
    (mark (b,c)).1 = 1 ↔ b = c := by
  change b/c=1 ↔ b=c
  rw [div_eq_iff hc.ne',one_mul]

theorem crossed_square {b c : ℚ} (hc : 0 < c) (h : (mark (b,c)).1 = 1) :
    IsSquare (level b c) := by
  have eq := (crossed_fixed hc).1 h
  subst c
  exact ⟨1-b^3,rfl⟩

theorem crossed_tie {g : Grid ℤ} (hg : g ∈ candidates) :
    (mark (crossed (WholeSquareProjectiveUniform.normalize g))).1 = 1 ↔
      WholeSquareCyclicGrowth.b g = WholeSquareCyclicGrowth.c g := by
  let q := WholeSquareProjectiveUniform.normalize g
  have nz (i j : Fin 3) : (g i j : ℚ) ≠ 0 := by exact_mod_cast (hg.1.2.1 i j).ne'
  have qp (i j : Fin 3) := (normalize_mem hg).1.2.1 i j
  rw [crossed_fixed (show 0 < (crossed q).2 from div_pos (qp 2 1) (mul_pos (qp 2 0) (qp 0 1)))]
  have e (i j : Fin 3) : quotient q i j =
      (g 0 0 : ℚ)*g i j/((g i 0 : ℚ)*g 0 j) := by
    unfold q quotient WholeSquareProjectiveUniform.normalize
    field_simp [nz]
  change quotient q 1 2 = quotient q 2 1 ↔ _
  rw [e,e,div_eq_div_iff (mul_ne_zero (nz _ _) (nz _ _)) (mul_ne_zero (nz _ _) (nz _ _))]
  unfold WholeSquareCyclicGrowth.b WholeSquareCyclicGrowth.c
    WholeSquareCanonicalCyclic.cycle WholeSquareCanonicalCyclic.trGrid
  constructor
  · intro h
    apply Int.cast_injective (α := ℚ)
    push_cast
    apply mul_left_cancel₀ (nz 0 0)
    linear_combination -h
  · intro h
    have hc := congrArg (fun z : ℤ => (z:ℚ)) h
    push_cast at hc
    linear_combination -(g 0 0 : ℚ)*hc

def cubic (d x : ℚ) : ℚ := x^3+9*x^2-6*d*x+d^2

def plusMap (s : ℚ) (p : ℚ × ℚ) : ℚ × ℚ :=
  ((s-2)*p.1/(p.1+1)^2, (s-2)*p.2/(p.1+1)^3)

def minusMap (s : ℚ) (p : ℚ × ℚ) : ℚ × ℚ := plusMap (-s) (-p.1,p.2)

theorem plus_equation {s x y : ℚ} (xn : x+1 ≠ 0) (h : y^2=x^6+s*x^3+1) :
    (plusMap s (x,y)).2^2 = cubic (s-2) (plusMap s (x,y)).1 := by
  dsimp [plusMap,cubic]
  field_simp [xn]
  linear_combination (s-2)^2*h

theorem minus_equation {s x y : ℚ} (xn : x ≠ 1) (h : y^2=x^6+s*x^3+1) :
    (minusMap s (x,y)).2^2 = cubic (-s-2) (minusMap s (x,y)).1 := by
  apply plus_equation (by intro h; exact xn (by linarith only [h]) : -x+1 ≠ 0)
  rw [h]
  ring

theorem quotient_models {Q : ℚ} (h₀ : 0 < Q) (h₁ : Q < 1) :
    (quotientCurve (4*Q-2)).IsElliptic ∧ (quotientCurve (-(4*Q-2))).IsElliptic := by
  exact ⟨quotient_elliptic _ (by linarith) (by linarith),
    quotient_elliptic _ (by linarith) (by linarith)⟩

theorem quotient_j_q {Q : ℚ} (h₀ : 0 < Q) (h₁ : Q < 1) :
    quotientJ (4*Q-2) = 27*(8*Q+1)^3/(Q*(1-Q)^3) := by
  unfold quotientJ
  have qa : 4*Q-2-2 ≠ 0 := by linarith
  have qb : 4*Q-2+2 ≠ 0 := by linarith
  field_simp [qa,qb,h₀.ne', (sub_pos.mpr h₁).ne']
  ring

theorem quotient_j_collision {s : ℚ} (lo : -2 < s) (hi : s < 2) :
    quotientJ s = quotientJ (-s) ↔ s=0 := by
  have a : s-2 ≠ 0 := by linarith
  have b : s+2 ≠ 0 := by linarith
  have c : -s-2 ≠ 0 := by linarith
  have d : -s+2 ≠ 0 := by linarith
  constructor
  · intro h
    unfold quotientJ at h
    have cross := (div_eq_div_iff (mul_ne_zero (pow_ne_zero 3 a) b)
      (mul_ne_zero (pow_ne_zero 3 c) d)).mp h
    have eq : (s-2)*(s+2)*(4*s*(4*s^2+11)*(s^2+50)) = 0 := by
      linear_combination -cross/6912
    have p : 0<4*s^2+11 := by positivity
    have q : 0<s^2+50 := by positivity
    rcases mul_eq_zero.mp eq with z|z
    · exact ((mul_ne_zero a b) z).elim
    · rcases mul_eq_zero.mp z with w|w
      · rcases mul_eq_zero.mp w with v|v
        · linarith
        · exact (p.ne' v).elim
      · exact (q.ne' w).elim
  · rintro rfl
    norm_num

theorem plus_reciprocal {s x y : ℚ} (hn : x ≠ 0) (hp : x+1 ≠ 0) :
    plusMap s (reciprocal (x,y)) = plusMap s (x,y) := by
  have h : x⁻¹+1 = (x+1)/x := by
    field_simp [hn]
    exact add_comm 1 x
  apply Prod.ext <;> dsimp [plusMap,reciprocal] <;>
    simp only [h, div_pow] <;> field_simp [hn,hp]

theorem plus_abscissa {s x y : ℚ} (hn : x ≠ 0) (hp : x+1 ≠ 0) :
    (plusMap s (x,y)).1 * (x+x⁻¹+2) = s-2 := by
  dsimp [plusMap]
  field_simp [hn,hp]
  ring

theorem plus_images_distinct {s : ℚ} {p q : ℚ × ℚ} (sd : s ≠ 2)
    (pp : 0 < p.1) (qp : 0 < q.1) (h : q.1+q.1⁻¹ < p.1+p.1⁻¹) :
    (plusMap s p).1 ≠ (plusMap s q).1 := by
  intro e
  have ap := plus_abscissa (s := s) (y := p.2) pp.ne' (by linarith)
  have aq := plus_abscissa (s := s) (y := q.2) qp.ne' (by linarith)
  change (plusMap s p).1 * (p.1+p.1⁻¹+2) = s-2 at ap
  change (plusMap s q).1 * (q.1+q.1⁻¹+2) = s-2 at aq
  have np : (plusMap s p).1 ≠ 0 := by intro z; apply sd; rw [z,zero_mul] at ap; linarith
  rw [←e] at aq
  have eq := mul_left_cancel₀ np (aq.trans ap.symm)
  linarith

theorem minus_images_distinct {s : ℚ} {p q : ℚ × ℚ} (sd : s ≠ -2)
    (pp : 0 < p.1) (qp : 0 < q.1) (p1 : p.1 ≠ 1) (q1 : q.1 ≠ 1)
    (h : q.1+q.1⁻¹ < p.1+p.1⁻¹) : (minusMap s p).1 ≠ (minusMap s q).1 := by
  intro e
  have ap := plus_abscissa (s := -s) (y := p.2) (neg_ne_zero.mpr pp.ne')
    (by intro h; exact p1 (by linarith only [h]) : -p.1+1 ≠ 0)
  have aq := plus_abscissa (s := -s) (y := q.2) (neg_ne_zero.mpr qp.ne')
    (by intro h; exact q1 (by linarith only [h]) : -q.1+1 ≠ 0)
  change (minusMap s p).1 * (-p.1+(-p.1)⁻¹+2) = -s-2 at ap
  change (minusMap s q).1 * (-q.1+(-q.1)⁻¹+2) = -s-2 at aq
  rw [inv_neg] at ap aq
  have np : (minusMap s p).1 ≠ 0 := by intro z; apply sd; rw [z,zero_mul] at ap; linarith
  rw [←e] at aq
  have eq := mul_left_cancel₀ np (aq.trans ap.symm)
  linarith

theorem minus_pole {s y : ℚ} (sd : s ≠ -2) (h : y^2=s+2) :
    (-s-2)*y ≠ 0 := by
  apply mul_ne_zero (fun e => sd (by linarith only [e]))
  intro e
  apply sd
  rw [e] at h
  linarith

theorem plus_arc_bounds {s x y : ℚ} (s2 : s < 2) (xp : 0 < x) (yn : y < 0) :
    (s-2)/4 ≤ (plusMap s (x,y)).1 ∧ (plusMap s (x,y)).1 < 0 ∧
      0 < (plusMap s (x,y)).2 := by
  have xp1 : 0 < x+1 := by linarith
  have dn : s-2 < 0 := sub_neg.mpr s2
  have eq : (s-2)*x/(x+1)^2-(s-2)/4 = -(s-2)*(x-1)^2/(4*(x+1)^2) := by
    field_simp [xp1.ne']
    ring
  constructor
  · apply sub_nonneg.mp
    change 0 ≤ (s-2)*x/(x+1)^2-(s-2)/4
    rw [eq]
    exact div_nonneg (mul_nonneg (neg_nonneg.mpr dn.le) (sq_nonneg _)) (by positivity)
  · exact ⟨div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos dn xp) (pow_pos xp1 _),
      div_pos (mul_pos_of_neg_of_neg dn yn) (pow_pos xp1 _)⟩

/-- Every connected real torsion group permitted by rational three-torsion
has at most one point on the open arc between a flex and the real two-torsion. -/
theorem torsion_arc_unique {n a b : ℕ} (hn : n=3 ∨ n=6 ∨ n=9 ∨ n=12)
    (a₁ : n < 3*a) (a₂ : 2*a < n) (b₁ : n < 3*b) (b₂ : 2*b < n) : a=b := by
  rcases hn with h | h | h | h <;> omega

/-- Cleared Vélu formulas for the subgroup with nonzero points (0, ±d). -/
theorem velu_identity (d x : ℚ) :
    let A := x^3-12*d*x+4*d^2
    let B := x^3+12*d*x-8*d^2
    cubic d x * B^2 = A^3+9*A^2*x^2+54*d*A*x^4+(432*d-27*d^2)*x^6 := by
  unfold cubic
  dsimp
  ring

theorem velu_twist (d x : ℚ) :
    (x-12)^3+9*(x-12)^2+54*d*(x-12)+432*d-27*d^2 =
    x^3-27*x^2+(-3)^2*(-6*(-d-4))*x+(-3)^3*(-d-4)^2 := by ring

/-- In the specialization with the crossed ratio equal to one half,
the plus image has nonintegral doubled abscissa on an integral short model. -/
theorem tie_plus_specialization :
    let s : ℚ := 4*level (1/2) (1/2)-2
    let p := plusMap s (mark (1/2,1/2))
    let m : ℚ := (3*(-15)^2+2*576*(-15)+23040)/(2*105)
    (64*p.1,512*p.2)=(-15,105) ∧ m=429/14 ∧
      (m^2-576+30+192).den=196 := by
  norm_num [level,plusMap,mark]

/-- Once the determinant is imposed, the cube value in every cell, including
the far corner, follows from the same equation in the two axial factors. -/
theorem additive_from_factors {K : Type*} [Field K] {A B : K}
    (a : 1-A ≠ 0) (b : 1-B ≠ 0) :
    (1-A*B)*(1/(1-A))*(1/(1-B))+1 = 1/(1-A)+1/(1-B) := by
  field_simp [a,b]
  ring

theorem recover_parameter {Q X Y : ℚ} (hx : X ≠ 0)
    (h : Y^2=X^6+(4*Q-2)*X^3+1) :
    Q=(Y^2-(X^3-1)^2)/(4*X^3) := by
  apply (eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero 3 hx))).2
  linear_combination -h

/-- The parameter at which the two elliptic models coincide is excluded
by the elementary descent on the Mordell curve of constant term one. -/
theorem symmetric_no_mark {x y : ℚ} (xp : 0 < x)
    (h : y^2=x^6+1) : False := by
  let z := x^2
  have zp : 0 < z := sq_pos_of_pos xp
  have p : 0 < z+1 := by linarith
  have curve : y^2=z^3+1 := by dsimp [z]; linear_combination h
  have eq : (z+1)^2-3*(z+1)+3=(z+1)*(y/(z+1))^2 := by
    field_simp [p.ne']
    linear_combination -curve
  rcases CubeProgressions.descent_abscissae p eq with e | e
  · linarith
  · have zz : z=2 := by linarith
    exact (by norm_num : ¬IsSquare (2:ℚ)) ⟨x,by simpa [z,pow_two] using zz.symm⟩

theorem physical_not_symmetric {g : Grid ℤ} (hg : g ∈ candidates) : parameter g ≠ 1/2 := by
  intro e
  let q := WholeSquareProjectiveUniform.normalize g
  have h := (physical_marks hg).1
  change (mark (diagonal q)).2^2 =
    (mark (diagonal q)).1^6+(4*parameter g-2)*(mark (diagonal q)).1^3+1 at h
  rw [e] at h
  have p := (mark_separation (grid_shape (normalize_mem hg)).1).2.1
  exact symmetric_no_mark (zero_lt_one.trans p) (by norm_num at h; exact h)

#print axioms mark_swap
#print axioms mark_negative
#print axioms both_on_sextic
#print axioms physical_marks
#print axioms mark_separation
#print axioms grid_orbit_separation
#print axioms reciprocal_orbit
#print axioms crossed_fixed
#print axioms crossed_square
#print axioms crossed_tie
#print axioms plus_equation
#print axioms minus_equation
#print axioms quotient_models
#print axioms quotient_j_q
#print axioms quotient_j_collision
#print axioms plus_reciprocal
#print axioms plus_images_distinct
#print axioms minus_images_distinct
#print axioms minus_pole
#print axioms plus_arc_bounds
#print axioms torsion_arc_unique
#print axioms velu_identity
#print axioms velu_twist
#print axioms tie_plus_specialization
#print axioms additive_from_factors
#print axioms recover_parameter
#print axioms symmetric_no_mark
#print axioms physical_not_symmetric
end OMA.SemiMagicCubes.WholeSquareComplementSexticMarks
