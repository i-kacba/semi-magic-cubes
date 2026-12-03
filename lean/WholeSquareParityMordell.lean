import WholeSquareSpectralOneDirection
import CubeProgressions

/-! A rank-zero Mordell twist excluded by both parity triples. -/
namespace OMA.SemiMagicCubes.WholeSquareParityMordell
open ResearchClaims WholeSquarePrimitiveFiniteness
open WholeSquareSpectralOneDirection
open WholeSquareCyclicGrowth (a b c x y z)

def coeff (p q J : ℚ) := 4*p*q*J
def twist (p q J : ℚ) := coeff p q J*(p-q)

theorem mordell_point {p q J t s : ℚ} (tn : t≠0)
    (ev : t*(t-p)*(t-q)=J*s^3) :
    (coeff p q J*(2*p*q/t-p-q))^2 = (coeff p q J*(s/t))^3+(twist p q J)^2 := by
  have sm : (2*p*q/t-p-q)^2=(p-q)^2+coeff p q J*(s/t)^3 := by
    unfold coeff
    field_simp [tn]
    linear_combination 4*p*q*ev
  unfold twist
  linear_combination (coeff p q J)^2*sm

theorem cube_twist_positive {X Y k : ℚ} (kn : k≠0) (xp : 0<X)
    (e : Y^2=X^3+(k^3)^2) : X=2*k^2 := by
  let x := X/k^2
  let y := Y/k^3
  have x0 : 0<x := div_pos xp (sq_pos_of_ne_zero kn)
  have curve : y^2=x^3+1 := by
    dsimp [y,x]
    field_simp [kn]
    linear_combination e
  have p : 0<x+1 := by linarith
  have h : (x+1)^2-3*(x+1)+3=(x+1)*(y/(x+1))^2 := by
    field_simp [p.ne']
    linear_combination -curve
  have hx : x=2 := by
    rcases CubeProgressions.descent_abscissae p h with v|v <;> linarith
  exact (div_eq_iff (pow_ne_zero _ kn)).mp hx

def TwoPositiveMarks (K : ℚ) : Prop :=
  ∃ X Y U V : ℚ, 0<X ∧ 0<U ∧ X≠U ∧ Y^2=X^3+K^2 ∧ V^2=U^3+K^2

theorem two_marks {A p q J u v : ℚ} (ap : 0<A) (up : 0<u) (uv : u<v)
    (un : u^3-A≠0) (vn : v^3-A≠0)
    (ux : 0<coeff p q J*(u/(u^3-A))) (vx : 0<coeff p q J*(v/(v^3-A)))
    (eu : (u^3-A)*(u^3-A-p)*(u^3-A-q)=J*u^3)
    (ev : (v^3-A)*(v^3-A-p)*(v^3-A-q)=J*v^3)
    (diff : p≠q) : TwoPositiveMarks (twist p q J) ∧ twist p q J≠0 := by
  have cn : coeff p q J≠0 := by intro h; rw [h,zero_mul] at ux; exact (lt_irrefl _ ux)
  refine ⟨⟨_,_,_,_,ux,vx,?_,mordell_point un eu,mordell_point vn ev⟩,mul_ne_zero cn (sub_ne_zero.mpr diff)⟩
  intro same
  have eq := (div_eq_div_iff un vn).mp (mul_left_cancel₀ cn same)
  have pos : 0<(v-u)*(u*v*(u+v)+A) := by
    have vp := up.trans uv
    exact mul_pos (sub_pos.mpr uv) (add_pos (mul_pos (mul_pos up vp) (add_pos up vp)) ap)
  have zero : (v-u)*(u*v*(u+v)+A)=0 := by linear_combination eq
  linarith

theorem excluded_from_marks {K : ℚ} (marks : TwoPositiveMarks K) (hn : K≠0) :
    ¬∃ k : ℚ, K=k^3 := by
  obtain ⟨X,Y,U,V,xp,up,ne,ex,eu⟩ := marks
  rintro ⟨k,hk⟩
  have kn : k≠0 := by intro z; exact hn (by simpa [z] using hk)
  rw [hk] at ex eu
  exact ne ((cube_twist_positive kn xp ex).trans (cube_twist_positive kn up eu).symm)

theorem excluded {A p q J u v : ℚ} (ap : 0<A) (up : 0<u) (uv : u<v)
    (un : u^3-A≠0) (vn : v^3-A≠0)
    (ux : 0<coeff p q J*(u/(u^3-A))) (vx : 0<coeff p q J*(v/(v^3-A)))
    (eu : (u^3-A)*(u^3-A-p)*(u^3-A-q)=J*u^3)
    (ev : (v^3-A)*(v^3-A-p)*(v^3-A-q)=J*v^3)
    (diff : p≠q) : ¬∃ k : ℚ, twist p q J=k^3 := by
  obtain ⟨e,hn⟩ := two_marks ap up uv un vn ux vx eu ev diff
  exact excluded_from_marks e hn

theorem evaluation {g : Grid ℤ} (hg : g∈candidates) (e : Bool) (i : I) :
    let V := roots g (!e); cubic (cubes (roots g e)) (V i^3)=oriented g e*V i^3 := by
  obtain ⟨s,h,d⟩ := physical_equations hg e
  let V := roots g (!e)
  have zero : cubic (cubes V) (V i^3)=0 := by fin_cases i <;> simp [cubic,cubes]
  have v := WholeSquareSpectralNorm.characteristic s h (V i^3)
  change cubic _ _-cubic (cubes V) _=_ at v
  rw [zero,sub_zero] at v
  exact v.trans (by rw [←d]; rfl)

def evenK (g : Grid ℤ) := twist ((b g:ℚ)^3-(a g:ℚ)^3) ((c g:ℚ)^3-(a g:ℚ)^3) (SixGaps.gapProduct g)
def oddK (g : Grid ℤ) := twist ((x g:ℚ)^3-(z g:ℚ)^3) ((y g:ℚ)^3-(z g:ℚ)^3) (-(SixGaps.gapProduct g:ℚ))

theorem grid_marks {g : Grid ℤ} (hg : g∈candidates) :
    (b g≠c g → TwoPositiveMarks (evenK g) ∧ evenK g≠0) ∧
    (x g≠y g → TwoPositiveMarks (oddK g) ∧ oddK g≠0) := by
  obtain ⟨ap,ax,ay,xb,yb,xc,yc,bz,cz⟩ := WholeSquareCyclicGrowth.comparisons hg.1
  have dp : 0<(SixGaps.gapProduct g:ℚ) := by exact_mod_cast ResidualGapProduct.gapProduct_pos hg.1
  have lift {a b : ℤ} (lt : a<b) : (a:ℚ)<(b:ℚ) := by exact_mod_cast lt
  have mono := Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)
  have a0 : 0<(a g:ℚ) := by exact_mod_cast ap
  have x0 := a0.trans (lift ax)
  have b0 := x0.trans (lift xb)
  have z0 := b0.trans (lift bz)
  have ab := sub_pos.mpr (mono (lift (ax.trans xb)))
  have ac := sub_pos.mpr (mono (lift (ax.trans xc)))
  have xx := sub_pos.mpr (mono (lift ax))
  have zz := sub_pos.mpr (mono (lift ((ax.trans xb).trans bz)))
  have xz := sub_neg.mpr (mono (lift (xb.trans bz)))
  have yz := sub_neg.mpr (mono (lift (yb.trans bz)))
  have az := sub_neg.mpr (mono (lift ((ax.trans xb).trans bz)))
  have bb := sub_neg.mpr (mono (lift bz))
  constructor
  · intro neq
    apply two_marks (A:=(a g:ℚ)^3) (u:=(x g:ℚ)) (v:=(z g:ℚ)) (pow_pos a0 _) x0 (lift (xb.trans bz)) xx.ne' zz.ne'
    · unfold coeff
      positivity
    · unfold coeff
      positivity
    · simpa [cubic,cubes,roots,even,odd,oriented] using evaluation hg true 0
    · simpa [cubic,cubes,roots,even,odd,oriented] using evaluation hg true 2
    · intro eq
      exact neq (by exact_mod_cast mono.injective (sub_left_inj.mp eq))
  · intro neq
    apply two_marks (A:=(z g:ℚ)^3) (u:=(a g:ℚ)) (v:=(b g:ℚ)) (pow_pos z0 _) a0 (lift (ax.trans xb)) az.ne bb.ne
    · unfold coeff
      exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by norm_num) xz) yz) (neg_neg_of_pos dp)) (div_neg_of_pos_of_neg a0 az)
    · unfold coeff
      exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by norm_num) xz) yz) (neg_neg_of_pos dp)) (div_neg_of_pos_of_neg b0 bb)
    · simpa [cubic,cubes,roots,even,odd,oriented,mul_comm,mul_left_comm,mul_assoc] using evaluation hg false 0
    · simpa [cubic,cubes,roots,even,odd,oriented,mul_comm,mul_left_comm,mul_assoc] using evaluation hg false 1
    · intro eq
      exact neq (by exact_mod_cast mono.injective (sub_left_inj.mp eq))

theorem grid_exclusions {g : Grid ℤ} (hg : g∈candidates) :
    (b g≠c g → ¬∃ k : ℚ, evenK g=k^3) ∧ (x g≠y g → ¬∃ k : ℚ, oddK g=k^3) := by
  obtain ⟨e,o⟩ := grid_marks hg
  exact ⟨fun ne => excluded_from_marks (e ne).1 (e ne).2,
    fun ne => excluded_from_marks (o ne).1 (o ne).2⟩

#print axioms two_marks
#print axioms excluded_from_marks
#print axioms grid_marks
#print axioms mordell_point
#print axioms cube_twist_positive
#print axioms excluded
#print axioms evaluation
#print axioms grid_exclusions
end OMA.SemiMagicCubes.WholeSquareParityMordell

