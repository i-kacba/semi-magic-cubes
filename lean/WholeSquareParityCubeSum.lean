import WholeSquareParityMordell
import WholeSquareNonneutralControl
import WholeSquareParityDirectionHeight

/-! The second forbidden cube class and the Fermat-cubic image of the
parity Mordell points. -/
namespace OMA.SemiMagicCubes.WholeSquareParityCubeSum

open ResearchClaims WholeSquarePrimitiveFiniteness WholeSquareParityMordell
open WholeSquareCyclicGrowth (b c x y)

def veluX (D X : ℚ) := (X^3+64*D^2)/X^2
def veluY (D X Y : ℚ) := Y*(X^3-128*D^2)/X^3

def sumTwo (D : ℚ) : Prop := ∃ u v : ℚ, u≠0 ∧ v≠0 ∧ u^3+v^3=D
def positiveTwo (D : ℚ) : Prop := ∃ u v : ℚ, 0<u ∧ 0<v ∧ u^3+v^3=D

/-- Inverse affine coordinates for the Fermat cubic on the Vélu target. -/
theorem fermat_coordinates {D U V : ℚ} (un : U≠0) (eq : V^2=U^3-432*D^2) :
    let u := (36*D+V)/(6*U)
    let v := (36*D-V)/(6*U)
    u^3+v^3=D ∧ u+v=12*D/U := by
  dsimp only
  constructor
  · field_simp [un]
    linear_combination 216*D*eq
  · field_simp [un]
    ring

theorem velu_fermat {D X Y : ℚ} (xp : 0<X) (eq : Y^2=X^3+16*D^2) :
    let u := (36*D+veluY D X Y)/(6*veluX D X)
    let v := (36*D-veluY D X Y)/(6*veluX D X)
    u^3+v^3=D ∧ u+v=12*D/veluX D X := by
  have up : 0<veluX D X := by unfold veluX; positivity
  exact fermat_coordinates up.ne' (WholeSquareNonneutral.velu_coordinates xp.ne' eq)

private theorem homogeneous_mod_seven :
    ∀ a b : ZMod 7, a^3-3*a^2*b+b^3=0 → a=0 ∧ b=0 := by decide +kernel

/-- The factor left by the two trivial Fermat points has no rational root. -/
theorem no_rational_root (r : ℚ) : r^3-3*r^2+1≠0 := by
  intro h
  have dn : (r.den:ℚ)≠0 := by exact_mod_cast r.den_pos.ne'
  rw [←r.num_div_den] at h
  field_simp [dn] at h
  have hq : (r.num:ℚ)^3-3*(r.num:ℚ)^2*(r.den:ℚ)+(r.den:ℚ)^3=0 := by
    linear_combination h
  have hi : r.num^3-3*r.num^2*(r.den:ℤ)+(r.den:ℤ)^3=0 := by exact_mod_cast hq
  have hz : (r.num:ZMod 7)^3-3*(r.num:ZMod 7)^2*(r.den:ZMod 7)+(r.den:ZMod 7)^3=0 := by
    simpa only [Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,
      Int.cast_natCast,Int.cast_zero] using congrArg (fun n : ℤ => (n : ZMod 7)) hi
  obtain ⟨a0,b0⟩ := homogeneous_mod_seven _ _ hz
  have cop : IsCoprime r.num (r.den:ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr (by simpa using r.reduced)
  obtain ⟨a,b,e⟩ := cop
  have em := congrArg (fun n : ℤ => (n : ZMod 7)) e
  push_cast at em
  rw [a0,b0,mul_zero,mul_zero,add_zero] at em
  exact (by decide : (0:ZMod 7)≠1) em

/-- The twist K=4 has no rational point with positive abscissa. -/
theorem no_four_point {X Y : ℚ} (xp : 0<X) (eq : Y^2=X^3+16) : False := by
  let U := veluX 1 X
  let V := veluY 1 X Y
  let u := (36+V)/(6*U)
  let v := (36-V)/(6*U)
  have f := velu_fermat (D:=1) xp (by simpa using eq)
  have hs : u^3+v^3=1 := by simpa [u,v,U,V] using f.1
  have hl : u+v=12/U := by simpa [u,v,U,V] using f.2
  have up : 0<U := by unfold U veluX; positivity
  have flt := fermatLastTheoremFor_iff_rat.mp fermatLastTheoremThree
  have hzero : u=0 ∨ v=0 := by
    by_contra! h
    exact flt u v 1 h.1 h.2 one_ne_zero (by simpa using hs)
  have inj := (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).injective
  have one : u+v=1 := by
    rcases hzero with h|h
    · have a : v^3=(1:ℚ)^3 := by simpa [h] using hs
      rw [h,inj a,zero_add]
    · have a : u^3=(1:ℚ)^3 := by simpa [h] using hs
      rw [h,inj a,add_zero]
  have uu : U=12 := by
    have e := (eq_div_iff up.ne').mp (one.symm.trans hl)
    simpa using e
  have e : X^3+64=12*X^2 := by
    have q := (div_eq_iff (pow_ne_zero 2 xp.ne')).mp uu
    simpa [U,veluX] using q
  exact no_rational_root (X/4) (by linear_combination (1/64:ℚ)*e)

theorem no_four_cube_class {D X Y : ℚ} (dn : D≠0) (xp : 0<X) (eq : Y^2=X^3+16*D^2) :
    ¬ ∃ k : ℚ, D=k^3 := by
  rintro ⟨k,rfl⟩
  have kn : k≠0 := by rintro rfl; simp at dn
  have xx : 0<X/k^2 := div_pos xp (sq_pos_of_ne_zero kn)
  apply no_four_point (X:=X/k^2) (Y:=Y/k^3) xx
  field_simp [kn]
  linear_combination eq

theorem sum_from_positive_point {D X Y : ℚ} (dn : D≠0) (xp : 0<X)
    (eq : Y^2=X^3+16*D^2) : sumTwo D := by
  have nc := no_four_cube_class dn xp eq
  have f := velu_fermat xp eq
  let u := (36*D+veluY D X Y)/(6*veluX D X)
  let v := (36*D-veluY D X Y)/(6*veluX D X)
  have he : u^3+v^3=D := f.1
  refine ⟨u,v,?_,?_,he⟩
  · intro h
    exact nc ⟨v,by simpa [h] using he.symm⟩
  · intro h
    exact nc ⟨u,by simpa [h] using he.symm⟩

/-- The sign interval for the two coordinates of a specified Vélu image. -/
theorem velu_sign_interval {D U V : ℚ} (dp : 0<D) (up : 0<U)
    (eq : V^2=U^3-432*D^2) :
    (0<(36*D+V)/(6*U) ∧ 0<(36*D-V)/(6*U)) ↔ U^3<1728*D^2 := by
  have den : 0<6*U := by positivity
  simp only [div_pos_iff_of_pos_right den]
  have dd : 0<36*D := by positivity
  constructor
  · rintro ⟨a,b⟩
    nlinarith only [eq,mul_pos a b]
  · intro h
    have vlt : V^2<(36*D)^2 := by nlinarith only [eq,h]
    have abslt : |V|<36*D := (sq_lt_sq₀ (abs_nonneg V) dd.le).mp (by rwa [sq_abs])
    obtain ⟨a,b⟩ := abs_lt.mp abslt
    exact ⟨by linarith,by linarith⟩

theorem mixed_velu_example :
    (36*7+veluY 7 8 36)/(6*veluX 7 8) = -(17/38:ℚ) ∧
      (36*7-veluY 7 8 36)/(6*veluX 7 8) = (73/38:ℚ) := by
  norm_num [veluX,veluY]

private theorem tangent_identity (a r : ℚ) (rp : 0<r) :
    (a*r*(2-r^3)/(1+r^3))^3+(a*(1-2*r^3)/(1+r^3))^3=a^3*(1-r^3) := by
  have den : 0<1+r^3 := by positivity
  field_simp [den.ne']
  ring

private theorem tangent_ratio_drop {r : ℚ} (rp : 0<r) (rl : r<1) :
    (2*r^3-1)/(r*(2-r^3)) ≤ r-(1-r)/2 := by
  have r3p : 0<r^3 := by positivity
  have r3l : r^3<1 := by
    simpa using (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)) rl
  have u : 0<2-r^3 := by linarith
  have den : 0<r*(2-r^3) := mul_pos rp u
  have wide : r*(2-r^3)≤2 := by
    have h := mul_le_mul_of_nonneg_right rl.le u.le
    linarith only [h,r3p]
  have a : (1-r)/2*(r*(2-r^3))≤1-r := by
    have h := mul_le_mul_of_nonneg_left wide (show 0≤(1-r)/2 by linarith)
    linarith only [h]
  have q : 1≤r^4+r^3+3*r^2+r+1 := by
    have hh : 0≤r^4+r^3+3*r^2+r := by positivity
    linarith
  have b : 1-r≤(1-r)*(r^4+r^3+3*r^2+r+1) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left q (sub_nonneg.mpr rl.le)
  apply (div_le_iff₀ den).mpr
  have e : r*(r*(2-r^3))-(2*r^3-1)=(1-r)*(r^4+r^3+3*r^2+r+1) := by ring
  nlinarith only [e,a.trans b]

private theorem positive_by_tangents {D bound : ℚ} (bl : bound<1)
    (nc : ¬∃ k : ℚ, D=k^3) (n : ℕ) {a r : ℚ}
    (ap : 0<a) (rp : 0<r) (rb : r≤bound) (fuel : r≤(n:ℚ)*((1-bound)/2))
    (eq : a^3*(1-r^3)=D) : positiveTwo D := by
  induction n generalizing a r with
  | zero =>
    simp at fuel
    exact False.elim (rp.not_ge fuel)
  | succ n ih =>
    let M := a*r*(2-r^3)/(1+r^3)
    let N := a*(1-2*r^3)/(1+r^3)
    have rl := rb.trans_lt bl
    have r3l : r^3<1 := by
      simpa using (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)) rl
    have top : 0<2-r^3 := by linarith
    have den : 0<1+r^3 := by positivity
    have mp : 0<M := div_pos (mul_pos (mul_pos ap rp) top) den
    have rep : M^3+N^3=D := (tangent_identity a r rp).trans eq
    by_cases np : 0<N
    · exact ⟨M,N,mp,np,rep⟩
    · have nz : N≠0 := by
        intro h
        exact nc ⟨M,by simpa [h] using rep.symm⟩
      have nn : N<0 := lt_of_le_of_ne (le_of_not_gt np) nz
      let r' := -N/M
      have r'p : 0<r' := div_pos (neg_pos.mpr nn) mp
      have r'e : r'=(2*r^3-1)/(r*(2-r^3)) := by
        dsimp only [r',M,N]
        field_simp [ap.ne',rp.ne',top.ne',den.ne']
        ring
      have drop : r'≤r-(1-bound)/2 := by
        rw [r'e]
        linarith only [tangent_ratio_drop rp rl,rb]
      have r'b : r'≤bound := by linarith only [drop,rb,bl]
      have fuel' : r'≤(n:ℚ)*((1-bound)/2) := by
        push_cast at fuel
        nlinarith only [fuel,drop]
      have cross : M*r' = -N := by
        dsimp only [r']
        field_simp [mp.ne']
      have cp := congrArg (fun t : ℚ => t^3) cross
      have ce : M^3*r'^3= -N^3 := by
        change (M*r')^3=(-N)^3 at cp
        rw [mul_pow] at cp
        linear_combination cp
      have he : M^3*(1-r'^3)=D := by linear_combination rep-ce
      exact ih mp r'p r'b fuel' he

private theorem positive_of_mixed {D a b : ℚ} (dp : 0<D) (nc : ¬∃ k : ℚ, D=k^3)
    (ap : 0<a) (bn : b<0) (eq : a^3+b^3=D) : positiveTwo D := by
  let r := -b/a
  have rp : 0<r := div_pos (neg_pos.mpr bn) ap
  have prod : a*r = -b := by dsimp only [r]; field_simp [ap.ne']
  have cp := congrArg (fun t : ℚ => t^3) prod
  have ce : a^3*r^3= -b^3 := by
    change (a*r)^3=(-b)^3 at cp
    rw [mul_pow] at cp
    linear_combination cp
  have he : a^3*(1-r^3)=D := by linear_combination eq-ce
  have big : 0<1-r^3 := pos_of_mul_pos_right (he.symm ▸ dp) (pow_nonneg ap.le 3)
  have rl : r<1 := (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).lt_iff_lt.mp
    (by simpa using sub_pos.mp big)
  have e : 0<(1-r)/2 := by linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (r/((1-r)/2))
  exact positive_by_tangents rl nc n ap rp le_rfl ((div_lt_iff₀ e).mp hn).le he

/-- Every positive noncube represented by two rational cubes has a positive
representation, by finitely many explicit rational tangent steps. -/
theorem positive_of_sum {D : ℚ} (dp : 0<D) (nc : ¬∃ k : ℚ, D=k^3)
    (hs : sumTwo D) : positiveTwo D := by
  rcases hs with ⟨u,v,un,vn,eq⟩
  by_cases up : 0<u
  · by_cases vp : 0<v
    · exact ⟨u,v,up,vp,eq⟩
    · exact positive_of_mixed dp nc up (lt_of_le_of_ne (le_of_not_gt vp) vn) eq
  · have vp : 0<v := by
      by_contra! h
      have m := (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).monotone
      have a : u^3≤0 := by simpa using m (show u≤0 from le_of_not_gt up)
      have b : v^3≤0 := by simpa using m h
      linarith
    exact positive_of_mixed dp nc vp (lt_of_le_of_ne (le_of_not_gt up) un)
      (by simpa only [add_comm] using eq)

theorem positive_abs {D : ℚ} (dn : D≠0) (nc : ¬∃ k : ℚ, D=k^3)
    (hs : sumTwo D) : positiveTwo |D| := by
  rcases lt_or_gt_of_ne dn with dp|dp
  · rw [abs_of_neg dp]
    apply positive_of_sum (neg_pos.mpr dp)
    · rintro ⟨k,e⟩
      exact nc ⟨-k,by linear_combination -e⟩
    · rcases hs with ⟨u,v,un,vn,e⟩
      exact ⟨-u,-v,neg_ne_zero.mpr un,neg_ne_zero.mpr vn,by linear_combination -e⟩
  · rw [abs_of_pos dp]
    exact positive_of_sum dp nc hs

def ParityConclusion (K : ℚ) : Prop :=
  (¬∃ k : ℚ, K=k^3) ∧ (¬∃ k : ℚ, K=4*k^3) ∧ sumTwo (K/4) ∧
    ∃ u v : ℚ, 0<u ∧ 0<v ∧ u≠v ∧ u^3+v^3=|K/4|

theorem twist_quarter (p q J : ℚ) :
    twist p q J/4=J*(p*q*(p-q)) := by
  unfold twist coeff
  ring

theorem vandermonde_sum {p q J : ℚ} (h : ParityConclusion (twist p q J)) :
    sumTwo (J*(p*q*(p-q))) := by
  simpa only [twist_quarter] using h.2.2.1

theorem conclusion_from_marks {K : ℚ} (kn : K≠0) (marks : TwoPositiveMarks K) :
    ParityConclusion K := by
  have old := excluded_from_marks marks kn
  obtain ⟨X,Y,_,_,xp,_,_,eq,_⟩ := marks
  let D := K/4
  have dn : D≠0 := div_ne_zero kn (by decide)
  have curve : Y^2=X^3+16*D^2 := by dsimp only [D]; linear_combination eq
  have nc := no_four_cube_class dn xp curve
  have sum := sum_from_positive_point dn xp curve
  obtain ⟨u,v,up,vp,uv⟩ := positive_abs dn nc sum
  refine ⟨old,?_,sum,u,v,up,vp,?_,uv⟩
  · rintro ⟨k,h⟩
    exact nc ⟨k,by unfold D; rw [h]; ring⟩
  · intro tie
    rw [←tie] at uv
    by_cases h : 0≤D
    · rw [abs_of_nonneg h] at uv
      exact old ⟨2*u,by change _=K/4 at uv; linear_combination -4*uv⟩
    · rw [abs_of_neg (lt_of_not_ge h)] at uv
      exact old ⟨-(2*u),by change _= -(K/4) at uv; linear_combination 4*uv⟩

/-- Every eligible parity satisfies the two exclusions and has the explicit
signed and positive sum-of-two-cubes consequences. -/
theorem grid_conclusions {g : Grid ℤ} (hg : g∈candidates) :
    (b g≠c g → ParityConclusion (evenK g)) ∧ (x g≠y g → ParityConclusion (oddK g)) := by
  obtain ⟨e,o⟩ := grid_marks hg
  exact ⟨fun ne => conclusion_from_marks (e ne).2 (e ne).1,
    fun ne => conclusion_from_marks (o ne).2 (o ne).1⟩

/-- A tie in one parity leaves the other eligible. -/
theorem grid_has_conclusion {g : Grid ℤ} (hg : g∈candidates) :
    ParityConclusion (evenK g) ∨ ParityConclusion (oddK g) := by
  obtain ⟨ev,od⟩ := grid_conclusions hg
  rcases WholeSquareParityDirectionHeight.one_distinct hg.1 with h|h
  · exact Or.inl (ev (fun e => h (by simp [WholeSquareParityDirectionHeight.evenFirst,
      WholeSquareParityDirectionHeight.evenSecond,e])))
  · exact Or.inr (od (fun e => h (by simp [WholeSquareParityDirectionHeight.oddFirst,
      WholeSquareParityDirectionHeight.oddSecond,e])))

#print axioms fermat_coordinates
#print axioms velu_fermat
#print axioms no_rational_root
#print axioms no_four_point
#print axioms no_four_cube_class
#print axioms sum_from_positive_point
#print axioms velu_sign_interval
#print axioms mixed_velu_example
#print axioms positive_of_sum
#print axioms positive_abs
#print axioms twist_quarter
#print axioms vandermonde_sum
#print axioms conclusion_from_marks
#print axioms grid_conclusions
#print axioms grid_has_conclusion

end OMA.SemiMagicCubes.WholeSquareParityCubeSum
