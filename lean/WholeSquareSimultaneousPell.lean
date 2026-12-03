import WholeSquareParallelNoSpan

/-! Generalized simultaneous Pell equations and the last cube. -/
namespace OMA.SemiMagicCubes.WholeSquareSimultaneousPell

open ResearchClaims

def step (g : Grid ℤ) (i : Fin 3) : ℤ := g i 1-g i 0
def middle (g : Grid ℤ) (i : Fin 3) : ℤ := g i 1+g i 0
def normRhs (a b : ℤ) : ℤ := a*((b^3-a^3)/3)

theorem midpoint_identity (x a : ℤ) :
    4*((x+a)^3-x^3)=3*a*(2*x+a)^2+a^3 := by ring

/-- The common variable has positive sign in both raw norm equations. -/
theorem norm_equation {a b u v H : ℤ}
    (ea : 3*a*u^2+a^3=4*H) (eb : 3*b*v^2+b^3=4*H) :
    3 ∣ b-a ∧ (a*u)^2-(a*b)*v^2=normRhs a b := by
  have eq : b^3-a^3=3*(a*u^2-b*v^2) := by linear_combination eb-ea
  have div : (3:ℤ) ∣ b-a := by
    have d : (3:ℤ) ∣ b^3-a^3 := ⟨_,eq⟩
    have e := (ZMod.intCast_zmod_eq_zero_iff_dvd (b^3-a^3) 3).mpr d
    push_cast at e
    have f : ∀ t : ZMod 3, t^3=t := by decide
    rw [f,f] at e
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (b-a) 3).mp (by push_cast; exact e)
  refine ⟨div,?_⟩
  rw [normRhs,eq,show (3:ℤ)*(a*u^2-b*v^2)/3=a*u^2-b*v^2 by omega]
  ring

/-- The common variable has negative sign in the form used by Bugeaud. -/
theorem common_negative {D q u N : ℤ} (h : q^2-D*u^2=N) :
    (D*u)^2-D*q^2= -(D*N) := by linear_combination -D*h

theorem norm_height {a b T : ℤ} (ap : 0 < a) (ab : a < b) (bt : b ≤ T)
    (div : 3 ∣ b-a) :
    b*(a*b) ≤ normRhs a b ∧ normRhs a b ≤ T^4 ∧
      0 < a*b*normRhs a b ∧ a*b*normRhs a b ≤ T^6 := by
  obtain ⟨d,hd⟩ := div
  have dp : 1 ≤ d := by omega
  have bp := ap.trans ab
  have tp := bp.trans_le bt
  have three : b^3-a^3=3*(d*(b^2+b*a+a^2)) := by linear_combination (b^2+b*a+a^2)*hd
  have eq : normRhs a b = a*(d*(b^2+b*a+a^2)) := by
    unfold normRhs
    rw [three,show (3:ℤ)*(d*(b^2+b*a+a^2))/3=d*(b^2+b*a+a^2) by omega]
  have low : b*(a*b) ≤ normRhs a b := by
    rw [eq,show b*(a*b)=a*b^2 by ring]
    apply mul_le_mul_of_nonneg_left _ ap.le
    have sum : b^2 ≤ b^2+b*a+a^2 := by
      linarith only [mul_nonneg bp.le ap.le,sq_nonneg a]
    exact sum.trans (le_mul_of_one_le_left (by positivity) dp)
  have th : (b^3-a^3)/3 ≤ b^3 := by
    have h := pow_pos ap 3
    have h' := pow_pos bp 3
    omega
  have mid : normRhs a b ≤ T^4 := calc
    _ ≤ a*b^3 := mul_le_mul_of_nonneg_left th ap.le
    _ ≤ T*T^3 := mul_le_mul (ab.le.trans bt) (pow_le_pow_left₀ bp.le bt 3)
      (by positivity) tp.le
    _ = _ := by ring
  have pos : 0 < normRhs a b := (by positivity : 0 < b*(a*b)).trans_le low
  have dt : a*b ≤ T^2 := by
    rw [pow_two]
    exact mul_le_mul (ab.le.trans bt) bt bp.le tp.le
  refine ⟨low,mid,by positivity,?_⟩
  calc
    _ ≤ T^2*T^4 := mul_le_mul dt mid pos.le (by positivity)
    _ = _ := by ring

/-- A full grid supplies the same system on its first pair of columns
and on the transposed pair. -/
theorem grid_pell {g : Grid ℤ} (hg : SortedRootGrid g) (i : Fin 3) :
    3 ∣ step g i-step g 2 ∧
      (step g 2*middle g 2)^2-(step g 2*step g i)*(middle g i)^2=
        normRhs (step g 2) (step g i) := by
  let H := g 2 1^3-g 2 0^3
  have line (j : Fin 3) : 3*step g j*(middle g j)^2+(step g j)^3=4*H := by
    have e := AxialSearch.rectangle hg j 2 0 1
    unfold step middle
    dsimp [H]
    linear_combination -4*e
  exact norm_equation (line 2) (line i)

theorem both_axes {g : Grid ℤ} (hg : SortedRootGrid g) :
    ∀ i, let t : Grid ℤ := fun i j => g j i
    (3 ∣ step g i-step g 2 ∧
      (step g 2*middle g 2)^2-(step g 2*step g i)*(middle g i)^2=
        normRhs (step g 2) (step g i)) ∧
    (3 ∣ step t i-step t 2 ∧
      (step t 2*middle t 2)^2-(step t 2*step t i)*(middle t i)^2=
        normRhs (step t 2) (step t i)) :=
  fun i => ⟨grid_pell hg i,grid_pell (AxialSearch.transpose_grid hg) i⟩

/-- The two complete strips provide three rectangle equations.
The outer cube is exactly the fourth equation. -/
theorem additive_iff_strips (g : Grid ℤ) :
    (∀ i j, g i j^3+g 0 0^3=g i 0^3+g 0 j^3) ↔
      (∀ i, g i 1^3-g i 0^3=g 0 1^3-g 0 0^3) ∧
      (∀ j, g 1 j^3-g 0 j^3=g 1 0^3-g 0 0^3) ∧
      g 2 2^3=g 2 0^3+g 0 2^3-g 0 0^3 := by
  constructor
  · intro h
    exact ⟨fun i => by linarith only [h i 1],fun j => by linarith only [h 1 j],
      by linarith only [h 2 2]⟩
  · rintro ⟨hx,hy,hz⟩ i j
    have h01 := hx 1
    have h02 := hx 2
    have h12 := hy 2
    have cases : ∀ t : Fin 3, t=0 ∨ t=1 ∨ t=2 := by decide
    rcases cases i with rfl|rfl|rfl <;> rcases cases j with rfl|rfl|rfl <;>
      linarith only [h01,h02,h12,hz]

/-- Recovering midpoints gives the exact remaining cube test on integer
data and does not change the required parity. -/
theorem ninth_midpoint {m u v x y z : ℤ}
    (hx : u=2*x) (hy : v=2*y) (hz : m=2*z) (p : ℤ) :
    p^3=x^3+y^3-z^3 ↔ (2*p)^3=u^3+v^3-m^3 := by
  rw [hx,hy,hz]
  constructor
  · intro h
    linear_combination 8*h
  · intro h
    apply mul_left_cancel₀ (by decide : (8:ℤ)≠0)
    linear_combination h

/-- The shared Pell coordinate already bounds the physical height. -/
theorem height_lt_trace_square {g : Grid ℤ} (hg : SortedRootGrid g) :
    g 2 2 < (step g 2*middle g 2)^2 := by
  let a := step g 2
  let q := a*middle g 2
  have ap : 0 < a := sub_pos.mpr (hg.2.2.1 2 (by decide : (0:Fin 3)<1))
  have mp : 0 < middle g 2 := add_pos (hg.2.1 2 1) (hg.2.1 2 0)
  let H := g 2 1^3-g 2 0^3
  have zH : g 2 2 < H := by
    have e : WholeSquarePrimitiveFiniteness.Axial g H := by
      refine ⟨0,1,by decide,Or.inl ?_⟩
      dsimp [H]
      linarith only [AxialSearch.rectangle hg 0 2 0 1]
    exact WholeSquarePrimitiveFiniteness.below_gap hg e 2 2
  have Hq : H ≤ q^2 := by
    have e : 4*H=3*a*(middle g 2)^2+a^3 := by
      dsimp [H,a,step,middle]
      ring
    have a1 : 1 ≤ a := ap
    have u : a ≤ middle g 2 := by
      dsimp [a,step,middle]
      linarith only [hg.2.1 2 0]
    have w := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ap.le u 2) ap.le
    have w' := le_mul_of_one_le_left (show 0 ≤ a*(middle g 2)^2 by positivity) a1
    dsimp only [q]
    nlinarith only [e,w,w']
  exact zH.trans_le Hq

/-- Bounded first-pair steps control the far span only in terms of an
actual perpendicular step, which can start at either adjacent pair. -/
theorem first_vertical_controls_far_span {g : Grid ℤ} (hg : SortedRootGrid g) {T : ℤ}
    (ht : step g 0 ≤ T) :
    g 2 2-g 0 2 ≤ (1+10935*T^6)*(g 1 2-g 0 2) := by
  let a := step g 2
  let b := g 1 2-g 0 2
  have ap : 0 < a := sub_pos.mpr (hg.2.2.1 2 (by decide : (0:Fin 3)<1))
  have bp : 0 < b := sub_pos.mpr (hg.2.2.2.1 2 (by decide : (0:Fin 3)<1))
  have aT : a ≤ T := (WholeSquareParallelNoSpan.parallel_strict hg
    (by decide : (0:Fin 3)<2) (by decide : (0:Fin 3)<1)).le.trans ht
  have Tp := ap.trans_le aT
  have h := WholeSquareFarArmSteps.reselect_of_low_horizontal hg Tp
    (show (0:Fin 3)≤1 by decide) ht
  change g 2 2-g 1 2 ≤ 45*a*b*(3*T)^5 at h
  have k : 45*a*b*(3*T)^5 ≤ 10935*T^6*b := calc
    _ ≤ 45*T*b*(3*T)^5 := by gcongr
    _ = _ := by ring
  change g 2 2-g 0 2 ≤ (1+10935*T^6)*b
  dsimp only [b] at h k ⊢
  nlinarith only [h,k]

/-- The external height estimate is given for a specified pair of
radicands. Its exponent can be fixed on a finite menu of fields. -/
def PellHeightInput (d e : ℤ) (E : ℕ) : Prop :=
  ∀ (p q r U V M : ℤ), 0 < p → 0 < q → 0 < r → 2 ≤ M →
    0 < |U| → |U| ≤ M → 0 < |V| → |V| ≤ M →
    p^2-d*q^2=U → r^2-e*q^2=V → q ≤ M^E

private theorem scale_equation {p q D N s t d : ℤ}
    (he : p^2-D*q^2=N) (hd : D=d*s^2) :
    (t*p)^2-d*(s*t*q)^2=t^2*N := by
  rw [hd] at he
  linear_combination t^2*he

/-- Square factors in the two radicands can be cleared with polynomial
cost, while the exponent depends only on the supplied reduced pair. -/
theorem grid_height_of_pell {g : Grid ℤ} (hg : SortedRootGrid g)
    {T s t d e : ℤ} {E : ℕ} (steps : ∀ i, step g i ≤ T)
    (sp : 0 < s) (tp : 0 < t) (dp : 0 < d) (ep : 0 < e)
    (D : step g 2*step g 1=d*s^2) (F : step g 2*step g 0=e*t^2)
    (external : PellHeightInput d e E) : g 2 2 ≤ T^(16*E) := by
  let a := step g 2
  let b := step g 1
  let c := step g 0
  let q := a*middle g 2
  let U := (a*b)*normRhs a b
  let V := (a*c)*normRhs a c
  have pos (i : Fin 3) : 0 < step g i :=
    sub_pos.mpr (hg.2.2.1 i (by decide : (0:Fin 3)<1))
  have mp (i : Fin 3) : 0 < middle g i :=
    add_pos (hg.2.1 i 1) (hg.2.1 i 0)
  have ab : a < b := WholeSquareParallelNoSpan.parallel_strict hg
    (by decide : (1:Fin 3)<2) (by decide : (0:Fin 3)<1)
  have bc : b < c := WholeSquareParallelNoSpan.parallel_strict hg
    (by decide : (0:Fin 3)<1) (by decide : (0:Fin 3)<1)
  have Ta : a ≤ T := steps 2
  have Tb : b ≤ T := steps 1
  have Tc : c ≤ T := steps 0
  have ap : 0 < a := pos 2
  have bp : 0 < b := pos 1
  have cp : 0 < c := pos 0
  have T2 : 2 ≤ T := by omega
  have Tp : 0 ≤ T := by omega
  have qp : 0 < q := mul_pos ap (mp 2)
  obtain ⟨_,_,Up,Uh⟩ := norm_height ap ab Tb (grid_pell hg 1).1
  obtain ⟨_,_,Vp,Vh⟩ := norm_height ap (ab.trans bc) Tc (grid_pell hg 0).1
  have squareCap {k r n : ℤ} (rk : 0 < r) (nk : 0 < n) (kb : 0 ≤ k)
      (kk : k ≤ T) (eq : a*k=n*r^2) : r ≤ T := by
    have sq : r^2 ≤ T^2 := calc
      _ ≤ n*r^2 := le_mul_of_one_le_left (sq_nonneg r) (by omega)
      _ = a*k := eq.symm
      _ ≤ _ := by rw [pow_two]; exact mul_le_mul Ta kk kb Tp
    by_contra! h
    exact (not_lt_of_ge sq) (pow_lt_pow_left₀ h Tp (by decide))
  have sT : s ≤ T := squareCap sp dp bp.le Tb D
  have tT : t ≤ T := squareCap tp ep cp.le Tc F
  have Tpow : T ≤ T^8 := by
    simpa using pow_le_pow_right₀ (show 1 ≤ T by omega) (show 1 ≤ 8 by decide)
  have B : 2 ≤ T^8 := T2.trans Tpow
  have entry {n k : ℤ} (np : 0 < n) (nb : n ≤ T^6) (kp : 0 < k) (kb : k ≤ T) :
      0 < |k^2*(-n)| ∧ |k^2*(-n)| ≤ T^8 := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg k),abs_neg,abs_of_pos np]
    refine ⟨by positivity,?_⟩
    calc
      _ ≤ T^2*T^6 := mul_le_mul (pow_le_pow_left₀ kp.le kb 2) nb np.le (by positivity)
      _ = _ := by ring
  obtain ⟨Un,Ub⟩ := entry Up Uh tp tT
  obtain ⟨Vn,Vb⟩ := entry Vp Vh sp sT
  have left : ((a*b)*middle g 1)^2-(a*b)*q^2= -U :=
    common_negative (grid_pell hg 1).2
  have right : ((a*c)*middle g 0)^2-(a*c)*q^2= -V :=
    common_negative (grid_pell hg 0).2
  have l := scale_equation (t:=t) left D
  have r := scale_equation (t:=s) right F
  rw [mul_comm t s] at r
  have qbound : (s*t)*q ≤ (T^8)^E := external _ _ _ _ _ _
    (mul_pos tp (mul_pos (mul_pos ap bp) (mp 1)))
    (mul_pos (mul_pos sp tp) qp)
    (mul_pos sp (mul_pos (mul_pos ap cp) (mp 0))) B Un Ub Vn Vb l r
  have Q : q ≤ (T^8)^E := (le_mul_of_one_le_left qp.le
    (one_le_mul_of_one_le_of_one_le sp tp)).trans qbound
  calc
    _ ≤ q^2 := (height_lt_trace_square hg).le
    _ ≤ ((T^8)^E)^2 := pow_le_pow_left₀ qp.le Q 2
    _ = _ := by rw [←pow_mul,←pow_mul]; congr 1; omega

#print axioms midpoint_identity
#print axioms norm_equation
#print axioms common_negative
#print axioms norm_height
#print axioms grid_pell
#print axioms both_axes
#print axioms additive_iff_strips
#print axioms ninth_midpoint
#print axioms height_lt_trace_square
#print axioms first_vertical_controls_far_span
#print axioms grid_height_of_pell

end OMA.SemiMagicCubes.WholeSquareSimultaneousPell
