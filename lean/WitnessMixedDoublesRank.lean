import WitnessMixedDoubles

/-! Nonsquare descent marks for the good-reduction pairs. -/

namespace OMA.WitnessMixedDoubles.Rank

open OMA.WitnessCubeClassJoin (Point points cubeRat)

theorem doubled_square {F : Type*} [Field F] {x y e C : F}
    (hn : 2*y≠0) (hx : y^2=x^3+C) (he : e^3+C=0) :
    (3*x^2/(2*y))^2-2*x-e = ((x^2-2*e*x-2*e^2)/(2*y))^2 := by
  rw [div_pow,div_pow]
  apply (eq_div_iff (pow_ne_zero 2 hn)).mpr
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ (pow_ne_zero 2 hn)]
  linear_combination -4*(2*x+e)*(hx+he)

def mordell (d : ℚ) (P : Point) : Point :=
  (12*d/(P.1-P.2),-36*d*(P.2+P.1)/(P.1-P.2))

theorem mordell_curve {d y x : ℚ} (hd : y≠x) (h : y^3-x^3=d) :
    (mordell d (y,x)).2^2=(mordell d (y,x)).1^3-432*d^2 := by
  simp only [mordell,div_pow]
  field_simp [sub_ne_zero.mpr hd]
  linear_combination 1728*d^2*h

structure RankCase where
  gap : ℕ
  prime : ℕ
  first : Point
  second : Point
  redFirst : ℤ × ℤ
  redSecond : ℤ × ℤ
  xSum : ℤ
  rootFirst : ℤ
  rootSecond : ℤ
  rootSum : ℤ

def redOK (p : ℕ) (u : ℚ) (a : ℤ) : Bool :=
  (u.den%p != 0) && ((u.num-a*(u.den:ℤ))%(p:ℤ)==0)

def nonsquare (p : ℕ) (t : ℤ) : Bool :=
  (List.range p).all fun n => ((n:ℤ)^2)%(p:ℤ) != t%(p:ℤ)

theorem nonsquare_sound {p : ℕ} (hp : 0<p) {t : ℤ} (h : nonsquare p t=true) :
    ¬ ∃ x : ZMod p, x^2=(t:ZMod p) := by
  have : NeZero p := ⟨hp.ne'⟩
  rintro ⟨x,hx⟩
  have hval := List.all_eq_true.mp h x.val (List.mem_range.mpr (ZMod.val_lt x))
  let z : ℤ := (x.val:ℤ)^2
  have c : (z:ZMod p)=x^2 := by simp [z]
  rw [hx] at c
  have e := congrArg (fun y : ZMod p => (y.val:ℤ)) c
  simp only [ZMod.val_intCast] at e
  change (z%(p:ℤ) != t%(p:ℤ))=true at hval
  simp [e] at hval

def rootTest (p D : ℕ) (x e : ℤ) : Bool :=
  ((e^3-432*(D:ℤ)^2)%(p:ℤ)==0) && nonsquare p (x-e)

def test (c : RankCase) : Bool :=
  let p := c.prime
  let D := c.gap
  let a := c.redFirst
  let b := c.redSecond
  let f := mordell D c.first
  let g := mordell D c.second
  decide p.Prime && (6*D%p != 0) && !(cubeRat (432*(D:ℚ)^2)) &&
  redOK p f.1 a.1 && redOK p f.2 a.2 && redOK p g.1 b.1 && redOK p g.2 b.2 &&
  ((b.1-a.1)%(p:ℤ) != 0) &&
  (((b.1-a.1)^2*(c.xSum+a.1+b.1)-(b.2-a.2)^2)%(p:ℤ)==0) &&
  rootTest p D a.1 c.rootFirst && rootTest p D b.1 c.rootSecond && rootTest p D c.xSum c.rootSum &&
  scope.any (fun k => (k.gap==D) && (points k).contains c.first && (points k).contains c.second)

def cases : List RankCase := [
  ⟨6095719,127,(183,32),(202,129),(50,8),(6,11),59,66,66,77⟩,
  ⟨170548651,181,(555,74),(592,333),(85,152),(132,44),64,64,64,122⟩,
  ⟨336080323,7,(699,176),(922,765),(5,0),(6,0),3,6,3,5⟩,
  ⟨3667829977,73,(1545,272),((63178/37),(40491/37)),(71,25),(2,38),6,50,35,35⟩,
  ⟨6555383497,7,(1881,464),((88906/37),(71835/37)),(6,0),(3,0),5,3,5,6⟩,
  ⟨7090993819,151,(1923,272),((76318/37),(44025/37)),(6,52),(41,99),3,70,70,106⟩,
  ⟨10184069161,31,(2169,272),(2302,1263),(2,17),(24,0),30,11,11,24⟩,
  ⟨10446785713,211,(2193,464),(2542,1815),(78,79),(43,51),40,149,86,86⟩,
  ⟨17192494459,13,(2595,656),((127774/37),(106713/37)),(8,2),(7,11),1,1,1,3⟩,
  ⟨23349002131,31,(2859,272),(2986,1485),(30,0),(18,25),22,6,6,26⟩,
]

set_option maxHeartbeats 0 in
theorem checked : cases.all test=true := by decide +kernel

end OMA.WitnessMixedDoubles.Rank

#print axioms OMA.WitnessMixedDoubles.Rank.doubled_square
#print axioms OMA.WitnessMixedDoubles.Rank.mordell_curve
#print axioms OMA.WitnessMixedDoubles.Rank.nonsquare_sound
#print axioms OMA.WitnessMixedDoubles.Rank.checked
