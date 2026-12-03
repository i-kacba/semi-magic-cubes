import WholeSquareSixShiftGlobal
import WholeSquareSixShiftReduction
import CubeProgressions
import WholeSquareScoreSexticLift

/-! The two tied determinant charts on pairs of points of the fixed class-3 curve. -/
namespace OMA.SemiMagicCubes.WholeSquareTieEllipticPair

open ResearchClaims WholeSquarePrimitiveFiniteness WholeSquareSixShiftShared
open WholeSquareMixedCubicBand (ratio ratio_mul)
open WholeSquareSixShiftGlobal (Plane detRelation rectangle_relation)
open WholeSquareParityRectangleShift (shiftThree)
open WholeSquareSixShiftBands (readValue)

def evenValue {F : Type*} [Field F] (U V : F) : F := (1-U*V)/(2-U-V)
def oddValue {F : Type*} [Field F] (U V : F) : F := (U+V-2*U*V)/(1-U*V)

private theorem prod_lt_one {a b : ℚ} (ha : a<1) (bp : 0<b) (hb : b<1) : a*b<1 :=
  (mul_lt_mul_of_pos_right ha bp).trans (by simpa only [one_mul] using hb)

theorem even_chart {r s t : ℚ} (hr : 0<r ∧ r<1) (hs : 0<s ∧ s<1) (ht : 0<t ∧ t<1) :
    detRelation (r^3) (s^3) (s^3) (t^3) ↔ s^3=evenValue ((r*s)^3) ((s*t)^3) := by
  have a : (r*s)^3<1 := pow_lt_one₀ (mul_nonneg hr.1.le hs.1.le)
    (prod_lt_one hr.2 hs.1 hs.2) (by decide)
  have b : (s*t)^3<1 := pow_lt_one₀ (mul_nonneg hs.1.le ht.1.le)
    (prod_lt_one hs.2 ht.1 ht.2) (by decide)
  rw [evenValue,eq_div_iff (by linarith : 2-(r*s)^3-(s*t)^3≠0)]
  unfold detRelation
  constructor <;> intro e
  · linear_combination e
  · linear_combination e

theorem odd_chart {b c s : ℚ} (hb : 0<b ∧ b<1) (hc : 0<c ∧ c<1) (hs : 0<s ∧ s<1) :
    detRelation (s^3) (b^3) (c^3) (s^3) ↔ s^3=oddValue ((b*s)^3) ((c*s)^3) := by
  have a : (b*s)^3<1 := pow_lt_one₀ (mul_nonneg hb.1.le hs.1.le)
    (prod_lt_one hb.2 hs.1 hs.2) (by decide)
  have b' : (c*s)^3<1 := pow_lt_one₀ (mul_nonneg hc.1.le hs.1.le)
    (prod_lt_one hc.2 hs.1 hs.2) (by decide)
  have d : 1-(b*s)^3*(c*s)^3≠0 := sub_ne_zero.mpr
    (prod_lt_one a (pow_pos (mul_pos hc.1 hs.1) 3) b').ne'
  rw [oddValue,eq_div_iff d]
  unfold detRelation
  constructor
  · intro e; linear_combination -s^3*e
  · intro e
    apply mul_left_cancel₀ (pow_ne_zero 3 hs.1.ne')
    linear_combination -e

theorem pair_relation {U V : ℚ} (hu : 0<U ∧ U<1) (hv : 0<V ∧ V<1) :
    evenValue U V * oddValue U V = 2*evenValue U V-1 := by
  unfold evenValue oddValue
  field_simp [show 2-U-V≠0 by linarith [hu.2,hv.2],
    sub_ne_zero.mpr (prod_lt_one hu.2 hv.1 hv.2).ne']
  ring

/-- A pair of interior cube readings can pass at most one tie. -/
theorem one_tie {U V x y : ℚ} (hu : 0<U ∧ U<1) (hv : 0<V ∧ V<1)
    (a : x^3=evenValue U V) (b : y^3=oddValue U V) : False := by
  have e : (1:ℚ)^3+(x*y)^3=2*x^3 := by
    rw [mul_pow,a,b]
    linarith only [pair_relation hu hv]
  have xlt : x^3<1 := by
    rw [a,evenValue,div_lt_iff₀ (by linarith [hu.2,hv.2] : 0<2-U-V)]
    nlinarith only [mul_pos (sub_pos.mpr hu.2) (sub_pos.mpr hv.2)]
  have xpos : 0<x^3 := by
    rw [a,evenValue]
    exact div_pos (sub_pos.mpr (prod_lt_one hu.2 hv.1 hv.2)) (by linarith [hu.2,hv.2])
  rcases CubeProgressions.rational_cube_progression.mp e with h|h
  · rw [←h.1] at xlt; norm_num at xlt
  · rw [h.1] at xpos; norm_num at xpos

theorem even_off_diagonal {a x : ℚ} (ha : 0<a ∧ a<1)
    (e : x^3=evenValue (a^3) (a^3)) : False := by
  have al : a^3<1 := pow_lt_one₀ ha.1.le ha.2 (by decide)
  have f : a^3+1^3=2*x^3 := by
    rw [e,evenValue]
    field_simp [show (2:ℚ)-a^3-a^3≠0 by linarith]
    ring
  rcases CubeProgressions.rational_cube_progression.mp f with h|h
  · exact ha.2.ne (h.1.trans h.2)
  · linarith [h.2,ha.1]

theorem odd_off_diagonal {a y : ℚ} (ha : 0<a ∧ a<1)
    (e : y^3=oddValue (a^3) (a^3)) : False := by
  have al : a^3<1 := pow_lt_one₀ ha.1.le ha.2 (by decide)
  have pos : 0<a^3 := pow_pos ha.1 3
  have f : a^3+1^3=2*(a/y)^3 := by
    have yl : 0<y^3 := by
      rw [e,oddValue]
      apply div_pos
      · nlinarith only [mul_pos pos (sub_pos.mpr al)]
      · exact sub_pos.mpr (prod_lt_one al pos al)
    rw [div_pow,←mul_div_assoc,eq_div_iff (ne_of_gt yl)]
    norm_num only [one_pow]
    have d : 1-a^3*a^3≠0 := sub_ne_zero.mpr (prod_lt_one al pos al).ne'
    have cleared : y^3*(1-a^3*a^3)=a^3+a^3-2*a^3*a^3 :=
      (eq_div_iff d).mp e
    apply mul_right_cancel₀ (sub_ne_zero.mpr al.ne')
    linear_combination cleared
  rcases CubeProgressions.rational_cube_progression.mp f with h|h
  · exact ha.2.ne (h.1.trans h.2)
  · linarith [h.2,ha.1]

private theorem class_three {g : Grid ℤ} (hg : g∈candidates) {i j : Fin 3}
    (cls : (cells hg i j).d=3) : shiftThree (ratio g i j) := by
  let d := cells hg i j
  have read := d.read
  change d.ratio^3+2=(d.d:ℚ)*((d.z:ℚ)/d.b)^3 at read
  rw [show d.d=3 from cls,show d.ratio=ratio g i j from rep_ratio ..] at read
  exact ⟨_,by exact_mod_cast read⟩

/-- The arithmetic test needs just the tie and these two class-3 arms,
which in particular need not come from a two-dimensional valuation plane. -/
theorem grid_pair {g : Grid ℤ} (hg : g∈candidates)
    (top : shiftThree (ratio g 0 1)) (bottom : shiftThree (ratio g 2 1)) :
    let r := ratio g 2 2
    let b := ratio g 2 0
    let c := ratio g 0 2
    let t := ratio g 0 0
    (b=c ∨ r=t) →
    ∃ n m : ℤ, n%3=1 ∧ m%3=1 ∧ n≠m ∧
      readValue n=(r*b)^3 ∧ readValue m=(c*t)^3 ∧
      ((b=c ∧ b^3=evenValue (readValue n) (readValue m)) ∨
       (r=t ∧ r^3=oddValue (readValue n) (readValue m))) := by
  dsimp only
  intro tie
  rw [←ratio_mul hg 0] at top
  rw [←ratio_mul hg 2] at bottom
  obtain ⟨n,nn,rn⟩ := WholeSquareSixShiftClassification.orbit.parametrize _ bottom
  obtain ⟨m,mm,rm⟩ := WholeSquareSixShiftClassification.orbit.parametrize _ top
  have rel := rectangle_relation hg
  have R := WholeSquareMixedCubicBand.ratio_range hg 2 2
  have B := WholeSquareMixedCubicBand.ratio_range hg 2 0
  have C := WholeSquareMixedCubicBand.ratio_range hg 0 2
  have T := WholeSquareMixedCubicBand.ratio_range hg 0 0
  have low : 0<ratio g 2 2*ratio g 2 0 ∧ ratio g 2 2*ratio g 2 0<1 :=
    ⟨mul_pos R.1 B.1,prod_lt_one R.2 B.1 B.2⟩
  have out :
      (ratio g 2 0=ratio g 0 2 ∧ (ratio g 2 0)^3=evenValue (readValue n) (readValue m)) ∨
      (ratio g 2 2=ratio g 0 0 ∧ (ratio g 2 2)^3=oddValue (readValue n) (readValue m)) := by
    rw [rn,rm]
    rcases tie with h|h
    · rw [←h] at rel ⊢
      exact Or.inl ⟨rfl,(even_chart R B T).mp rel⟩
    · rw [←h] at rel ⊢
      rw [mul_comm (ratio g 2 2) (ratio g 2 0)]
      exact Or.inr ⟨rfl,(odd_chart B C R).mp rel⟩
  refine ⟨n,m,nn,mm,?_,rn,rm,out⟩
  intro eq
  have val := congrArg readValue eq
  rw [rn] at val
  rcases out with ⟨_,h⟩|⟨_,h⟩
  · rw [←val,rn] at h
    exact even_off_diagonal low h
  · rw [←val,rn] at h
    exact odd_off_diagonal low h

theorem plane_pair {g : Grid ℤ} (hg : g∈candidates) (plane : Plane (cells hg)) :
    let r := ratio g 2 2
    let b := ratio g 2 0
    let c := ratio g 0 2
    let t := ratio g 0 0
    ∃ n m : ℤ, n%3=1 ∧ m%3=1 ∧ n≠m ∧
      readValue n=(r*b)^3 ∧ readValue m=(c*t)^3 ∧
      ((b=c ∧ b^3=evenValue (readValue n) (readValue m)) ∨
       (r=t ∧ r^3=oddValue (readValue n) (readValue m))) := by
  have arms := (WholeSquareSixShiftGlobal.center_arms hg plane).1
  have h := WholeSquareSixShiftGlobal.plane_tie hg plane
  exact grid_pair hg (class_three hg (arms (0,1) (by decide)))
    (class_three hg (arms (2,1) (by decide))) (h.imp And.left And.left)

def common {R : Type*} [CommRing R] (a b c d : R) : R := (b*d)^3-(a*c)^3
def evenDen {R : Type*} [CommRing R] (a b c d : R) : R := 2*(b*d)^3-(a*d)^3-(b*c)^3
def oddNum {R : Type*} [CommRing R] (a b c d : R) : R := (a*d)^3+(b*c)^3-2*(a*c)^3

theorem same_gcd (a b c d : ℤ) :
    Int.gcd (common a b c d) (evenDen a b c d)=Int.gcd (common a b c d) (oddNum a b c d) := by
  let n := common a b c d
  let e := evenDen a b c d
  let o := oddNum a b c d
  have bal : e+o=2*n := by unfold e o n evenDen oddNum common; ring
  change Int.gcd n e=Int.gcd n o
  apply Nat.dvd_antisymm
  · have hn := Int.gcd_dvd_left n e
    apply Int.dvd_gcd hn
    rw [show o=2*n-e by linarith]
    exact dvd_sub (hn.mul_left 2) (Int.gcd_dvd_right n e)
  · have hn := Int.gcd_dvd_left n o
    apply Int.dvd_gcd hn
    rw [show e=2*n-o by linarith]
    exact dvd_sub (hn.mul_left 2) (Int.gcd_dvd_right n o)

theorem gcd_deficits (a b c d : ℤ) :
    Int.gcd (common a b c d) (evenDen a b c d) =
      Int.gcd (common a b c d) ((b^3-a^3)*(d^3-c^3)) := by
  have bal : evenDen a b c d=(b^3-a^3)*(d^3-c^3)+common a b c d := by
    unfold evenDen common
    ring
  rw [bal,Int.gcd_add_self_right]

theorem common_zero {F : Type*} [Field F] {a b c d : F}
    (ab : a≠0 ∨ b≠0) (cd : c≠0 ∨ d≠0) :
    common a b c d=0 ∧ evenDen a b c d=0 ↔
      b≠0 ∧ d≠0 ∧ a^3=b^3 ∧ c^3=d^3 := by
  constructor
  · rintro ⟨n,e⟩
    have left {a b c d : F} (ab : a≠0 ∨ b≠0) (cd : c≠0 ∨ d≠0)
        (n : common a b c d=0) (e : evenDen a b c d=0) : b≠0 := by
      intro bz
      subst b
      have az : a≠0 := ab.resolve_right (by simp)
      have cz : c=0 := by
        have h : (a*c)^3=0 := by simpa [common] using n
        exact (mul_eq_zero.mp ((pow_eq_zero_iff (by decide : 3≠0)).mp h)).resolve_left az
      subst c
      have hz : (a*d)^3=0 := by simpa [evenDen] using e
      exact pow_ne_zero 3 (mul_ne_zero az (cd.resolve_left (by simp))) hz
    have cs : common c d a b = common a b c d := by unfold common; ring
    have es : evenDen c d a b = evenDen a b c d := by unfold evenDen; ring
    have bn := left ab cd n e
    have dn := left cd ab (cs.trans n) (es.trans e)
    have same {a b c d : F} (dn : d≠0) (n : common a b c d=0) (e : evenDen a b c d=0) :
        a^3=b^3 := by
      have z : (a^3-b^3)^2*d^3=0 := by
        unfold common at n
        unfold evenDen at e
        linear_combination b^3*n-a^3*e
      exact sub_eq_zero.mp ((pow_eq_zero_iff (by decide : 2≠0)).mp
        ((mul_eq_zero.mp z).resolve_right (pow_ne_zero 3 dn)))
    exact ⟨bn,dn,same dn n e,same bn (cs.trans n) (es.trans e)⟩
  · rintro ⟨_,_,a',c'⟩
    constructor <;> simp only [common,evenDen,mul_pow,a',c'] <;> ring

private theorem cleared {a b c d : ℤ} (ab : 0<a ∧ a<b) (cd : 0<c ∧ c<d) :
    0<common a b c d ∧ 0<evenDen a b c d ∧ 0<oddNum a b c d ∧
    evenValue (((a:ℚ)/b)^3) (((c:ℚ)/d)^3)= ((common a b c d:ℤ):ℚ)/(evenDen a b c d:ℤ) ∧
    oddValue (((a:ℚ)/b)^3) (((c:ℚ)/d)^3)= ((oddNum a b c d:ℤ):ℚ)/(common a b c d:ℤ) := by
  have bp := ab.1.trans ab.2
  have dp := cd.1.trans cd.2
  have mono := Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)
  have bd_ad := mono (mul_lt_mul_of_pos_right ab.2 dp)
  have bd_bc := mono (mul_lt_mul_of_pos_left cd.2 bp)
  have ad_ac := mono (mul_lt_mul_of_pos_left cd.2 ab.1)
  have bc_ac := mono (mul_lt_mul_of_pos_right ab.2 cd.1)
  have np : 0<common a b c d := by unfold common; linarith only [bd_ad,ad_ac]
  have ep : 0<evenDen a b c d := by unfold evenDen; linarith only [bd_ad,bd_bc]
  have op : 0<oddNum a b c d := by unfold oddNum; linarith only [ad_ac,bc_ac]
  have bc : (b:ℚ)≠0 := by exact_mod_cast bp.ne'
  have dc : (d:ℚ)≠0 := by exact_mod_cast dp.ne'
  let u := ((a:ℚ)/b)^3
  let v := ((c:ℚ)/d)^3
  have n : ((common a b c d:ℤ):ℚ)=(b*d)^3*(1-u*v) := by
    push_cast [common]
    dsimp [u,v]
    field_simp [bc,dc]
  have e : ((evenDen a b c d:ℤ):ℚ)=(b*d)^3*(2-u-v) := by
    push_cast [evenDen]
    dsimp [u,v]
    field_simp [bc,dc]
  have o : ((oddNum a b c d:ℤ):ℚ)=(b*d)^3*(u+v-2*u*v) := by
    push_cast [oddNum]
    dsimp [u,v]
    field_simp [bc,dc]
  refine ⟨np,ep,op,?_,?_⟩
  · change evenValue u v=_
    rw [n,e,mul_div_mul_left _ _ (pow_ne_zero 3 (mul_ne_zero bc dc))]
    rfl
  · change oddValue u v=_
    rw [n,o,mul_div_mul_left _ _ (pow_ne_zero 3 (mul_ne_zero bc dc))]
    rfl

private theorem integer_cube_test {N D : ℤ} (dn : D≠0) :
    (∃ x : ℚ, x^3=(N:ℚ)/D) ↔ ∃ k : ℤ, N*D^2=k^3 := by
  have dq : (D:ℚ)≠0 := by exact_mod_cast dn
  constructor
  · rintro ⟨x,e⟩
    apply OMA.WitnessSearch.int_cube_of_rat_cube (r:=x*D)
    push_cast
    rw [mul_pow,e]
    field_simp [dq]
  · rintro ⟨k,e⟩
    refine ⟨(k:ℚ)/D,?_⟩
    have eq : (N:ℚ)*(D:ℚ)^2=(k:ℚ)^3 := by exact_mod_cast e
    rw [div_pow,←eq]
    field_simp [dq]

/-- Each branch requires a single ordinary integer cube test after clearing denominators. -/
theorem integer_pair_test {a b c d : ℤ} (ab : 0<a ∧ a<b) (cd : 0<c ∧ c<d) :
    let N := common a b c d
    let D₀ := evenDen a b c d
    let D₁ := oddNum a b c d
    let U := ((a:ℚ)/b)^3
    let V := ((c:ℚ)/d)^3
    ((∃ x : ℚ, x^3=evenValue U V) ↔ ∃ k : ℤ, N*D₀^2=k^3) ∧
    ((∃ x : ℚ, x^3=oddValue U V) ↔ ∃ k : ℤ, D₁*N^2=k^3) := by
  obtain ⟨np,ep,_,he,ho⟩ := cleared ab cd
  dsimp only
  rw [he,ho]
  exact ⟨integer_cube_test ep.ne',integer_cube_test np.ne'⟩

private theorem cube_num {n d : ℤ} (dp : 0<d) {x : ℚ} (e : x^3=(n:ℚ)/d) :
    x.num^3=n/(Int.gcd n d:ℤ) := by
  have ee := congrArg Rat.num e
  rw [←Rat.divInt_eq_div,Rat.num_pow,Rat.num_divInt,Int.sign_eq_one_of_pos dp,
    one_mul,Int.gcd_comm] at ee
  exact ee

/-- Fermat forces a noncube common divisor of the two cleared forms. -/
theorem noncube_gcd {a b c d : ℤ} (ab : 0<a ∧ a<b) (cd : 0<c ∧ c<d)
    (pass : (∃ x : ℚ, x^3=evenValue (((a:ℚ)/b)^3) (((c:ℚ)/d)^3)) ∨
      (∃ x : ℚ, x^3=oddValue (((a:ℚ)/b)^3) (((c:ℚ)/d)^3))) :
    ¬∃ k : ℤ, (Int.gcd (common a b c d) (evenDen a b c d):ℤ)=k^3 := by
  obtain ⟨np,ep,op,E,O⟩ := cleared ab cd
  let n := common a b c d
  let G : ℤ := Int.gcd n (evenDen a b c d)
  have dvd : G∣n := Int.gcd_dvd_left _ _
  have x : ∃ w : ℤ, w^3=n/G := by
    rcases pass with ⟨x,h⟩|⟨x,h⟩
    · exact ⟨x.num,cube_num ep (h.trans E)⟩
    · have h' : (x⁻¹)^3=(n:ℚ)/(oddNum a b c d:ℤ) := by
        rw [inv_pow,h,O,inv_div]
      have eq := cube_num op h'
      rw [←same_gcd] at eq
      exact ⟨(x⁻¹).num, eq⟩
  rintro ⟨k,kg⟩
  obtain ⟨w,hw⟩ := x
  have nCube : n=(w*k)^3 := by rw [mul_pow,←kg,hw,Int.ediv_mul_cancel dvd]
  have nz : (w*k:ℤ)≠0 := by intro z; rw [z,zero_pow (by decide)] at nCube; exact np.ne' nCube
  exact (fermatLastTheoremFor_iff_rat.mp fermatLastTheoremThree)
    ((a*c:ℤ):ℚ) ((w*k:ℤ):ℚ) ((b*d:ℤ):ℚ)
    (by exact_mod_cast mul_ne_zero ab.1.ne' cd.1.ne')
    (by exact_mod_cast nz)
    (by exact_mod_cast mul_ne_zero (ab.1.trans ab.2).ne' (cd.1.trans cd.2).ne')
    (by
      have eq : (a*c)^3+(w*k)^3=(b*d)^3 := by rw [←nCube]; unfold n common; ring
      exact_mod_cast eq)

theorem shared_place {a b c d : ℤ} (ab : 0<a ∧ a<b) (cd : 0<c ∧ c<d)
    (copAB : IsCoprime a b) (copCD : IsCoprime c d)
    (pass : (∃ x : ℚ, x^3=evenValue (((a:ℚ)/b)^3) (((c:ℚ)/d)^3)) ∨
      (∃ x : ℚ, x^3=oddValue (((a:ℚ)/b)^3) (((c:ℚ)/d)^3))) :
    ∃ p : ℕ, p.Prime ∧ (Int.gcd (common a b c d) (evenDen a b c d)).factorization p%3≠0 ∧
      (b:ZMod p)≠0 ∧ (d:ZMod p)≠0 ∧
      (a:ZMod p)^3=(b:ZMod p)^3 ∧ (c:ZMod p)^3=(d:ZMod p)^3 := by
  let G := Int.gcd (common a b c d) (evenDen a b c d)
  have no := noncube_gcd ab cd pass
  have g : G≠0 := by
    intro eq
    exact no ⟨0,by change (G:ℤ)=0^3; rw [eq]; norm_num⟩
  obtain ⟨p,hp₀⟩ : ∃ p : ℕ, G.factorization p%3≠0 := by
    by_contra! h
    have r : remainder G=1 := by
      apply Nat.eq_of_factorization_eq (part_pos G (· % 3) (by decide)).ne' one_ne_zero
      intro q
      change (remainder G).factorization q=(Nat.factorization 1) q
      rw [remainder_digit,h q]
      simp
    have e := decompose G g
    rw [r,one_mul] at e
    exact no ⟨cubeRootPart G,by exact_mod_cast e⟩
  have hp : p.Prime := by
    by_contra np
    rw [Nat.factorization_eq_zero_of_not_prime _ np] at hp₀
    exact hp₀ rfl
  have fn : G.factorization p≠0 := fun z => hp₀ (by rw [z])
  have pG : p∣G := Nat.dvd_of_factorization_pos fn
  let : Fact p.Prime := ⟨hp⟩
  have pG' : (p:ℤ)∣(G:ℤ) := by exact_mod_cast pG
  have both {a b : ℤ} (cop : IsCoprime a b) : (a:ZMod p)≠0 ∨ (b:ZMod p)≠0 := by
    by_contra! bad
    obtain ⟨x,y,e⟩ := cop
    have ee := congrArg (Int.castRingHom (ZMod p)) e
    simp [bad.1,bad.2] at ee
  have nc := (ZMod.intCast_zmod_eq_zero_iff_dvd (common a b c d) p).mpr
    (pG'.trans (Int.gcd_dvd_left _ _))
  have ec := (ZMod.intCast_zmod_eq_zero_iff_dvd (evenDen a b c d) p).mpr
    (pG'.trans (Int.gcd_dvd_right _ _))
  push_cast [common,evenDen] at nc ec
  refine ⟨p,hp,hp₀,(common_zero (both copAB) (both copCD)).mp ?_⟩
  exact ⟨by simpa only [common] using nc,by simpa only [evenDen] using ec⟩

open ExclusiveDiagonalReduction

theorem reading_mod7 {a : ℚ} (h : shiftThree a) :
    Intg 7 (a^3) ∧ ((a^3:ℚ):ZMod 7)=1 := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨x,e⟩ := h
  obtain ⟨ia,ix⟩ := WholeSquareSixShiftResidues.integral_shift (p:=7) e (by decide +kernel)
  have eq := congrArg (fun r : ℚ => (r:ZMod 7)) e
  rw [cast_add (intg_pow ia 3) (intg_ofNat 2),cast_pow ia,cast_mul (intg_ofNat 3) (intg_pow ix 3),
    cast_pow ix] at eq
  have test : ∀ u v : ZMod 7, u^3+2=3*v^3 → u^3=1 := by decide +kernel
  exact ⟨intg_pow ia 3,by rw [cast_pow ia]; exact test _ _ (by simpa using eq)⟩

private instance prime13 : Fact (Nat.Prime 13) := ⟨by decide⟩

private theorem residue_three13 {a : ℚ} (h : shiftThree a) :
    Intg 13 (a^3) ∧
      (((a^3:ℚ):ZMod 13)=0 ∨ ((a^3:ℚ):ZMod 13)=1 ∨ ((a^3:ℚ):ZMod 13)=8) := by
  obtain ⟨x,e⟩ := h
  obtain ⟨ia,ix⟩ := WholeSquareSixShiftResidues.integral_shift (p:=13) e (by decide +kernel)
  have eq := congrArg (fun r : ℚ => (r:ZMod 13)) e
  rw [cast_add (intg_pow ia 3) (intg_ofNat 2),cast_pow ia,cast_mul (intg_ofNat 3) (intg_pow ix 3),
    cast_pow ix] at eq
  have check : ∀ u v : ZMod 13, u^3+2=3*v^3 → u^3=0 ∨ u^3=1 ∨ u^3=8 := by decide +kernel
  exact ⟨intg_pow ia 3,by rw [cast_pow ia]; exact check _ _ (by simpa using eq)⟩

private theorem residue_cube {p : ℕ} [Fact p.Prime] {s a b : ℚ}
    (ia : Intg p a) (ib : Intg p b) (non : (b:ZMod p)≠0) (eq : s^3=a/b) :
    ∃ v : ZMod p, v^3=(a:ZMod p)/(b:ZMod p) := by
  obtain ⟨integ,form⟩ := intg_div ia ib non
  have ip : Intg p (s^3) := eq ▸ integ
  have is : Intg p s := by
    unfold Intg at ip ⊢
    rw [Rat.den_pow,Nat.cast_pow] at ip
    exact fun z => ip (by simp [z])
  exact ⟨s,by rw [←cast_pow is,eq,form]⟩

theorem even_mod13 {a b s : ℚ} (ha : shiftThree a) (hb : shiftThree b)
    (eq : s^3=evenValue (a^3) (b^3)) :
    ((a^3:ℚ):ZMod 13)=1 ∨ ((b^3:ℚ):ZMod 13)=1 := by
  obtain ⟨ia,ra⟩ := residue_three13 ha
  obtain ⟨ib,rb⟩ := residue_three13 hb
  by_contra! bad
  let U := ((a^3:ℚ):ZMod 13)
  let V := ((b^3:ℚ):ZMod 13)
  have hu : U=0 ∨ U=8 := ra.elim Or.inl (fun h => Or.inr (h.resolve_left bad.1))
  have hv : V=0 ∨ V=8 := rb.elim Or.inl (fun h => Or.inr (h.resolve_left bad.2))
  have test : ∀ u v : ZMod 13, (u=0 ∨ u=8) → (v=0 ∨ v=8) →
      2-u-v≠0 ∧ ∀ z : ZMod 13, z^3≠evenValue u v := by decide +kernel
  obtain ⟨hn,deny⟩ := test U V hu hv
  have cn : ((2-a^3-b^3:ℚ):ZMod 13)=2-U-V := by
    rw [cast_sub (intg_sub (intg_ofNat 2) ia) ib,cast_sub (intg_ofNat 2) ia]; simp [U,V]
  have cm : ((1-a^3*b^3:ℚ):ZMod 13)=1-U*V := by
    rw [cast_sub intg_one (intg_mul ia ib),cast_mul ia ib]; simp [U,V]
  obtain ⟨z,e⟩ := residue_cube (intg_sub intg_one (intg_mul ia ib))
    (intg_sub (intg_sub (intg_ofNat 2) ia) ib) (cn ▸ hn) eq
  exact deny z (by simpa only [cn,cm,evenValue] using e)

theorem odd_mod13 {a b s : ℚ} (ha : shiftThree a) (hb : shiftThree b)
    (eq : s^3=oddValue (a^3) (b^3)) :
    ¬(((a^3:ℚ):ZMod 13)=8 ∧ ((b^3:ℚ):ZMod 13)=8) := by
  obtain ⟨ia,_⟩ := residue_three13 ha
  obtain ⟨ib,_⟩ := residue_three13 hb
  rintro ⟨ra,rb⟩
  have ip := intg_mul ia ib
  have cq : ((1-a^3*b^3:ℚ):ZMod 13)=1-8*8 := by
    rw [cast_sub intg_one ip,cast_mul ia ib,ra,rb]; norm_num
  have cp : ((a^3+b^3-2*(a^3*b^3):ℚ):ZMod 13)=8+8-2*(8*8) := by
    rw [cast_sub (intg_add ia ib) (intg_mul (intg_ofNat 2) ip),
      cast_add ia ib,cast_mul (intg_ofNat 2) ip,cast_mul ia ib,ra,rb]; norm_num
  have raw : s^3=(a^3+b^3-2*(a^3*b^3))/(1-a^3*b^3) := by
    rw [eq,oddValue]; ring
  obtain ⟨z,ez⟩ := residue_cube (intg_sub (intg_add ia ib) (intg_mul (intg_ofNat 2) ip))
    (intg_sub intg_one ip) (by rw [cq]; decide) raw
  have bad : ∀ z : ZMod 13, z^3≠(8+8-2*(8*8))/(1-8*8) := by decide +kernel
  exact bad z (by rw [cp,cq] at ez; exact ez)

open WholeSquareSixShiftArithmetic (B point nonsingular Y affine_of_nonzero)
open ExclusiveDiagonalMW (coords coords_nsmul mulN zsmul_emod eq_zero_of_coords)

private def residueY13 (i : Fin 21) : Option ℕ :=
  (mulN 13 (some (3,6)) i.val).map Prod.snd

private theorem point_of_reading {a x : ℚ} {n : ℤ} (nn : n%3=1)
    (read : readValue n=a^3) (e : a^3+2=3*x^3) :
    n • B = point (3*a*x) (3*(a^3+1)) (WholeSquareSixShiftBands.shift_curve e) := by
  have nz : n≠0 := by omega
  obtain ⟨u,v,ev,pt⟩ := affine_of_nonzero (WholeSquareSixShiftReduction.orbit_regular nz).1
  have rr := WholeSquareSixShiftClassification.reading WholeSquareSixShiftCanonical.heightLaw n nz
  rw [read,pt] at rr
  change a^3=(v-3)/3 at rr
  have yy : v=3*(a^3+1) := by linarith
  have eu : u^3=(3*a*x)^3 := by
    have ex := WholeSquareSixShiftBands.shift_curve e
    rw [yy] at ev
    linarith only [ev,ex]
  exact pt.trans (WholeSquareSixShiftClassification.point_ext ev _
    ((Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).injective eu) yy)

/-- At 13, the possible index readings of 1 and 8 have disjoint residue sets. -/
theorem index_mod13 {a : ℚ} (ha : shiftThree a) {n : ℤ} (nn : n%3=1)
    (read : readValue n=a^3) :
    ((((a^3:ℚ):ZMod 13)=1) ↔ n%21=1 ∨ n%21=4 ∨ n%21=16) ∧
    ((((a^3:ℚ):ZMod 13)=8) ↔ n%21=10 ∨ n%21=13 ∨ n%21=19) := by
  obtain ⟨x,e⟩ := ha
  have eq := point_of_reading nn read e
  obtain ⟨ia,ix⟩ := WholeSquareSixShiftResidues.integral_shift (p:=13) e (by decide +kernel)
  let g : Good 13 (9:ℚ) (9:ZMod 13) := WholeSquareSixShiftReduction.good (by decide)
  have rg {u v : ℚ} (e : v^2=u^3+9) (i : Intg 13 u) :
      coords (redHom g (point u v e))=some ((u:ZMod 13).val,(v:ZMod 13).val) := by
    change coords (redP g (.some u v (nonsingular e)))=_
    rw [redP_some_int g _ i]
    rfl
  have rb : coords (redHom g B)=some (3,6) := by
    have rr : coords (redHom g B)=some ((3:ZMod 13).val,(6:ZMod 13).val) := by
      simpa only [B,Rat.cast_ofNat] using rg (u:=3) (v:=6) (by norm_num) (intg_ofNat 3)
    exact rr.trans (by decide)
  have ann := eq_zero_of_coords ((coords_nsmul (by decide : 13≠2) rb 21).trans (by decide +kernel))
  have p := congrArg (fun P => (coords (redHom g P)).map Prod.snd) eq
  simp only [map_zsmul,zsmul_emod (by decide : 0<21) ann n,coords_nsmul (by decide : 13≠2) rb,
    rg _ (intg_mul (intg_mul (intg_ofNat 3) ia) ix), Option.map_some] at p
  let i : Fin 21 := ⟨(n%21).toNat,by omega⟩
  have m : i.val%3=1 := by dsimp [i]; omega
  have castY : ((3*(a^3+1):ℚ):ZMod 13)=3*(((a^3:ℚ):ZMod 13)+1) := by
    rw [cast_mul (intg_ofNat 3) (intg_add (intg_pow ia 3) intg_one),
      cast_add (intg_pow ia 3) intg_one]
    simp
  have ep : residueY13 i=some (3*(((a^3:ℚ):ZMod 13)+1)).val := by
    rw [castY] at p
    exact p
  have tab : ∀ (i : Fin 21) (u : ZMod 13), i.val%3=1 →
      residueY13 i=some (3*(u+1)).val →
      ((u=1 ↔ i.val=1 ∨ i.val=4 ∨ i.val=16) ∧
       (u=8 ↔ i.val=10 ∨ i.val=13 ∨ i.val=19)) := by decide +kernel
  obtain ⟨a1,a8⟩ := tab i _ m ep
  dsimp [i] at a1 a8
  constructor
  · rw [a1]; omega
  · rw [a8]; omega

theorem even_indices13 {a b s : ℚ} (ha : shiftThree a) (hb : shiftThree b)
    {n m : ℤ} (nn : n%3=1) (mm : m%3=1)
    (rn : readValue n=a^3) (rm : readValue m=b^3)
    (e : s^3=evenValue (readValue n) (readValue m)) :
    (n%21=1 ∨ n%21=4 ∨ n%21=16) ∨ (m%21=1 ∨ m%21=4 ∨ m%21=16) := by
  rw [rn,rm] at e
  exact (even_mod13 ha hb e).imp (index_mod13 ha nn rn).1.mp (index_mod13 hb mm rm).1.mp

theorem odd_indices13 {a b s : ℚ} (ha : shiftThree a) (hb : shiftThree b)
    {n m : ℤ} (nn : n%3=1) (mm : m%3=1)
    (rn : readValue n=a^3) (rm : readValue m=b^3)
    (e : s^3=oddValue (readValue n) (readValue m)) :
    ¬((n%21=10 ∨ n%21=13 ∨ n%21=19) ∧ (m%21=10 ∨ m%21=13 ∨ m%21=19)) := by
  rw [rn,rm] at e
  intro both
  exact odd_mod13 ha hb e
    ⟨(index_mod13 ha nn rn).2.mpr both.1,(index_mod13 hb mm rm).2.mpr both.2⟩

theorem plane_pair_sieved {g : Grid ℤ} (hg : g∈candidates) (plane : Plane (cells hg)) :
    let r := ratio g 2 2
    let b := ratio g 2 0
    let c := ratio g 0 2
    let t := ratio g 0 0
    ∃ n m : ℤ, n%3=1 ∧ m%3=1 ∧ n≠m ∧
      readValue n=(r*b)^3 ∧ readValue m=(c*t)^3 ∧
      ((b=c ∧ b^3=evenValue (readValue n) (readValue m) ∧
        ((n%21=1 ∨ n%21=4 ∨ n%21=16) ∨ (m%21=1 ∨ m%21=4 ∨ m%21=16))) ∨
       (r=t ∧ r^3=oddValue (readValue n) (readValue m) ∧
        ¬((n%21=10 ∨ n%21=13 ∨ n%21=19) ∧ (m%21=10 ∨ m%21=13 ∨ m%21=19)))) := by
  obtain ⟨n,m,nn,mm,ne,rn,rm,side⟩ := plane_pair hg plane
  have arms := (WholeSquareSixShiftGlobal.center_arms hg plane).1
  have bottom : shiftThree (ratio g 2 2*ratio g 2 0) := by
    rw [ratio_mul hg 2]
    exact class_three hg (arms (2,1) (by decide))
  have top : shiftThree (ratio g 0 2*ratio g 0 0) := by
    rw [ratio_mul hg 0]
    exact class_three hg (arms (0,1) (by decide))
  refine ⟨n,m,nn,mm,ne,rn,rm,?_⟩
  rcases side with ⟨h,e⟩|⟨h,e⟩
  · exact Or.inl ⟨h,e,even_indices13 bottom top nn mm rn rm e⟩
  · exact Or.inr ⟨h,e,odd_indices13 bottom top nn mm rn rm e⟩

theorem arm_index_height {g : Grid ℤ} (hg : g∈candidates) {i j : Fin 3}
    (cls : (cells hg i j).d=3) {n : ℤ} (nn : n%3=1) (read : readValue n=(ratio g i j)^3) :
    (n:ℝ)^2*WholeSquareSixShiftCanonical.heightLaw.value B-19/6 ≤
      2*Real.logb 2 (g 2 2:ℝ) := by
  let q := ratio g i j
  let c := cells hg i j
  let x : ℚ := (c.z:ℚ)/c.b
  have shift : q^3+2=3*x^3 := by
    have e := c.read
    change c.ratio^3+2=(c.d:ℚ)*x^3 at e
    rw [show c.ratio=q from rep_ratio ..,show c.d=3 from cls] at e
    exact e
  have P := point_of_reading nn read shift
  have qr := WholeSquareMixedCubicBand.ratio_range hg i j
  have xp : 0<x := by
    by_contra! h
    have no := (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).monotone h
    exact (by have z : 0<q^3 := pow_pos qr.1 3; norm_num at no; linarith)
  have xl : x<1 := by
    by_contra! h
    have lo := pow_le_pow_left₀ (by norm_num : (0:ℚ)≤1) h 3
    have hi := pow_lt_one₀ qr.1.le qr.2 (by decide : 3≠0)
    change q^3<1 at hi
    linarith
  let δ := WholeSquareSixShiftDenominators.delta (n • B)
  have size : |WholeSquareSixShiftArithmetic.X (n • B)|≤10 := by
    rw [P]
    change |3*q*x|≤10
    rw [abs_of_pos (by have p : 0<q := qr.1; positivity)]
    have sm : q*x<1 := prod_lt_one qr.2 xp xl
    linarith
  have Qx : WholeSquareSixShiftArithmetic.X (n • B)=((3*(c.a:ℤ)*c.z:ℤ):ℚ)/((c.b:ℤ)^2:ℤ) := by
    rw [P]
    change 3*q*x=_
    rw [←show c.ratio=q from rep_ratio ..]
    unfold WholeSquareParityRectangleShift.ShiftRep.ratio
    push_cast
    dsimp [x]
    have bq : (c.b:ℚ)≠0 := by exact_mod_cast c.b_pos.ne'
    field_simp [bq]
  have dvd : ((WholeSquareSixShiftArithmetic.X (n • B)).den:ℤ)∣(c.b:ℤ)^2 := by
    rw [Qx,←Rat.divInt_eq_div]
    exact Rat.den_dvd _ _
  rw [WholeSquareSixShiftDenominators.delta_sq] at dvd
  have den : δ^2≤c.b^2 := by
    exact_mod_cast Int.le_of_dvd (pow_pos (show (0:ℤ)<c.b by exact_mod_cast c.b_pos) 2) dvd
  have bd : δ≤c.b := (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp den
  have Zb : (δ:ℤ)≤(g 2 2)^2 :=
    (show (δ:ℤ)≤c.b by exact_mod_cast bd).trans (WholeSquareSixShiftGlobal.class_height hg i j).2
  have low := WholeSquareSixShiftDenominators.delta_lower WholeSquareSixShiftCanonical.heightLaw size
  have hh : Real.logb 2 (δ:ℝ)≤ Real.logb 2 ((g 2 2:ℝ)^2) :=
    Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast WholeSquareSixShiftDenominators.delta_pos (n • B))
      (by exact_mod_cast Zb)
  rw [Real.logb_pow] at hh
  rw [WholeSquareSixShiftCanonical.heightLaw.scale] at low
  simpa using low.trans hh

theorem base_height_lower :
    (97:ℝ)/192 ≤ WholeSquareSixShiftCanonical.heightLaw.value B := by
  let h := WholeSquareSixShiftCanonical.heightLaw
  let a : ℝ := 497145
  have H4 : ExclusiveDiagonalHeight.H (WholeSquareSixShiftArithmetic.X ((4:ℤ) • B))=497145 := by
    rw [WholeSquareSixShiftArithmetic.four_B]
    decide +kernel
  have lower := Real.logb_le_logb_of_le (b:=(2:ℝ)) (by norm_num)
    (by positivity : (0:ℝ)<2^37) (show (2:ℝ)^37≤a^2 by norm_num [a])
  rw [Real.logb_pow,Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one] at lower
  have e := (abs_le.mp (h.precise ((4:ℤ) • B))).2
  rw [WholeSquareSixShiftArithmetic.naive,H4,h.scale] at e
  change Real.logb 2 a / 2 - (4:ℝ)^2*h.value B ≤ 7/6 at e
  norm_num at lower e
  linarith

/-- Two distinct strict readings force one index outside the certified small range.
The denominators of the actual grid arms then force this explicit lower height. -/
theorem plane_height {g : Grid ℤ} (hg : g∈candidates) (plane : Plane (cells hg)) :
    (2:ℤ)^63 < g 2 2 := by
  obtain ⟨n,m,nn,mm,ne,rn,rm,_⟩ := plane_pair hg plane
  have rn' : readValue n=(ratio g 2 1)^3 := by rwa [ratio_mul hg 2] at rn
  have rm' : readValue m=(ratio g 0 1)^3 := by rwa [ratio_mul hg 0] at rm
  have bounded {k : ℤ} {i : Fin 3} (kn : k%3=1) (read : readValue k=(ratio g i 1)^3)
      (sm : k.natAbs≤15) : k = -14 := by
    have a := WholeSquareMixedCubicBand.ratio_range hg i 1
    apply WholeSquareSixShiftGlobal.old_interval kn sm
    · rw [read]; exact pow_pos a.1 3
    · rw [read]; exact pow_lt_one₀ a.1.le a.2 (by decide)
  have large : 16 ≤ n.natAbs ∨ 16 ≤ m.natAbs := by
    by_contra! sm
    exact ne ((bounded nn rn' (by omega)).trans (bounded mm rm' (by omega)).symm)
  obtain ⟨k,large,cap⟩ : ∃ k : ℤ, 16 ≤ k.natAbs ∧
      (k:ℝ)^2*WholeSquareSixShiftCanonical.heightLaw.value B-19/6 ≤
        2*Real.logb 2 (g 2 2:ℝ) := by
    have arms := (WholeSquareSixShiftGlobal.center_arms hg plane).1
    rcases large with h|h
    · exact ⟨n,h,arm_index_height hg (arms (2,1) (by decide)) nn rn'⟩
    · exact ⟨m,h,arm_index_height hg (arms (0,1) (by decide)) mm rm'⟩
  have hB := base_height_lower
  have nSq : (16:ℝ)^2≤(k:ℝ)^2 := by
    have lb : 16^2 ≤ k.natAbs^2 := Nat.pow_le_pow_left large 2
    have sqN : (k.natAbs:ℤ)^2=k^2 := by
      rw [←Int.natCast_pow,←Int.natAbs_pow,Int.natAbs_of_nonneg (sq_nonneg _)]
    exact_mod_cast (show (16:ℤ)^2≤k^2 by rw [←sqN]; exact_mod_cast lb)
  by_contra! zg
  have h := Real.logb_le_logb_of_le (b:=2) (by norm_num)
    (show (0:ℝ)<(g 2 2:ℝ) by exact_mod_cast hg.1.2.1 2 2)
    (show (g 2 2:ℝ)≤(2:ℝ)^63 by exact_mod_cast zg)
  rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one] at h
  have hp : 0 ≤ WholeSquareSixShiftCanonical.heightLaw.value B := by linarith only [hB]
  have low : (16:ℝ)^2*(97/192) ≤ (k:ℝ)^2*WholeSquareSixShiftCanonical.heightLaw.value B :=
    (mul_le_mul_of_nonneg_left hB (sq_nonneg (16:ℝ))).trans (mul_le_mul_of_nonneg_right nSq hp)
  norm_num at low h
  linarith only [cap,h,low]

open scoped BigOperators

private theorem strict_product {a b : ℚ} (ha : 0<a ∧ a<1) (hb : 0<b ∧ b<1) :
    0<a*b ∧ a*b<1 := ⟨mul_pos ha.1 hb.1,prod_lt_one ha.2 hb.1 hb.2⟩

/-- Two strict distinct readings cannot both be scaled by the same strict
factor and still give two class-3 readings. -/
theorem no_class_three_scaling {a b s : ℚ}
    (ar : 0<a ∧ a<1) (br : 0<b ∧ b<1) (sr : 0<s ∧ s<1) (ab : a≠b)
    (a₀ : shiftThree a) (b₀ : shiftThree b)
    (a₁ : shiftThree (s*a)) (b₁ : shiftThree (s*b)) : False := by
  classical
  let orbit := WholeSquareSixShiftClassification.orbit
  obtain ⟨i,im,ir⟩ := orbit.parametrize _ a₀
  obtain ⟨j,jm,jr⟩ := orbit.parametrize _ b₀
  obtain ⟨k,km,kr⟩ := orbit.parametrize _ a₁
  obtain ⟨l,lm,lr⟩ := orbit.parametrize _ b₁
  let A : Finset ℤ := {i,j,k,l}
  let w (n : ℤ) := ((if n=k then 1 else 0)+(if n=j then 1 else 0)-
    (if n=l then 1 else 0)-(if n=i then 1 else 0) : ℤ)
  have valid : ∀ n∈A, n%3=1 ∧ 0<readValue n ∧ readValue n<1 := by
    have cube {q : ℚ} {n : ℤ} (mod : n%3=1) (read : readValue n=q^3) (qR : 0<q ∧ q<1) :
        n%3=1 ∧ 0<readValue n ∧ readValue n<1 := by
      exact ⟨mod,read ▸ pow_pos qR.1 3,read ▸ pow_lt_one₀ qR.1.le qR.2 (by decide)⟩
    intro n hn
    simp [A] at hn
    rcases hn with rfl|rfl|rfl|rfl
    · exact cube im ir ar
    · exact cube jm jr br
    · exact cube km kr (strict_product sr ar)
    · exact cube lm lr (strict_product sr br)
  have total (F : ℤ → ℤ) {n : ℤ} (hn : n∈A) :
      ∑ m∈A, (if m=n then 1 else 0)*F m = F n := by
    simp only [ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',if_pos hn]
  have cancel : ∀ p : ℕ, p.Prime → ∑ n∈A, w n*padicValRat p (readValue n)=0 := by
    intro p hp
    let : Fact p.Prime := ⟨hp⟩
    let F (n : ℤ) := padicValRat p (readValue n)
    have memi : i∈A := by simp [A]
    have memj : j∈A := by simp [A]
    have memk : k∈A := by simp [A]
    have meml : l∈A := by simp [A]
    change ∑ n∈A, w n*F n=0
    simp only [w,sub_mul,add_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      total F memi,total F memj,total F memk,total F meml]
    have eq : readValue k*readValue j=readValue l*readValue i := by rw [kr,jr,lr,ir]; ring
    have d := congrArg (padicValRat p) eq
    rw [padicValRat.mul (valid k memk).2.1.ne' (valid j memj).2.1.ne',
      padicValRat.mul (valid l meml).2.1.ne' (valid i memi).2.1.ne'] at d
    change F k+F j=F l+F i at d
    omega
  have kl : k≠l := by
    intro e
    have v := congrArg readValue e
    rw [kr,lr] at v
    exact ab (mul_left_cancel₀ sr.1.ne' ((Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).injective v))
  have ki : k≠i := by
    intro e
    have v := congrArg readValue e
    rw [kr,ir] at v
    have z := (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).injective v
    linarith only [z,mul_lt_mul_of_pos_right sr.2 ar.1]
  have bad := WholeSquareSixShiftGlobal.signed_readings valid cancel k (by simp [A])
  simp only [w,if_neg kl,if_neg ki,sub_zero] at bad
  split_ifs at bad <;> omega

/-- The arithmetic chamber of the fixed curve, in its cube-root coordinate. -/
def strictShift (x : ℚ) : Prop := 0<x ∧ x<1 ∧ shiftThree x

def reading (x : ℚ) : ℚ := 1/(1-x^3)

def sumSurface (e : ℚ) : Set (ℚ × ℚ × ℚ) :=
  {p | strictShift p.1 ∧ strictShift p.2.1 ∧ strictShift p.2.2 ∧
    reading p.2.2 = reading p.1 + reading p.2.1 - e}

def productSurface : Set (ℚ × ℚ × ℚ) :=
  {p | strictShift p.1 ∧ strictShift p.2.1 ∧ strictShift p.2.2 ∧
    reading p.1 * (reading p.2.2-reading p.2.1) = reading p.2.1*(reading p.2.1-1)}

private theorem cube_sub_pos {q : ℚ} (h : 0<q ∧ q<1) : 0<1-q^3 :=
  sub_pos.mpr (pow_lt_one₀ h.1.le h.2 (by decide))

theorem even_sum_reading {p q s : ℚ} (hp : 0<p ∧ p<1) (hq : 0<q ∧ q<1)
    (hs : 0<s ∧ s<1) (even : s^3=evenValue (p^3) (q^3)) :
    reading s=reading p+reading q := by
  have dn : 2-p^3-q^3≠0 := by linarith only [cube_sub_pos hp,cube_sub_pos hq]
  have e := (eq_div_iff dn).mp even
  unfold reading
  field_simp [(cube_sub_pos hp).ne',(cube_sub_pos hq).ne',(cube_sub_pos hs).ne']
  linear_combination e

theorem odd_sum_reading {p q s : ℚ} (hp : 0<p ∧ p<1) (hq : 0<q ∧ q<1)
    (hs : 0<s ∧ s<1) (odd : s^3=oddValue (p^3) (q^3)) :
    reading s=reading p+reading q-1 := by
  have pn : p^3<1 := by linarith only [cube_sub_pos hp]
  have qn : q^3<1 := by linarith only [cube_sub_pos hq]
  have dn : 1-p^3*q^3≠0 := sub_ne_zero.mpr (prod_lt_one pn (pow_pos hq.1 3) qn).ne'
  have e := (eq_div_iff dn).mp odd
  unfold reading
  field_simp [(cube_sub_pos hp).ne',(cube_sub_pos hq).ne',(cube_sub_pos hs).ne']
  linear_combination e

theorem even_product_reading {p q s t : ℚ} (hp : 0<p ∧ p<1) (hq : 0<q ∧ q<1)
    (ht : 0<t ∧ t<1) (even : s^3=evenValue (p^3) (q^3)) (prod : q=s*t) :
    reading p*(reading t-reading q)=reading q*(reading q-1) := by
  have dn : 2-p^3-q^3≠0 := by linarith only [cube_sub_pos hp,cube_sub_pos hq]
  have e := (eq_div_iff dn).mp even
  have pe : q^3=s^3*t^3 := by rw [prod,mul_pow]
  unfold reading
  field_simp [(cube_sub_pos hp).ne',(cube_sub_pos hq).ne',(cube_sub_pos ht).ne']
  linear_combination -t^3*e-(2-p^3-q^3)*pe

private theorem cells_equal {g : Grid ℤ} (hg : g∈candidates) {i j k l : Fin 3}
    (e : ratio g i j=ratio g k l) : (cells hg i j).d=(cells hg k l).d := by
  change remainder ((ratio g i j).num.natAbs^3+2*(ratio g i j).den^3)=
    remainder ((ratio g k l).num.natAbs^3+2*(ratio g k l).den^3)
  rw [e]

open WholeSquareSixShiftGlobal (spine diagonal mask plane_four good_exists)

theorem plane_third_mark {g : Grid ℤ} (hg : g∈candidates) (plane : Plane (cells hg)) :
    let p := ratio g 2 1
    let q := ratio g 0 1
    (∃ s, (p,q,s)∈sumSurface 0) ∨ (∃ s, (p,q,s)∈sumSurface 1) ∨
      (∃ t, (p,q,t)∈productSurface) ∨ (∃ t, (q,p,t)∈productSurface) := by
  dsimp only
  let r := ratio g 2 2
  let b := ratio g 2 0
  let c := ratio g 0 2
  let t := ratio g 0 0
  let p := ratio g 2 1
  let q := ratio g 0 1
  have pr : p=r*b := (ratio_mul hg 2).symm
  have qr : q=c*t := (ratio_mul hg 0).symm
  have strict (i j : Fin 3) := WholeSquareMixedCubicBand.ratio_range hg i j
  have arms := (WholeSquareSixShiftGlobal.center_arms hg plane).1
  have pS : strictShift p := ⟨(strict 2 1).1,(strict 2 1).2,class_three hg (arms (2,1) (by decide))⟩
  have qS : strictShift q := ⟨(strict 0 1).1,(strict 0 1).2,class_three hg (arms (0,1) (by decide))⟩
  have prange : 0<p ∧ p<1 := ⟨pS.1,pS.2.1⟩
  have qrange : 0<q ∧ q<1 := ⟨qS.1,qS.2.1⟩
  obtain ⟨n,m,_,_,_,rn,rm,side⟩ := plane_pair hg plane
  have sb : (b=c ∧ b^3=evenValue (p^3) (q^3)) ∨
      (r=t ∧ r^3=oddValue (p^3) (q^3)) := by
    rw [←pr] at rn
    rw [←qr] at rm
    rw [rn,rm] at side
    exact side
  obtain ⟨S,Sdef,Sout,table⟩ := plane_four hg plane
  have outside {i j : Fin 3} (h : (i,j)∉S) : shiftThree (ratio g i j) :=
    class_three hg (Sout (i,j) h)
  rcases sb with ⟨tie,eq⟩|⟨tie,eq⟩
  · have pq : p=b*r := pr.trans (mul_comm _ _)
    have qq : q=b*t := qr.trans (by rw [tie])
    have rt : r≠t := by
      intro h
      have e : p=q := by rw [pq,qq,h]
      rw [←e] at eq
      exact even_off_diagonal prange eq
    rcases table with S0|S1|D0|D2
    · have h : (2,0)∉S := by rw [S0]; decide
      exact Or.inl ⟨b,pS,qS,⟨(strict 2 0).1,(strict 2 0).2,outside h⟩,
        by simpa only [sub_zero] using even_sum_reading prange qrange (strict 2 0) eq⟩
    · have hR : (2,2)∉S := by rw [S1]; decide
      have hT : (0,0)∉S := by rw [S1]; decide
      exact (no_class_three_scaling (strict 2 2) (strict 0 0) (strict 2 0) rt
        (outside hR) (outside hT) (pq ▸ pS.2.2) (qq ▸ qS.2.2)).elim
    · have h : (0,0)∉S := by rw [D0]; decide
      exact Or.inr (Or.inr (Or.inl ⟨t,pS,qS,⟨(strict 0 0).1,(strict 0 0).2,outside h⟩,
        even_product_reading prange qrange (strict 0 0) eq qq⟩))
    · have h : (2,2)∉S := by rw [D2]; decide
      have swap : b^3=evenValue (q^3) (p^3) := by
        rw [eq,evenValue,evenValue,mul_comm (p^3) (q^3),
          show (2:ℚ)-p^3-q^3=2-q^3-p^3 by ring]
      exact Or.inr (Or.inr (Or.inr ⟨r,qS,pS,⟨(strict 2 2).1,(strict 2 2).2,outside h⟩,
        even_product_reading qrange prange (strict 2 2) swap pq⟩))
  · have qq : q=r*c := qr.trans (by rw [tie,mul_comm])
    have bc : b≠c := by
      intro h
      have e : p=q := by rw [pr,qq,h]
      rw [←e] at eq
      exact odd_off_diagonal prange eq
    rcases table with S0|S1|D0|D2
    · have hB : (2,0)∉S := by rw [S0]; decide
      have hC : (0,2)∉S := by rw [S0]; decide
      exact (no_class_three_scaling (strict 2 0) (strict 0 2) (strict 2 2) bc
        (outside hB) (outside hC) (pr ▸ pS.2.2) (qq ▸ qS.2.2)).elim
    · have h : (2,2)∉S := by rw [S1]; decide
      exact Or.inr (Or.inl ⟨r,pS,qS,⟨(strict 2 2).1,(strict 2 2).2,outside h⟩,
        odd_sum_reading prange qrange (strict 2 2) eq⟩)
    · obtain ⟨ℓ,prime,good,nz⟩ := good_exists hg
      have side : (2,2)∈mask hg ℓ ↔ (0,0)∈mask hg ℓ := by simp [mask,cells_equal hg tie]
      rw [Sdef ℓ prime good nz,D0] at side
      exact ((by decide : ¬((2,2)∈diagonal 0 ↔ (0,0)∈diagonal 0)) side).elim
    · obtain ⟨ℓ,prime,good,nz⟩ := good_exists hg
      have side : (2,2)∈mask hg ℓ ↔ (0,0)∈mask hg ℓ := by simp [mask,cells_equal hg tie]
      rw [Sdef ℓ prime good nz,D2] at side
      exact ((by decide : ¬((2,2)∈diagonal 2 ↔ (0,0)∈diagonal 2)) side).elim

/-- The three rational-point finiteness inputs are on fixed surfaces.
The two curve inputs are exactly those of the two-rectangle theorem. -/
theorem finite_plane
    (sum0 : (sumSurface 0).Finite) (sum1 : (sumSurface 1).Finite)
    (product : productSurface.Finite)
    (curves : WholeSquareCanonicalFibres.FibreFinite)
    (shifts : WholeSquareProjectiveUniform.ShiftFiniteness) :
    {g ∈ candidates | ∃ hg : g∈candidates, Plane (cells hg)}.Finite := by
  let L := sumSurface 0 ∪ sumSurface 1 ∪ productSurface
  have fL : L.Finite := (sum0.union sum1).union product
  let T : Set ℚ := Prod.fst '' L ∪ (fun p : ℚ×ℚ×ℚ => p.2.1) '' L
  have fT : T.Finite := (fL.image _).union (fL.image _)
  apply (WholeSquareTwoRectangleLines.finite_two_distinct curves shifts fT).subset
  rintro g ⟨hg,hg',plane⟩
  have pair {x : ℚ×ℚ×ℚ} (h : x∈L) : x.1∈T ∧ x.2.1∈T :=
    ⟨Or.inl ⟨x,h,rfl⟩,Or.inr ⟨x,h,rfl⟩⟩
  have mark : ratio g 2 1∈T ∧ ratio g 0 1∈T := by
    rcases plane_third_mark hg' plane with ⟨s,h⟩|⟨s,h⟩|⟨s,h⟩|⟨s,h⟩
    · exact pair (Or.inl (Or.inl h))
    · exact pair (Or.inl (Or.inr h))
    · exact pair (Or.inr h)
    · exact (pair (Or.inr h)).symm
  exact ⟨hg,(2,1),(0,1),by decide,WholeSquareMixedCubicBand.rectangle_hit hg mark.1,
    WholeSquareMixedCubicBand.rectangle_hit hg mark.2⟩

/-- The arithmetic above uses the same smooth-sextic finiteness input in
both places. The three fixed-surface inputs are proved in the accompanying note. -/
theorem finite_plane_of_sextics
    (sum0 : (sumSurface 0).Finite) (sum1 : (sumSurface 1).Finite)
    (product : productSurface.Finite)
    (faltings : WholeSquareShiftFinitenessBridge.SmoothSexticFiniteness) :
    {g ∈ candidates | ∃ hg : g∈candidates, Plane (cells hg)}.Finite :=
  finite_plane sum0 sum1 product
    (WholeSquareScoreSexticLift.rectangle_finite faltings)
    (WholeSquareShiftFinitenessBridge.shift_finiteness faltings)

/-- The reflected pole contributes a residue line independent over ℚ. -/
theorem residue_independent {k : ℂ} (root : k^2-k+1=0) {a b : ℚ}
    (balance : (a:ℂ)+(b:ℂ)*k=0) : a=0 ∧ b=0 := by
  have imag : k.im≠0 := by
    intro z
    have e := congrArg Complex.re root
    simp only [pow_two,Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.one_re,
      Complex.zero_re,z,mul_zero,sub_zero] at e
    nlinarith only [e,sq_nonneg (k.re-1/2)]
  have e := congrArg Complex.im balance
  simp [Complex.mul_im] at e
  have bz : b=0 := e.resolve_right imag
  refine ⟨?_,bz⟩
  rw [bz,Rat.cast_zero,zero_mul,add_zero] at balance
  exact_mod_cast balance

theorem reflected_double_pole {k : ℂ} (root : k^2-k+1=0) :
    -k≠1 ∧ k-1≠1 ∧ k*(k-1)=-1 := by
  refine ⟨?_,?_,?_⟩
  · intro e
    have h : k= -1 := by linear_combination -e
    rw [h] at root
    norm_num at root
  · intro e
    have h : k=2 := by linear_combination e
    rw [h] at root
    norm_num at root
  · linear_combination root

#print axioms even_chart
#print axioms odd_chart
#print axioms pair_relation
#print axioms one_tie
#print axioms even_off_diagonal
#print axioms odd_off_diagonal
#print axioms grid_pair
#print axioms plane_pair
#print axioms same_gcd
#print axioms gcd_deficits
#print axioms integer_pair_test
#print axioms common_zero
#print axioms noncube_gcd
#print axioms shared_place
#print axioms reading_mod7
#print axioms even_mod13
#print axioms odd_mod13
#print axioms index_mod13
#print axioms even_indices13
#print axioms odd_indices13
#print axioms plane_pair_sieved
#print axioms arm_index_height
#print axioms base_height_lower
#print axioms plane_height
#print axioms no_class_three_scaling
#print axioms even_sum_reading
#print axioms odd_sum_reading
#print axioms even_product_reading
#print axioms plane_third_mark
#print axioms finite_plane
#print axioms finite_plane_of_sextics
#print axioms residue_independent
#print axioms reflected_double_pole

end OMA.SemiMagicCubes.WholeSquareTieEllipticPair
