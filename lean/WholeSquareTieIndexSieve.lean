import WholeSquareTieEllipticPairEffective
import WholeSquareTieReadingProfile

/-! Good reduction of the three indexed equations, including poles, and the
finite-box implication independently of any height cutoff. -/
namespace OMA.SemiMagicCubes.WholeSquareTieIndexSieve

open WholeSquareTieEllipticPairEffective
open WholeSquareSixShiftBands (readValue)
open WholeSquareSixShiftArithmetic (B point Y affine_of_nonzero nonsingular)
open WholeSquareSixShiftClassification (reading)
open WholeSquareSixShiftCanonical (heightLaw)
open ExclusiveDiagonalReduction
open ExclusiveDiagonalMW (curve coords)

def LocalEquation {R : Type*} [CommRing R] (kind : Fin 3)
    (U V W : R × R) : Prop :=
  let (a,b) := U
  let (c,d) := V
  let (w,z) := W
  if kind = 2 then
    (z-w)*(b*d-a*c)*d=(d-c)^2*b*z
  else
    (z-w)*(2*b*d-a*d-b*c-(kind.val:R)*(b-a)*(d-c))=(b-a)*(d-c)*z

def RationalEquation (kind : Fin 3) (U V W : ℚ) : Prop :=
  if kind = 2 then ProductEquation U V W else SumEquation (kind.val:ℚ) U V W

def eligible (bound : ℤ) (n : ℤ) : Prop :=
  -bound ≤ n ∧ n ≤ bound ∧ n % 3 = 1 ∧ n ≠ 1

def pointReading {p : ℕ} [Fact p.Prime] :
    (curve (9:ZMod p)).toAffine.Point → ZMod p × ZMod p
  | .zero => (1,0)
  | .some _ y _ => ((y-3)/3,1)

noncomputable def localReading {p : ℕ} [Fact p.Prime] (away : ¬p∣6) (n : ℤ) :
    ZMod p × ZMod p :=
  pointReading (redHom (WholeSquareSixShiftReduction.good away) (n • B))

def readCoords {p : ℕ} [Fact p.Prime] (P : Option (ℕ × ℕ)) : ZMod p × ZMod p :=
  match P with
  | none => (1,0)
  | some (_,y) => (((y:ZMod p)-3)/3,1)

theorem localReading_eq_coords {p : ℕ} [Fact p.Prime] (away : ¬p∣6) (n : ℤ) :
    localReading away n =
      readCoords (coords (redHom (WholeSquareSixShiftReduction.good away) (n • B))) := by
  unfold localReading
  cases redHom (WholeSquareSixShiftReduction.good away) (n • B) with
  | zero => rfl
  | some x y h => simp [pointReading,coords,readCoords]

theorem local_affine {R : Type*} [CommRing R] (kind : Fin 3) (u v w : R) :
    LocalEquation kind (u,1) (v,1) (w,1) ↔
      if kind=2 then ProductEquation u v w else SumEquation (kind.val:R) u v w := by
  simp [LocalEquation,ProductEquation,SumEquation]

theorem linear_retrieval {F : Type*} [Field F] [DecidableEq F] (C D W : F) :
    C*(1-W)=D ↔ if C=0 then D=0 else W=1-D/C := by
  by_cases h : C=0
  · simp [h,eq_comm]
  · rw [if_neg h,mul_comm,←eq_div_iff h]
    constructor <;> intro e <;> linear_combination -e

theorem sum_local_swap {R : Type*} [CommRing R] {kind : Fin 3} (k : kind≠2)
    {U V W : R × R} : LocalEquation kind U V W ↔ LocalEquation kind V U W := by
  rcases U with ⟨a,b⟩
  rcases V with ⟨c,d⟩
  rcases W with ⟨w,z⟩
  simp only [LocalEquation,k,if_false]
  constructor <;> intro e <;> linear_combination e

theorem localEquation_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (kind : Fin 3) {U V W : R × R} (h : LocalEquation kind U V W) :
    LocalEquation kind (f U.1,f U.2) (f V.1,f V.2) (f W.1,f W.2) := by
  rcases U with ⟨a,b⟩
  rcases V with ⟨c,d⟩
  rcases W with ⟨w,z⟩
  by_cases k : kind=2
  all_goals
    simp only [LocalEquation,k,if_true,if_false] at h ⊢
    simpa only [map_mul,map_add,map_sub,map_pow,map_ofNat,map_natCast] using congrArg f h

theorem localEquation_clear (kind : Fin 3) {U V W a b c d w z : ℚ}
    (hU : a=U*b) (hV : c=V*d) (hW : w=W*z)
    (e : RationalEquation kind U V W) : LocalEquation kind (a,b) (c,d) (w,z) := by
  rw [hU,hV,hW]
  by_cases k : kind=2
  · simp only [RationalEquation,LocalEquation,k,if_true,ProductEquation] at e ⊢
    linear_combination (b*d^2*z)*e
  · simp only [RationalEquation,LocalEquation,k,if_false,SumEquation] at e ⊢
    linear_combination (b*d*z)*e

private def integralRing (p : ℕ) [Fact p.Prime] : Subring ℚ where
  carrier := {x | Intg p x}
  mul_mem' := intg_mul
  one_mem' := intg_one
  add_mem' := intg_add
  zero_mem' := intg_zero
  neg_mem' := intg_neg

private def reduce (p : ℕ) [Fact p.Prime] : integralRing p →+* ZMod p where
  toFun x := (x.val:ZMod p)
  map_one' := Rat.cast_one
  map_zero' := Rat.cast_zero
  map_add' x y := cast_add x.property y.property
  map_mul' x y := cast_mul x.property y.property

private theorem inverse_chart {p : ℕ} [Fact p.Prime] {U : ℚ} (h : ¬Intg p U) :
    U≠0 ∧ Intg p (1/U) ∧ ((1/U:ℚ):ZMod p)=0 := by
  have nz : U≠0 := by rintro rfl; exact h intg_zero
  have v : padicValRat p U < 0 := lt_of_not_ge (fun e => h (intg_of_val e))
  have w : 0 < padicValRat p (1/U) := by
    rw [padicValRat.div one_ne_zero nz, padicValRat.one, zero_sub]
    exact neg_pos.mpr v
  exact ⟨nz,zero_of_val w⟩

/-- In the nonintegral case, use the reciprocal chart before reduction.
The reduced pair is therefore (1,0), including when a rational ordinate has
a denominator divisible by the chosen good prime. -/
theorem localReading_lift {p : ℕ} [Fact p.Prime] (away : ¬p∣6) {n : ℤ}
    (nz : n≠0) :
    ∃ a b : ℚ, Intg p a ∧ Intg p b ∧ a=readValue n*b ∧
      localReading away n=((a:ZMod p),(b:ZMod p)) := by
  let g := WholeSquareSixShiftReduction.good (p:=p) away
  obtain ⟨x,y,e,h⟩ :=
    affine_of_nonzero (WholeSquareSixShiftReduction.orbit_regular nz).1
  have U : readValue n=(y-3)/3 := by
    rw [reading heightLaw n nz,h]
    rfl
  have ix_iy (hy : Intg p y) : Intg p x := by
    have x3 : Intg p (x^3) := by
      rw [show x^3=y^2-9 by linarith only [e]]
      exact intg_sub (intg_pow hy 2) (intg_ofNat 9)
    rw [Intg,Rat.den_pow,Nat.cast_pow] at x3
    exact fun d => x3 (by simp [d])
  change ∃ a b : ℚ, Intg p a ∧ Intg p b ∧ a=readValue n*b ∧
    pointReading (redHom g (n • B))=((a:ZMod p),(b:ZMod p))
  rw [h]
  change ∃ a b : ℚ, Intg p a ∧ Intg p b ∧ a=readValue n*b ∧
    pointReading (redP g (.some x y (nonsingular e)))=((a:ZMod p),(b:ZMod p))
  by_cases hx : Intg p x
  · have hy := intg_y g hx e
    have ⟨hU,rU⟩ := intg_div (intg_sub hy (intg_ofNat 3)) (intg_ofNat 3)
      (by simpa using g.three : ((3:ℚ):ZMod p)≠0)
    refine ⟨readValue n,1,U ▸ hU,intg_one,by simp,?_⟩
    rw [U,redP_some_int g _ hx,rU,cast_sub hy (intg_ofNat 3)]
    simp [pointReading]
  · have hn : ¬Intg p (readValue n) := by
      intro hi
      apply hx
      apply ix_iy
      have yEq : y=3*(readValue n)+3 := by rw [U]; ring
      rw [yEq]
      exact intg_add (intg_mul (intg_ofNat 3) hi) (intg_ofNat 3)
    obtain ⟨un,bi,br⟩ := inverse_chart hn
    refine ⟨1,1/readValue n,intg_one,bi,?_,?_⟩
    · field_simp [un]
    · rw [redP_some_inf g _ hx,br]
      simp [pointReading]

private theorem localEquation_reduce {p : ℕ} [Fact p.Prime] (kind : Fin 3)
    {a b c d w z : ℚ} (ia : Intg p a) (ib : Intg p b) (ic : Intg p c)
    (id : Intg p d) (iw : Intg p w) (iz : Intg p z)
    (e : LocalEquation kind (a,b) (c,d) (w,z)) :
    LocalEquation kind ((a:ZMod p),(b:ZMod p)) ((c:ZMod p),(d:ZMod p))
      ((w:ZMod p),(z:ZMod p)) := by
  let A : integralRing p := ⟨a,ia⟩
  let B' : integralRing p := ⟨b,ib⟩
  let C : integralRing p := ⟨c,ic⟩
  let D : integralRing p := ⟨d,id⟩
  let W : integralRing p := ⟨w,iw⟩
  let Z : integralRing p := ⟨z,iz⟩
  have eq : LocalEquation kind (A,B') (C,D) (W,Z) := by
    by_cases k : kind=2
    all_goals
      simp only [LocalEquation,k,if_true,if_false] at e ⊢
      apply Subtype.ext
      exact e
  exact localEquation_map (reduce p) kind eq

theorem transfers {p : ℕ} [Fact p.Prime] (away : ¬p∣6) (kind : Fin 3)
    {n m l : ℤ} (nn : n≠0) (mn : m≠0) (ln : l≠0)
    (h : RationalEquation kind (readValue n) (readValue m) (readValue l)) :
    LocalEquation kind (localReading away n) (localReading away m) (localReading away l) := by
  obtain ⟨a,b,ia,ib,au,ru⟩ := localReading_lift away nn
  obtain ⟨c,d,ic,id,cv,rv⟩ := localReading_lift away mn
  obtain ⟨w,z,iw,iz,ww,rw⟩ := localReading_lift away ln
  rw [ru,rv,rw]
  exact localEquation_reduce kind ia ib ic id iw iz (localEquation_clear kind au cv ww h)

theorem localReading_of_integral {p : ℕ} [Fact p.Prime] (away : ¬p∣6) {n : ℤ}
    (nz : n≠0) (hU : Intg p (readValue n)) :
    localReading away n=((readValue n:ZMod p),1) := by
  obtain ⟨a,b,ia,ib,au,ru⟩ := localReading_lift away nz
  have ca : (a:ZMod p)=(readValue n:ZMod p)*(b:ZMod p) := by rw [au,cast_mul hU ib]
  unfold localReading at ru ⊢
  cases rr : redHom (WholeSquareSixShiftReduction.good away) (n • B) with
  | zero =>
    rw [rr] at ru
    change (1,0)=((a:ZMod p),(b:ZMod p)) at ru
    have fa : (1:ZMod p)=(a:ZMod p) := congrArg Prod.fst ru
    have fb : (0:ZMod p)=(b:ZMod p) := congrArg Prod.snd ru
    rw [←fa,←fb] at ca
    simp at ca
  | some x y h =>
    rw [rr] at ru
    change ((y-3)/3,1)=((a:ZMod p),(b:ZMod p)) at ru
    change ((y-3)/3,1)=((readValue n:ZMod p),1)
    have fa : (y-3)/3=(a:ZMod p) := congrArg Prod.fst ru
    have fb : 1=(b:ZMod p) := congrArg Prod.snd ru
    rw [fa,ca,←fb,mul_one]

theorem classThree_localReading {p : ℕ} [Fact p.Prime] (away : ¬p∣6)
    (anis : ∀ a b : ZMod p, a^3=3*b^3 → a=0 ∧ b=0)
    {n : ℤ} {r : ℚ} (nz : n≠0) (rd : readValue n=r^3)
    (h : WholeSquareParityRectangleShift.shiftThree r) :
    ∃ u : ZMod p, localReading away n=(u^3,1) := by
  obtain ⟨s,e⟩ := h
  obtain ⟨ir,_⟩ := WholeSquareSixShiftResidues.integral_shift e anis
  refine ⟨(r:ZMod p),?_⟩
  rw [localReading_of_integral away nz (rd ▸ intg_pow ir 3),rd,cast_pow ir]

theorem reading_period {p t : ℕ} [Fact p.Prime] (away : ¬p∣6) (ht : 0<t)
    (ann : t • redHom (WholeSquareSixShiftReduction.good away) B=0) (n : ℤ) :
    localReading away n=localReading away (n%t) := by
  have r := ExclusiveDiagonalMW.zsmul_emod ht ann n
  have h := ExclusiveDiagonalMW.zsmul_emod ht ann (n%(t:ℤ))
  unfold localReading
  rw [map_zsmul,map_zsmul,r,h,Int.emod_emod]

/-- The computational table may use any positive annihilating period. -/
theorem localReading_of_mulN {p t : ℕ} [Fact p.Prime] (away : ¬p∣6) (ht : 0<t)
    (ann : ExclusiveDiagonalMW.mulN p (some ((3:ZMod p).val,(6:ZMod p).val)) t=none)
    (n : ℤ) :
    localReading away n =
      readCoords (ExclusiveDiagonalMW.mulN p (some ((3:ZMod p).val,(6:ZMod p).val))
        (n%(t:ℤ)).toNat) := by
  let g := WholeSquareSixShiftReduction.good (p:=p) away
  have p2 : p≠2 := by rintro rfl; exact away (by decide)
  have rb : coords (redHom g B) = some ((3:ZMod p).val,(6:ZMod p).val) := by
    change coords (redP g (.some 3 6 (nonsingular (by norm_num))))=_
    rw [redP_some_int g _ (intg_ofNat 3)]
    simp [coords]
  have an := ExclusiveDiagonalMW.eq_zero_of_coords
    ((ExclusiveDiagonalMW.coords_nsmul p2 rb t).trans ann)
  rw [localReading_eq_coords]
  change readCoords (coords (redHom g (n • B)))=_
  rw [map_zsmul,ExclusiveDiagonalMW.zsmul_emod ht an n,
    ExclusiveDiagonalMW.coords_nsmul p2 rb]

open WholeSquareTieEllipticPair (evenValue oddValue)
open WholeSquareTieReadingProfile (band profile fromReadings)

/-- In the product chart the fourth cube is `(v/w)^3`. In either sum
chart it is `w^3`. Thus all profiles are already tested by the three cubes. -/
theorem fourth_cube (kind : Fin 3) {u v w : ℚ}
    (hu : 0<u ∧ u<1) (hv : 0<v ∧ v<1) (hw : 0<w)
    (e : RationalEquation kind (u^3) (v^3) (w^3)) :
    ∃ s : ℚ, s≠0 ∧ s^3=if kind=1 then oddValue (u^3) (v^3) else evenValue (u^3) (v^3) := by
  have up : u^3<1 := pow_lt_one₀ hu.1.le hu.2 (by decide)
  have vp : v^3<1 := pow_lt_one₀ hv.1.le hv.2 (by decide)
  have dd : 2-u^3-v^3≠0 := by linarith
  have db : 1-u^3*v^3≠0 := by
    have h := mul_lt_mul_of_pos_right up (pow_pos hv.1 3)
    linarith only [h,vp]
  fin_cases kind
  · change SumEquation 0 (u^3) (v^3) (w^3) at e
    change ∃ s : ℚ, s≠0 ∧ s^3=evenValue (u^3) (v^3)
    refine ⟨w,hw.ne',?_⟩
    rw [evenValue,eq_div_iff dd]
    unfold SumEquation at e
    linear_combination -e
  · change SumEquation 1 (u^3) (v^3) (w^3) at e
    change ∃ s : ℚ, s≠0 ∧ s^3=oddValue (u^3) (v^3)
    refine ⟨w,hw.ne',?_⟩
    rw [oddValue,eq_div_iff db]
    unfold SumEquation at e
    linear_combination -e
  · change ProductEquation (u^3) (v^3) (w^3) at e
    change ∃ s : ℚ, s≠0 ∧ s^3=evenValue (u^3) (v^3)
    refine ⟨v/w,div_ne_zero hv.1.ne' hw.ne',?_⟩
    rw [div_pow,evenValue,div_eq_div_iff (pow_ne_zero 3 hw.ne') dd]
    unfold ProductEquation at e
    linear_combination e

theorem profile_cubes (kind : Fin 3) {u v w : ℚ}
    (hu : 0<u ∧ u<1) (hv : 0<v ∧ v<1) (hw : 0<w)
    (e : RationalEquation kind (u^3) (v^3) (w^3)) (i j : Fin 3) :
    ∃ x : ℚ, x^3=fromReadings (decide (kind≠1)) (u^3) (v^3) i j := by
  obtain ⟨s,_,hs⟩ := fourth_cube kind hu hv hw e
  have power (r b c t : ℚ) :
      (profile r b c t i j)^3=profile (r^3) (b^3) (c^3) (t^3) i j := by
    fin_cases i <;> fin_cases j <;> simp [profile,band,mul_pow]
  by_cases k : kind=1
  · simp only [k,if_true] at hs
    use profile s (u/s) (v/s) s i j
    simp only [fromReadings,k,ne_eq,not_true_eq_false,decide_false,Bool.false_eq_true,if_false]
    rw [←hs,power,div_pow,div_pow]
  · simp only [k,if_false] at hs
    use profile (u/s) s s (v/s) i j
    have kt : decide (kind≠1)=true := decide_eq_true_eq.mpr k
    simp only [fromReadings,kt,if_true]
    rw [←hs,power,div_pow,div_pow]

theorem no_rational_of_empty_two_prime_box {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (pa : ¬p∣6) (qa : ¬q∣6)
    (empty : ∀ (kind : Fin 3) (n m l : ℤ),
      eligible 19100 n → eligible 19100 m → eligible 19100 l → n≠m →
      LocalEquation kind (localReading pa n) (localReading pa m) (localReading pa l) →
      ¬LocalEquation kind (localReading qa n) (localReading qa m) (localReading qa l))
    (kind : Fin 3) {n m l : ℤ} (hn : eligible 19100 n) (hm : eligible 19100 m)
    (hl : eligible 19100 l) (ne : n≠m) :
    ¬RationalEquation kind (readValue n) (readValue m) (readValue l) := by
  have nz {t : ℤ} (ht : eligible 19100 t) : t≠0 := by have h := ht.2.2.1; omega
  intro h
  exact empty kind n m l hn hm hl ne (transfers pa kind (nz hn) (nz hm) (nz hl) h)
    (transfers qa kind (nz hn) (nz hm) (nz hl) h)

end OMA.SemiMagicCubes.WholeSquareTieIndexSieve

open OMA.SemiMagicCubes.WholeSquareTieIndexSieve
#print axioms localReading_eq_coords
#print axioms local_affine
#print axioms linear_retrieval
#print axioms sum_local_swap
#print axioms localEquation_map
#print axioms localEquation_clear
#print axioms localReading_lift
#print axioms transfers
#print axioms localReading_of_integral
#print axioms classThree_localReading
#print axioms reading_period
#print axioms localReading_of_mulN
#print axioms fourth_cube
#print axioms profile_cubes
#print axioms no_rational_of_empty_two_prime_box
