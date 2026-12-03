import WholeSquareQuarticNumerator
import WholeSquareConnectedDenominators
import WholeSquareCofactorPivotLocal
import WholeSquarePivotDenominatorBalance

/-! The exact part of the quartic numerator charged to physical denominators. -/
namespace OMA.SemiMagicCubes.WholeSquareQuarticReadingDenominators

open ResearchClaims
open WholeSquareCofactorPivotLocal (squareDefect)
open WholeSquareNineCornerCharts (left right)
open WholeSquareGapRemainder (remainder)

abbrev Cell := WholeSquareConnectedDenominators.Cell

def rootPower (g : Grid ℤ) (t a : Cell) (k : ℕ) : ℚ :=
  Rat.divInt (g a.1 a.2 ^ k) (g t.1 t.2 ^ k)

def frameDen (g : Grid ℤ) (t : Cell) (k : ℕ) : ℕ :=
  Finset.univ.lcm (fun a : Cell => (rootPower g t a k).den)

theorem root_power_depth {g : Grid ℤ} (hg : SortedRootGrid g) (p : ℕ) [Fact p.Prime]
    (t a : Cell) (k : ℕ) :
    padicValNat p (rootPower g t a k).den =
      k * (padicValInt p (g t.1 t.2) - padicValInt p (g a.1 a.2)) := by
  rw [rootPower, WholeSquarePivotDenominatorBalance.depth
    (pow_ne_zero _ (hg.2.1 a.1 a.2).ne') (pow_ne_zero _ (hg.2.1 t.1 t.2).ne'),
    WholeSquareBlackboard.padicValInt_pow (hg.2.1 t.1 t.2).ne',
    WholeSquareBlackboard.padicValInt_pow (hg.2.1 a.1 a.2).ne', Nat.mul_sub_left_distrib]

/-- In a primitive frame all normalized powers together use the full pivot power. -/
theorem frame_den {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    (t : Cell) (k : ℕ) : (frameDen g t k : ℤ) = g t.1 t.2 ^ k := by
  let f (a : Cell) := (rootPower g t a k).den
  let D := frameDen g t k
  let z := g t.1 t.2
  have zp : 0 < z := hg.2.1 ..
  have hd : D ∣ z.natAbs ^ k := by
    apply Finset.lcm_dvd
    intro a _
    simpa [f, rootPower] using Int.ofNat_dvd_left.mp (Rat.den_dvd (g a.1 a.2^k) (z^k))
  have dp : 0 < D := Nat.pos_of_dvd_of_pos hd (pow_pos (Int.natAbs_pos.mpr zp.ne') _)
  have hD (a : Cell) : f a ∣ D := Finset.dvd_lcm (Finset.mem_univ _)
  let u := z.natAbs ^ k / D
  have factor : u * D = z.natAbs ^ k := Nat.div_mul_cancel hd
  have one : u = 1 := by
    by_contra hn
    obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd hn
    have pu : (p:ℤ) ∣ (u:ℤ) := by exact_mod_cast pd
    apply prim p hp
    intro i j
    let a : Cell := (i,j)
    let q := rootPower g t a k
    obtain ⟨m,hm⟩ := hD a
    have eq : ((D:ℕ):ℤ)*u = z^k := by
      have e := congrArg (fun x : ℕ => (x:ℤ)) factor
      push_cast at e
      rw [abs_of_pos zp] at e
      linarith only [e]
    have eq' : (q.den : ℤ) * (m:ℤ) * u = z^k := by
      rw [hm] at eq
      exact_mod_cast eq
    have qeq : (q:ℚ) * (z^k : ℤ) = (g i j^k:ℤ) := by
      change Rat.divInt (g i j^k) (z^k) * _ = _
      rw [Rat.divInt_eq_div, div_mul_cancel₀ _ (by exact_mod_cast pow_ne_zero k zp.ne')]
    have num : g i j^k = q.num * m * u := by
      apply Int.cast_injective (α := ℚ)
      rw [←qeq, ←eq']
      push_cast
      rw [←mul_assoc, ←mul_assoc, Rat.mul_den_eq_num]
    cases k with
    | zero =>
      have uf : u * D = 1 := by simpa only [pow_zero] using factor
      exact (hn (Nat.dvd_one.mp ⟨D,uf.symm⟩)).elim
    | succ k =>
      apply (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow (n := k+1)
      rw [num]
      exact dvd_mul_of_dvd_right pu _
  rw [one, one_mul] at factor
  change (D:ℤ) = z^k
  rw [factor, Nat.cast_pow, Int.natAbs_of_nonneg zp.le]

def mixed (g : Grid ℤ) (t : Cell) : ℚ :=
  Rat.divInt (squareDefect g (left t.1) (right t.1) (left t.2) (right t.2))
    (g t.1 t.2 ^ 2)

/-- The four individual square readings of the complementary block. -/
def marked (g : Grid ℤ) (t a : Cell) : ℚ :=
  Rat.divInt (g a.1 t.2 ^ 2 + g t.1 a.2 ^ 2 - g t.1 t.2 ^ 2 - g a.1 a.2 ^ 2)
    (g t.1 t.2 ^ 2)

theorem mixed_den_dvd (g : Grid ℤ) (t : Cell) : ((mixed g t).den : ℤ) ∣ g t.1 t.2 ^ 2 :=
  Rat.den_dvd _ _

theorem marked_den_dvd (g : Grid ℤ) (t a : Cell) : ((marked g t a).den : ℤ) ∣ g t.1 t.2 ^ 2 :=
  Rat.den_dvd _ _

theorem mixed_den_gcd {g : Grid ℤ} (prim : PrimitiveRoots.Primitive g) :
    Finset.univ.gcd (fun t : Cell => (mixed g t).den) = 1 := by
  by_contra h
  obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd h
  apply prim p hp
  intro i j
  have d : p ∣ (mixed g (i,j)).den := pd.trans (Finset.gcd_dvd (Finset.mem_univ _))
  have d' : (p:ℤ) ∣ ((mixed g (i,j)).den:ℤ) := by exact_mod_cast d
  exact (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow (d'.trans (mixed_den_dvd g (i,j)))

theorem denominator_blind {g : Grid ℤ} {p : ℕ} (hp : p.Prime)
    (units : ∀ i j, ¬ (p:ℤ) ∣ g i j) :
    (∀ t, ¬ p ∣ (mixed g t).den) ∧ (∀ t a, ¬ p ∣ (marked g t a).den) ∧
      (∀ i j, ¬ p ∣ (WholeSquarePivotDenominatorBalance.parameter
        (fun r c => g r c ^ 3) i j).den) := by
  have prime := Nat.prime_iff_prime_int.mp hp
  have exclude {d : ℕ} {a : ℤ} (div : (d:ℤ) ∣ a) (un : ¬ (p:ℤ) ∣ a) : ¬ p ∣ d :=
    fun h => un ((Int.ofNat_dvd_left.mpr h).trans div)
  have unpow (i j : Fin 3) (k : ℕ) : ¬ (p:ℤ) ∣ g i j^k :=
    fun h => units i j (prime.dvd_of_dvd_pow h)
  refine ⟨fun t => exclude (mixed_den_dvd g t) (unpow t.1 t.2 2), fun t a =>
    exclude (marked_den_dvd g t a) (unpow t.1 t.2 2), ?_⟩
  intro i j
  apply exclude (Rat.den_dvd _ _)
  simp only [WholeSquarePivotDenominatorBalance.arms, prime.dvd_mul.not, not_or]
  exact ⟨⟨unpow i (j+1) 3,unpow i (j+2) 3⟩,unpow (i+1) j 3,unpow (i+2) j 3⟩

abbrev splitNumerator (g : Grid ℤ) := WholeSquareQuarticNumerator.numerator g (3^18)

/-- Even the entire sixth power of the pivot leaves a height-dependent factor. -/
theorem residual_floor {g : Grid ℤ} (hg : SortedRootGrid g) (t : Cell) :
    16 * (g 2 2)^2 < 3^18 * remainder (splitNumerator g) (g t.1 t.2 ^ 6) := by
  let Z := g 2 2
  let N := splitNumerator g
  let d := g t.1 t.2 ^ 6
  let R := remainder N d
  let G : ℤ := Int.gcd N d
  have zp : 0 < Z := hg.2.1 ..
  have dp : 0 < d := pow_pos (hg.2.1 ..) _
  have fact : R*G=N := Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)
  have h := WholeSquareQuarticNumerator.numerator_floor hg (by decide : (0:ℤ)<3^18)
  change (4*Z^4)^2 < 3^18*N at h
  have np : 0 < N := by by_contra! e; nlinarith only [h, e, sq_nonneg (4*Z^4)]
  have rp : 0 ≤ R := (pos_of_mul_pos_left (fact.symm ▸ np : 0 < R*G)
    (by dsimp [G]; positivity)).le
  have le : G ≤ Z^6 :=
    (Int.le_of_dvd dp (Int.gcd_dvd_right _ _)).trans (pow_le_pow_left₀ (hg.2.1 ..).le
      (((hg.2.2.1 t.1).monotone (Fin.le_last _)).trans
        ((hg.2.2.2.1 2).monotone (Fin.le_last _))) _)
  apply lt_of_mul_lt_mul_right (a := Z^6) _ (pow_nonneg zp.le _)
  calc
    _ = (4*Z^4)^2 := by ring
    _ < 3^18*N := h
    _ = 3^18*(R*G) := by rw [fact]
    _ ≤ 3^18*(R*Z^6) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left le rp) (by decide)
    _ = _ := by ring

/-- Subtract exactly the depth of a physical denominator from the numerator. -/
theorem residual_depth {p : ℕ} [Fact p.Prime] {N D : ℤ} (hn : 0 < N) (hd : D ≠ 0) :
    padicValInt p (remainder N D) = padicValInt p N - padicValInt p D := by
  have e : remainder N D = ((Rat.divInt D N).den : ℤ) := by
    rw [Rat.den_divInt, if_neg hn.ne', Int.natCast_ediv, Int.natAbs_of_nonneg hn.le]
    rfl
  rw [e, padicValInt, Int.natAbs_natCast, WholeSquarePivotDenominatorBalance.depth hd hn.ne']

private theorem diagonal_phase {F : Type*} [Field F] {a b c d : F}
    (hb : b^3=a^3) (hc : c^3=a^3) (hd : d^3=a^3)
    (ab : a≠b) (ac : a≠c) (bd : b≠d) (cd : c≠d) : a=d ∨ b=c := by
  by_contra! h
  have quad {x : F} (en : a≠x) (eq : x^3=a^3) : a^2+a*x+x^2=0 := by
    have f : (a-x)*(a^2+a*x+x^2)=0 := by linear_combination -eq
    exact (mul_eq_zero.mp f).resolve_left (sub_ne_zero.mpr en)
  have qb := quad ab hb
  have qc := quad ac hc
  have qd := quad h.1 hd
  have f : (b-c)*(a+b+c)=0 := by linear_combination qb-qc
  have e : (b-d)*(a+b+d)=0 := by linear_combination qb-qd
  have fc := (mul_eq_zero.mp f).resolve_left (sub_ne_zero.mpr h.2)
  have fd := (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr bd)
  exact cd (by linear_combination fc-fd)

/-- At a tame unit prime with four unit steps, the depth shared by the
perpendicular cube gaps is carried by one of the two ordinary diagonals. -/
theorem crossed_depth {p s : ℕ} [hp : Fact p.Prime] (hs : 0 < s) (h3 : p ≠ 3)
    {a b c d : ℤ} (add : a^3+d^3=b^3+c^3)
    (au : ¬ (p:ℤ) ∣ a) (bu : ¬ (p:ℤ) ∣ b)
    (ab : ¬ (p:ℤ) ∣ a-b) (ac : ¬ (p:ℤ) ∣ a-c)
    (bd : ¬ (p:ℤ) ∣ b-d) (cd : ¬ (p:ℤ) ∣ c-d)
    (H : (p:ℤ)^s ∣ b^3-a^3) (V : (p:ℤ)^s ∣ c^3-a^3) :
    (p:ℤ)^s ∣ a-d ∨ (p:ℤ)^s ∣ b-c := by
  have cast_ne {x y : ℤ} (u : ¬ (p:ℤ) ∣ x-y) : (x:ZMod p) ≠ (y:ZMod p) := by
    intro e
    apply u
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [Int.cast_sub,e,sub_self]
  have cube_eq {x y : ℤ} (D : (p:ℤ)^s ∣ x^3-y^3) : (x:ZMod p)^3=(y:ZMod p)^3 := by
    have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ((dvd_pow_self _ hs.ne').trans D)
    simpa only [Int.cast_sub,Int.cast_pow,sub_eq_zero] using e
  have D : (p:ℤ)^s ∣ d^3-a^3 := by
    rw [show d^3-a^3=(b^3-a^3)+(c^3-a^3) by linear_combination add]
    exact dvd_add H V
  have prime := Nat.prime_iff_prime_int.mp hp.out
  have three : (3:ZMod p)≠0 := by
    intro z
    exact h3 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three).mp (by
      exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd (3:ℤ) p).mp (by exact_mod_cast z)))
  have lift {x y : ℤ} (u : ¬ (p:ℤ) ∣ x) (eq : (x:ZMod p)=(y:ZMod p))
      (gap : (p:ℤ)^s ∣ x^3-y^3) : (p:ℤ)^s ∣ x-y := by
    have xu : (x:ZMod p)≠0 := fun h => u ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
    have unit : ¬ (p:ℤ) ∣ x^2+x*y+y^2 := by
      intro div
      have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr div
      push_cast at e
      rw [←eq,show (x:ZMod p)^2+x*x+x^2=3*(x:ZMod p)^2 by ring] at e
      exact (mul_ne_zero three (pow_ne_zero _ xu)) e
    have fact : x^3-y^3=(x-y)*(x^2+x*y+y^2) := by ring
    rw [fact] at gap
    exact ((prime.coprime_iff_not_dvd.mpr unit).pow_left (m:=s)).dvd_of_dvd_mul_right gap
  rcases diagonal_phase (cube_eq H) (cube_eq V) (cube_eq D)
    (cast_ne ab) (cast_ne ac) (cast_ne bd) (cast_ne cd) with e|e
  · exact Or.inl (lift au e (by simpa only [neg_sub] using dvd_neg.mpr D))
  · exact Or.inr (lift bu e (by
      rw [show b^3-c^3=(b^3-a^3)-(c^3-a^3) by ring]
      exact dvd_sub H V))

section Local

local instance : Fact (Nat.Prime 31) := ⟨by decide⟩
local notation "R" => ℤ_[31]
local notation "red" => PadicInt.toZMod

private theorem valuation_zero_of_red {x : R} (h : red x ≠ 0) : x.valuation = 0 := by
  have x0 : x ≠ 0 := fun e => h (by rw [e,map_zero])
  by_contra v
  have d := (PadicInt.mem_span_pow_iff_le_valuation x x0 1).2 (by omega)
  rw [pow_one,Ideal.mem_span_singleton] at d
  obtain ⟨q,hq⟩ := d
  exact h (by rw [hq,map_mul,map_natCast,ZMod.natCast_self,zero_mul])

private noncomputable def localSteps (g : Grid R) : R :=
  (∏ i : Fin 3, ∏ j : Fin 3, (g (indexPair i).2 j - g (indexPair i).1 j)) *
    (∏ j : Fin 3, ∏ i : Fin 3, (g i (indexPair j).2 - g i (indexPair j).1))

/-- In the existing full local lift, the quartic numerator has depth `4n`.
All pivot power denominators and the four-arm denominators have depth zero. -/
theorem local_unpaid {n : ℕ} (hn : 0 < n) :
    ∃ g : Grid R, (∀ i j, g i j^3 = (WholeSquareCofactorPivotLocal.values (31^n) i j : R)) ∧
      (∀ i j k, (g i j^k).valuation = 0) ∧
      (∀ i j, ((g i (j+1)^3 * g i (j+2)^3) *
        (g (i+1) j^3 * g (i+2) j^3)).valuation = 0) ∧
      (∀ i j, red (squareDefect g (left i) (right i) (left j) (right j)) ≠ 0) ∧
      2 * WholeSquareCofactorPivotLocal.totalDepth n -
        ((3:R)^18 * (WholeSquareMixedMinor.minor g * (Matrix.of g).det)^2 *
          localSteps g).valuation = 4*n := by
  obtain ⟨g, cubes, u, h, v, d, m, w⟩ := WholeSquareCofactorPivotLocal.local_lift hn
  have p (i : Fin 3) : (indexPair i).2 ≠ (indexPair i).1 := by
    fin_cases i <;> decide
  have steps : red (localSteps g) ≠ 0 := by
    rw [localSteps, map_mul, map_prod, map_prod]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => ?_)
      (Finset.prod_ne_zero_iff.mpr fun j _ => ?_)
    · rw [map_prod]
      exact Finset.prod_ne_zero_iff.mpr fun j _ => v _ _ _ (p i)
    · rw [map_prod]
      exact Finset.prod_ne_zero_iff.mpr fun i _ => h _ _ _ (p j)
  have pow_unit (i j : Fin 3) (k : ℕ) : red (g i j^k) ≠ 0 := by
    rw [map_pow]
    exact pow_ne_zero _ (u i j)
  refine ⟨g, cubes, fun i j k => valuation_zero_of_red (pow_unit i j k), ?_, w, ?_⟩
  · intro i j
    apply valuation_zero_of_red
    simp only [map_mul]
    exact mul_ne_zero (mul_ne_zero (pow_unit i (j+1) 3) (pow_unit i (j+2) 3))
      (mul_ne_zero (pow_unit (i+1) j 3) (pow_unit (i+2) j 3))
  · have three : red (3:R) ≠ 0 := by rw [map_ofNat]; decide
    have weight : red ((3:R)^18 * (WholeSquareMixedMinor.minor g * (Matrix.of g).det)^2 *
        localSteps g) ≠ 0 := by
      simp only [map_mul,map_pow]
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ three) (pow_ne_zero _ (mul_ne_zero m d))) steps
    rw [valuation_zero_of_red weight, Nat.sub_zero,
      (WholeSquareCofactorPivotLocal.omitted_depth_obstruction hn).1]
    omega

end Local

#print axioms root_power_depth
#print axioms frame_den
#print axioms mixed_den_dvd
#print axioms marked_den_dvd
#print axioms mixed_den_gcd
#print axioms denominator_blind
#print axioms residual_floor
#print axioms residual_depth
#print axioms crossed_depth
#print axioms local_unpaid

end OMA.SemiMagicCubes.WholeSquareQuarticReadingDenominators
