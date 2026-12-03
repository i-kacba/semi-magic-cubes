import WholeSquareQuarticWidthCover
import WholeSquareRamifiedNumerator

/-! The exact numerator is supported at split primes. The part unaccounted
for by any cubic-size budget grows at least quadratically with height. -/
namespace OMA.SemiMagicCubes.WholeSquareQuarticNumeratorWidth

open ResearchClaims WholeSquareQuarticNumerator WholeSquareRamifiedNumerator
open WholeSquarePhasePartition (factorization_natAbs)
open WholeSquareBlackboard (padicValInt_pow)
open WholeSquareGapRemainder (remainder)

private theorem num_pos {g : Grid ℤ} (hg : SortedRootGrid g) {b : ℤ} (bp : 0<b) : 0<numerator g b :=
  pos_of_mul_pos_right ((sq_nonneg _).trans_lt (numerator_floor hg bp)) bp.le

/-- Raising the coefficient at three to any nonnegative power leaves the numerator unchanged. -/
theorem remove_three {g : Grid ℤ} (hg : SortedRootGrid g) (hp : PrimitiveRoots.Primitive g)
    (k : ℕ) : numerator g (3^k)=numerator g 1 := by
  let a := numerator g ((3:ℤ)^k)
  let b := numerator g 1
  have pos : (0:ℤ)<3^k := pow_pos (by decide) _
  have ap : 0<a := num_pos hg pos
  have bp : 0<b := num_pos hg (by decide)
  have f : a.natAbs.factorization=b.natAbs.factorization := by
    ext p
    by_cases pp : p.Prime
    · let : Fact p.Prime := ⟨pp⟩
      rw [factorization_natAbs,factorization_natAbs]
      dsimp only [a,b]
      by_cases e : p=3
      · subst p
        rw [valuation_zero hg hp,numerator_depth hg 3 pos]
        have h := full_fit hg hp
        change 2*padicValInt 3 (SixGaps.gapProduct g)≤padicValInt 3 (WholeSquarePairContentHeight.rootSteps g)+
          2*(padicValInt 3 (WholeSquareMixedMinor.minor g)+padicValInt 3 (Matrix.of g).det) at h
        omega
      · have unit : ¬(p:ℤ)∣3 := fun d => e ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_three).mp (by exact_mod_cast d))
        rw [numerator_depth hg p pos,numerator_depth hg p (by decide : (0:ℤ)<1),
          padicValInt_pow (by decide : (3:ℤ)≠0),padicValInt.eq_zero_of_not_dvd unit]
        simp
    · simp [Nat.factorization_eq_zero_of_not_prime _ pp]
  have an := Int.natAbs_ne_zero.mpr ap.ne'
  have bn := Int.natAbs_ne_zero.mpr bp.ne'
  exact Int.dvd_antisymm ap.le bp.le
    (Int.natAbs_dvd_natAbs.mp ((Nat.factorization_le_iff_dvd an bn).mp f.le))
    (Int.natAbs_dvd_natAbs.mp ((Nat.factorization_le_iff_dvd bn an).mp f.ge))

theorem exact_cover {g : Grid ℤ} (hg : SortedRootGrid g) (hp : PrimitiveRoots.Primitive g)
    {V : ℤ} (vp : 0<V) : ¬Misses g V ↔ numerator g 1 ∣ V^2 := by
  simpa only [remove_three hg hp] using cover_iff hg hp vp

/-- This positive integer records exactly the prime powers still missing from V². -/
def uncovered (g : Grid ℤ) (V : ℤ) := remainder (numerator g 1) (V^2)

theorem uncovered_dvd {g : Grid ℤ} (hg : SortedRootGrid g) (V : ℤ) :
    0<uncovered g V ∧ uncovered g V ∣ numerator g 1 := by
  let n := numerator g 1
  let d : ℤ := Int.gcd n (V^2)
  have h : uncovered g V*d=n := Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)
  have np : 0<n := num_pos hg (by decide)
  exact ⟨pos_of_mul_pos_left (h.symm ▸ np) (by dsimp [d]; positivity),⟨d,h.symm⟩⟩

private theorem uncovered_from_floor {g : Grid ℤ} (hg : SortedRootGrid g) {V C k : ℤ} (vp : 0<V)
    (size : V≤C*g 2 2^3) (floor : (k*g 2 2^4)^2<numerator g 1) :
    k^2*g 2 2^2 < C^2*uncovered g V := by
  let n := numerator g 1
  let R := uncovered g V
  let d : ℤ := Int.gcd n (V^2)
  let Z := g 2 2
  have rp : 0<R := (uncovered_dvd hg V).1
  have eqn : R*d=n := Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)
  have dcap : d≤(C*Z^3)^2 :=
    (Int.le_of_dvd (pow_pos vp 2) (Int.gcd_dvd_right _ _)).trans (pow_le_pow_left₀ vp.le size 2)
  have h : (k*Z^4)^2<R*(C*Z^3)^2 := calc
    _ < n := floor
    _ = R*d := eqn.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left dcap rp.le
  apply lt_of_mul_lt_mul_right (a:=Z^6) _ (pow_nonneg (hg.2.1 2 2).le 6)
  change k^2*Z^2*Z^6<C^2*R*Z^6
  linarith only [h]

theorem uncovered_floor {g : Grid ℤ} (hg : SortedRootGrid g) {V C : ℤ} (vp : 0<V)
    (size : V≤C*g 2 2^3) : 16*g 2 2^2 < C^2*uncovered g V := by
  have f := numerator_floor hg (by decide : (0:ℤ)<1)
  rw [one_mul] at f
  exact uncovered_from_floor hg vp size f

theorem comparable_uncovered_floor {g : Grid ℤ} (hg : SortedRootGrid g)
    (close : g 2 2≤2*g 0 0) {V C : ℤ} (vp : 0<V) (size : V≤C*g 2 2^3) :
    55296^2*g 2 2^2 < C^2*uncovered g V := by
  let lo := g 0 0
  let Z := g 2 2
  let n := numerator g 1
  have lp : 0<lo := hg.2.1 0 0
  have zp : 0<Z := hg.2.1 2 2
  have np : 0<n := num_pos hg (by decide)
  have zle : Z≤2*lo := close
  have wn : 0≤Z-lo := sub_nonneg.mpr (((hg.2.2.1 0 (by decide : (0:Fin 3)<2)).trans
    (hg.2.2.2.1 2 (by decide : (0:Fin 3)<2)))).le
  have wle : Z-lo≤lo := by omega
  have a : (55296*Z^4)*lo^15 ≤ 110592*lo^16*Z^3 := calc
    _ = (55296*(Z^3*lo^15))*Z := by ring
    _ ≤ (55296*(Z^3*lo^15))*(2*lo) := mul_le_mul_of_nonneg_left zle (by positivity)
    _ = _ := by ring
  have f := numerator_width hg (by decide : (0:ℤ)<1)
  rw [one_mul] at f
  apply uncovered_from_floor hg vp size
  apply lt_of_mul_lt_mul_right (a:=lo^30) _ (pow_nonneg lp.le 30)
  calc
    _ = ((55296*Z^4)*lo^15)^2 := by change (55296*Z^4)^2*lo^30=_; ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) a 2
    _ < n*(Z-lo)^30 := f
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ wn wle 30) np.le

theorem uncovered_split {g : Grid ℤ} (hg : SortedRootGrid g) (hp : PrimitiveRoots.Primitive g)
    {p : ℕ} (pp : p.Prime) {V : ℤ} (d : (p:ℤ)∣uncovered g V) : p%3=1 :=
  numerator_split_support hg hp pp (d.trans (uncovered_dvd hg V).2)

theorem global_misses {g : Grid ℤ} (hg : SortedRootGrid g) (hp : PrimitiveRoots.Primitive g)
    {V : ℤ} (vp : 0<V) (small : V≤4*g 2 2^4) : Misses g V := by
  by_contra absent
  have d := (exact_cover hg hp vp).mp absent
  have h := numerator_floor hg (by decide : (0:ℤ)<1)
  rw [one_mul] at h
  have le := (Int.le_of_dvd (pow_pos vp 2) d).trans (pow_le_pow_left₀ vp.le small 2)
  exact h.not_ge le

theorem all_three_centers {g : Grid ℤ} (hg : SortedRootGrid g) (hp : PrimitiveRoots.Primitive g)
    (c d e : Cell) : Misses g (centerValue g c*centerValue g d*centerValue g e) := by
  obtain ⟨cp,cl⟩ := center_value_bounds hg c
  obtain ⟨dp,dl⟩ := center_value_bounds hg d
  obtain ⟨ep,el⟩ := center_value_bounds hg e
  have sm := mul_lt_mul'' (mul_lt_mul'' cl dl cp.le dp.le) el (mul_pos cp dp).le ep.le
  have cap : (27:ℤ)≤4*g 2 2 := by linarith only [WholeSquareQuarticCarrier.height_at_least hg]
  apply global_misses hg hp (mul_pos (mul_pos cp dp) ep)
  calc
    _ ≤ _ := sm.le
    _ = 27*g 2 2^3 := by ring
    _ ≤ (4*g 2 2)*g 2 2^3 := mul_le_mul_of_nonneg_right cap (pow_nonneg (hg.2.1 2 2).le 3)
    _ = _ := by ring

/-- An explicit search range, given a common upper bound for the missed part. -/
def boxHeight (C B : ℤ) : ℕ := ((C^2*B-1)/16).toNat.sqrt

theorem height_of_uncovered {g : Grid ℤ} (hg : SortedRootGrid g) {V C B : ℤ}
    (vp : 0<V) (size : V≤C*g 2 2^3) (upper : uncovered g V≤B) :
    g 2 2 ≤ (boxHeight C B : ℤ) := by
  have h := (uncovered_floor hg vp size).trans_le (mul_le_mul_of_nonneg_left upper (sq_nonneg C))
  let M := (C^2*B-1)/16
  have le : g 2 2^2≤M := by dsimp [M]; omega
  have zc : ((g 2 2).toNat:ℤ)=g 2 2 := Int.toNat_of_nonneg (hg.2.1 2 2).le
  have mc : (M.toNat:ℤ)=M := Int.toNat_of_nonneg ((sq_nonneg _).trans le)
  have nc : ((g 2 2).toNat:ℤ)^2≤(M.toNat:ℤ) := by simpa only [zc,mc] using le
  have nc' : (g 2 2).toNat^2≤M.toNat := by exact_mod_cast nc
  have nr : (g 2 2).toNat≤boxHeight C B := Nat.le_sqrt'.mpr nc'
  calc
    _ = ((g 2 2).toNat:ℤ) := zc.symm
    _ ≤ _ := by exact_mod_cast nr

theorem finite_of_uncovered {C B : ℤ}
    (upper : ∀ g ∈ WholeSquarePrimitiveFiniteness.candidates,
      ∃ V : ℤ, 0<V ∧ V≤C*g 2 2^3 ∧ uncovered g V≤B) :
    WholeSquarePrimitiveFiniteness.candidates.Finite := by
  have box : {g : Grid ℤ | ∀ i j, g i j ∈ Set.Icc (1:ℤ) (boxHeight C B : ℤ)}.Finite :=
    Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => Set.finite_Icc _ _
  apply box.subset
  rintro g ⟨hg,hp⟩ i j
  obtain ⟨V,vp,size,res⟩ := upper g ⟨hg,hp⟩
  have le : g i j≤g 2 2 := ((hg.2.2.1 i).monotone (show j≤2 by omega)).trans
    ((hg.2.2.2.1 2).monotone (show i≤2 by omega))
  exact ⟨hg.2.1 i j,le.trans (height_of_uncovered hg vp size res)⟩

#print axioms height_of_uncovered
#print axioms finite_of_uncovered
#print axioms remove_three
#print axioms exact_cover
#print axioms uncovered_dvd
#print axioms uncovered_floor
#print axioms comparable_uncovered_floor
#print axioms uncovered_split
#print axioms global_misses
#print axioms all_three_centers

end OMA.SemiMagicCubes.WholeSquareQuarticNumeratorWidth
