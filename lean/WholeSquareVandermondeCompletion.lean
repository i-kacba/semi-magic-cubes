import WholeSquareSpectralOneDirectionSupport
import WholeSquareVandermondeDirection
import WholeSquareParityMordell

/-! The finite exceptional Vandermonde levels and prime support on the
remaining physical profiles. Curve finiteness is an explicit input. -/
namespace OMA.SemiMagicCubes.WholeSquareVandermondeCompletion

open ResearchClaims WholeSquarePrimitiveFiniteness WholeSquareSpectralOneDirection
open WholeSquareSpectralOneDirectionSupport
open WholeSquareVandermondeDirection (vand alt locus eligibleAt finite_from_ratio)
open WholeSquareSpectralNorm (SpectralFiniteness)
open WholeSquareCanonicalFibres (FibreFinite)
open WholeSquareProjectiveUniform (ShiftFiniteness)

def traceTriple (β : Triple) (u v : ℚ) : Triple :=
  ![u,v,total β-u-v]

def nonzeroCover (β : Triple) (c : ℚ) : Set (ℚ × ℚ × ℚ) := {w |
  vand (traceTriple β w.1 w.2.1)=c ∧
  cubic β w.1 ≠ 0 ∧ cubic β w.2.1 ≠ 0 ∧
  w.2.2^3*cubic β w.2.1=cubic β w.1}

def zeroCover (β : Triple) : Set (ℚ × ℚ) := {w |
  cubic β w.1 ≠ 0 ∧ cubic β (total β-2*w.1) ≠ 0 ∧
  w.2^3*cubic β (total β-2*w.1)=cubic β w.1}

def tieTriple (β : Triple) (k : I) (u : ℚ) : Triple :=
  fun i => if i=k then total β-2*u else u

theorem locus_finite_from_cover {β : Triple} {c : ℚ} (h : (nonzeroCover β c).Finite) :
    (locus β c).Finite := by
  apply (h.image (fun w => traceTriple β w.1 w.2.1)).subset
  intro t ht
  obtain ⟨sum,van,units,cubes⟩ := ht
  obtain ⟨w,hw⟩ := cubes 0 1
  have recover : traceTriple β (t 0) (t 1)=t := by
    funext i
    fin_cases i <;> dsimp [traceTriple]
    change t 0+t 1+t 2=total β at sum
    linear_combination -sum
  exact ⟨(t 0,t 1,w), ⟨by rw [recover]; exact van,units 0,units 1,hw.symm⟩,recover⟩

private theorem tied_coordinates {β t : Triple} (sum : total t=total β) (van : vand t=0) :
    ∃ (i j k : I), t j=total β-2*t i ∧ t=tieTriple β k (t i) := by
  change (t 0-t 1)*(t 0-t 2)*(t 1-t 2)=0 at van
  change t 0+t 1+t 2=total β at sum
  rcases mul_eq_zero.mp van with h | h
  · rcases mul_eq_zero.mp h with h | h
    · have eq := sub_eq_zero.mp h
      have third : t 2=total β-2*t 0 := by linarith
      refine ⟨0,2,2,third,?_⟩
      funext i
      fin_cases i <;> simp [tieTriple,eq.symm,third]
    · have eq := sub_eq_zero.mp h
      have third : t 1=total β-2*t 0 := by linarith
      refine ⟨0,1,1,third,?_⟩
      funext i
      fin_cases i <;> simp [tieTriple,eq.symm,third]
  · have eq := sub_eq_zero.mp h
    have third : t 0=total β-2*t 1 := by linarith
    refine ⟨1,0,0,third,?_⟩
    funext i
    fin_cases i <;> simp [tieTriple,eq.symm,third]

theorem locus_zero_finite_from_cover {β : Triple} (h : (zeroCover β).Finite) :
    (locus β 0).Finite := by
  apply (Set.finite_iUnion (fun k : I => h.image (fun w => tieTriple β k w.1))).subset
  intro t ht
  obtain ⟨sum,van,units,cubes⟩ := ht
  obtain ⟨i,j,k,third,tie⟩ := tied_coordinates sum van
  obtain ⟨w,hw⟩ := cubes i j
  refine Set.mem_iUnion.mpr ⟨k,?_⟩
  have mem : (t i,w) ∈ zeroCover β := by
    refine ⟨units i,?_,?_⟩
    · rw [← third]
      exact units j
    · rw [← third]
      exact hw.symm
  exact ⟨(t i,w),mem,tie.symm⟩

def exceptionLevels : Finset ℚ := {0,1,-1}

def evenV (g : Grid ℤ) := vand (cubes (roots g true))
def oddV (g : Grid ℤ) := vand (cubes (roots g false))

def exceptional (g : Grid ℤ) : Prop :=
  evenV g=0 ∨ oddV g=0 ∨ (vandermondeRatio g)^2=1

private theorem vand_sign (t : Triple) : vandermonde t = -vand t := by
  unfold vandermonde vand alt
  ring

theorem ratio_eq (g : Grid ℤ) : vandermondeRatio g=oddV g/evenV g := by
  simp [vandermondeRatio,vand_sign,oddV,evenV]

theorem exceptional_iff (g : Grid ℤ) :
    exceptional g ↔ vandermondeRatio g=0 ∨ (vandermondeRatio g)^2=1 := by
  rw [exceptional,ratio_eq,div_eq_zero_iff]
  tauto

private theorem ref_nonzero {g : Grid ℤ} {e : Bool} {β : Triple} {m R : ℚ} (rn : R ≠ 0)
    (br : cubes (roots g e)=affine m R β) (inj : Function.Injective β) :
    vand (cubes (roots g e)) ≠ 0 := by
  rw [br,WholeSquareVandermondeDirection.affine_vand]
  exact mul_ne_zero (pow_ne_zero _ rn) (mul_ne_zero
    (mul_ne_zero (sub_ne_zero.mpr (inj.ne (by decide))) (sub_ne_zero.mpr (inj.ne (by decide))))
    (sub_ne_zero.mpr (inj.ne (by decide))))

theorem eligible_exceptional {B : Finset Triple} (inj : ∀ β ∈ B, Function.Injective β)
    {g : Grid ℤ} (dir : suppliedDirections B g) (exc : exceptional g) :
    ∃ β ∈ B, ∃ r ∈ exceptionLevels, eligibleAt g β r := by
  obtain ⟨e,β,m,R,hβ,rn,br⟩ := dir
  have nonzero := ref_nonzero rn br (inj β hβ)
  have lift (r : ℚ) (hr : r ∈ exceptionLevels)
      (eq : vand (cubes (roots g (!e)))=r*vand (cubes (roots g e))) :
      ∃ β ∈ B, ∃ r ∈ exceptionLevels, eligibleAt g β r :=
    ⟨β,hβ,r,hr,e,m,R,rn,br,eq⟩
  rcases exc with he | ho | sq
  · cases e
    · exact lift 0 (by simp [exceptionLevels]) (by simpa [evenV] using he)
    · exact (nonzero he).elim
  · cases e
    · exact (nonzero ho).elim
    · exact lift 0 (by simp [exceptionLevels]) (by simpa [oddV] using ho)
  rw [ratio_eq] at sq
  have ev : evenV g ≠ 0 := by intro z; simp [z] at sq
  have rows : (oddV g)^2=(evenV g)^2 := by
    rw [div_pow] at sq
    have h := (div_eq_iff (pow_ne_zero 2 ev)).mp sq
    simpa using h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp rows with eq | eq
  · apply lift 1 (by simp [exceptionLevels])
    cases e
    · simpa [evenV,oddV] using eq.symm
    · simpa [evenV,oddV] using eq
  · apply lift (-1) (by simp [exceptionLevels])
    have swap : evenV g= -oddV g := by linarith only [eq]
    cases e
    · simpa [evenV,oddV] using swap
    · simpa [evenV,oddV] using eq

/-- Every exceptional level uses a finite list of explicit curves. -/
theorem finite_exceptional (G : SpectralFiniteness) (RF : FibreFinite) (SF : ShiftFiniteness)
    (B : Finset Triple) (inj : ∀ β ∈ B, Function.Injective β)
    (zero : ∀ β ∈ B, (zeroCover β).Finite)
    (nonzero : ∀ β ∈ B, ∀ r ∈ exceptionLevels, r ≠ 0 → (nonzeroCover β (r*vand β)).Finite) :
    {g ∈ candidates | suppliedDirections B g ∧ exceptional g}.Finite := by
  have fibre : ∀ β ∈ (B : Set Triple), ∀ r ∈ (exceptionLevels : Set ℚ),
      (locus β (r*vand β)).Finite := by
    intro β hβ r hr
    by_cases eq : r=0
    · subst r
      simpa using locus_zero_finite_from_cover (zero β hβ)
    · exact locus_finite_from_cover (nonzero β hβ r hr eq)
  apply (finite_from_ratio G RF SF B.finite_toSet exceptionLevels.finite_toSet fibre).subset
  rintro g ⟨hg,dir,exc⟩
  exact ⟨hg,eligible_exceptional inj dir exc⟩

theorem finite_with_exceptional (G : SpectralFiniteness) (RF : FibreFinite) (SF : ShiftFiniteness)
    (B : Finset Triple) (S : Finset ℕ) (prime : ∀ p ∈ S, p.Prime)
    (inj : ∀ β ∈ B, Function.Injective β)
    (zero : ∀ β ∈ B, (zeroCover β).Finite)
    (nonzero : ∀ β ∈ B, ∀ r ∈ exceptionLevels, r ≠ 0 → (nonzeroCover β (r*vand β)).Finite)
    (cover : ∀ β ∈ B, ∀ D ∈ cubeMenu (allPrimes B S), constantCover β D)
    (fibres : ∀ β ∈ B, ∀ D ∈ cubeMenu (allPrimes B S), ∀ q,
      (∀ j, q ≠ β j) → (fixedFibre β D q).Finite) :
    {g ∈ candidates | suppliedDirections B g ∧ (¬ exceptional g → vandermondeSupport S g)}.Finite := by
  apply ((finite_exceptional G RF SF B inj zero nonzero).union
    (finite_from_vandermonde_support G RF SF B S prime inj cover fibres)).subset
  rintro g ⟨hg,dir,hs⟩
  by_cases exc : exceptional g
  · exact Or.inl ⟨hg,dir,exc⟩
  · exact Or.inr ⟨hg,dir,hs exc⟩

theorem num_add_integer (r : ℚ) (s : ℤ) : (r+(s:ℚ)).num=r.num+s*(r.den:ℤ) := by
  have eq : ((r+(s:ℚ)).num : ℚ)=(r.num:ℚ)+(s:ℚ)*(r.den:ℚ) := by
    rw [← Rat.mul_den_eq_num (r+(s:ℚ)),Rat.add_intCast_den,add_mul,Rat.mul_den_eq_num]
  exact_mod_cast eq

theorem ratio_numerator_factorization (r : ℚ) :
    (r^2-1).num=(r.num-(r.den:ℤ))*(r.num+(r.den:ℤ)) := by
  have h := num_add_integer (r^2) (-1)
  simp only [Int.cast_neg,Int.cast_one,← sub_eq_add_neg, Rat.num_pow,Rat.den_pow,
    Int.natCast_pow,neg_one_mul] at h
  rw [h]
  ring

theorem common_sign_prime {p : ℕ} (prime : p.Prime) {a b : ℤ}
    (reduced : a.natAbs.Coprime b.natAbs)
    (plus : (p:ℤ) ∣ a+b) (minus : (p:ℤ) ∣ a-b) : p=2 := by
  have all : (p:ℤ) ∣ 2*b := by
    rw [← show (a+b)-(a-b)=2*b by ring]
    exact dvd_sub plus minus
  have d2 : p ∣ 2*b.natAbs := by
    simpa [Int.natAbs_mul] using Int.ofNat_dvd_left.mp all
  rcases prime.dvd_mul.mp d2 with two | absb
  · exact ((Nat.dvd_prime Nat.prime_two).mp two).resolve_left prime.ne_one
  have db : (p:ℤ) ∣ b := Int.ofNat_dvd_left.mpr absb
  have da : (p:ℤ) ∣ a := by
    have h := dvd_sub plus db
    simpa using h
  have one := Nat.dvd_gcd (Int.ofNat_dvd_left.mp da) absb
  rw [reduced.gcd_eq_one] at one
  exact (prime.ne_one (Nat.dvd_one.mp one)).elim

theorem dyadic_split {a b : ℤ} (ha : Odd a) (hb : Odd b) :
    (2 ∣ a-b ∧ 2 ∣ a+b) ∧ ((4 ∣ a-b ∧ ¬ 4 ∣ a+b) ∨ (4 ∣ a+b ∧ ¬ 4 ∣ a-b)) := by
  obtain ⟨u,hu⟩ := ha
  obtain ⟨v,hv⟩ := hb
  omega

theorem cube_mod9_units : ∀ t : ZMod 9, IsUnit t → t^3=1 ∨ t^3=(-1 : ZMod 9) := by decide

def signOffset (sign : Bool) : ℤ := if sign then 1 else -1

def oneFactorSupport (S : Finset ℕ) (r : ℚ) : Prop :=
  ∃ sign : Bool, (r+(signOffset sign:ℚ)).num ≠ 0 ∧
    ∀ p : ℕ, p.Prime → (p:ℤ) ∣ (r+(signOffset sign:ℚ)).num → p ∈ S

theorem one_factor_of_product_support {S : Finset ℕ} {r : ℚ} (nonzero : (r^2-1).num ≠ 0)
    (support : ∀ p : ℕ, p.Prime → (p:ℤ) ∣ (r^2-1).num → p ∈ S) :
    oneFactorSupport S r := by
  have factor : (r^2-1).num=(r+(-1 : ℤ)).num*(r+(1 : ℤ)).num := by
    rw [ratio_numerator_factorization, num_add_integer, num_add_integer,neg_one_mul,one_mul,
      ← sub_eq_add_neg]
  refine ⟨false,?_,?_⟩
  · intro h
    apply nonzero
    rw [factor]
    simpa [signOffset] using congrArg (fun x : ℤ => x*(r+(1 : ℤ)).num) h
  · intro p prime d
    apply support p prime
    rw [factor]
    exact dvd_mul_of_dvd_left (by simpa [signOffset] using d) _

def coefficientPrimes (q : ℚ) : Finset ℕ := (q.num.natAbs*q.den).primeFactors

def binaryCubic (q : ℚ) (sign : Bool) (z : ℤ × ℕ) : ℤ :=
  q.num*z.1^3+signOffset sign*(q.den:ℤ)*(z.2:ℤ)^3

def thuePairs (q : ℚ) (sign : Bool) (S : Finset ℕ) : Set (ℤ × ℕ) := {z |
  0 < z.2 ∧ z.1.natAbs.Coprime z.2 ∧ binaryCubic q sign z ≠ 0 ∧
  ∀ p : ℕ, p.Prime → (p:ℤ) ∣ binaryCubic q sign z → p ∈ S}

private theorem pair_in_thue {S : Finset ℕ} {q t r : ℚ} (qn : q ≠ 0) {sign : Bool}
    (eq : r=q*t^3) (nz : (r+(signOffset sign:ℚ)).num ≠ 0)
    (supp : ∀ p : ℕ, p.Prime → (p:ℤ) ∣ (r+(signOffset sign:ℚ)).num → p ∈ S) :
    (t.num,t.den) ∈ thuePairs q sign (S ∪ coefficientPrimes q) := by
  let den : ℤ := (q.den:ℤ)*(t.den:ℤ)^3
  let f := binaryCubic q sign (t.num,t.den)
  let w := r+(signOffset sign:ℚ)
  have dv : (den:ℚ) ≠ 0 := by
    dsimp [den]
    push_cast
    exact mul_ne_zero (by exact_mod_cast q.den_nz) (pow_ne_zero _ (by exact_mod_cast t.den_nz))
  have af : r*(den:ℚ)=(q.num:ℚ)*(t.num:ℚ)^3 := by
    dsimp [den]
    push_cast
    rw [eq,show q*t^3*((q.den:ℚ)*(t.den:ℚ)^3)
      =(q*(q.den:ℚ))*(t*(t.den:ℚ))^3 by ring,Rat.mul_den_eq_num,Rat.mul_den_eq_num]
  have shape : w*(den:ℚ)=(f:ℚ) := by
    unfold w f binaryCubic
    dsimp [den]
    push_cast
    dsimp [den] at af
    push_cast at af
    linear_combination af
  have f0 : f ≠ 0 := by
    intro e
    rw [e,Int.cast_zero] at shape
    exact (Rat.num_ne_zero.mp nz) ((mul_eq_zero.mp shape).resolve_right dv)
  have cross : w.num*den=f*(w.den:ℤ) := by
    have k : (w.num:ℚ)*(den:ℚ)=(f:ℚ)*(w.den:ℚ) := by
      rw [← Rat.mul_den_eq_num w]
      linear_combination (w.den:ℚ)*shape
    exact_mod_cast k
  refine ⟨t.den_pos,t.reduced,f0,?_⟩
  intro p prime d
  by_cases qbad : p ∈ coefficientPrimes q
  · exact Finset.mem_union_right _ qbad
  let _ : Fact p.Prime := ⟨prime⟩
  have nd : ¬ p ∣ q.num.natAbs*q.den :=
    fun dv => qbad (Nat.mem_primeFactors.mpr ⟨prime,dv,
      mul_ne_zero (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr qn)) q.den_nz⟩)
  have ux : (q.num : ZMod p) ≠ 0 := by
    intro z
    exact nd (dvd_mul_of_dvd_left (Int.ofNat_dvd_left.mp
      ((ZMod.intCast_zmod_eq_zero_iff_dvd q.num p).mp z)) _)
  have uy : (q.den : ZMod p) ≠ 0 := by
    intro z
    exact nd (dvd_mul_of_dvd_right ((ZMod.natCast_eq_zero_iff q.den p).mp z) _)
  have fz : (f : ZMod p)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd f p).mpr d
  have denUnit : (den : ZMod p) ≠ 0 := by
    intro zz
    have zz' : (q.den : ZMod p)*(t.den : ZMod p)^3=0 := by simpa [den] using zz
    have tz : (t.den : ZMod p)=0 := by
      by_contra hn
      exact (mul_ne_zero uy (pow_ne_zero 3 hn)) zz'
    have fz' : (q.num : ZMod p)*(t.num : ZMod p)^3=0 := by
      dsimp [f,binaryCubic] at fz
      push_cast at fz
      simpa [tz] using fz
    have uz : (t.num : ZMod p)=0 := by
      by_contra hn
      exact (mul_ne_zero ux (pow_ne_zero 3 hn)) fz'
    have gcd := Nat.dvd_gcd (Int.ofNat_dvd_left.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd t.num p).mp uz))
      ((ZMod.natCast_eq_zero_iff t.den p).mp tz)
    rw [t.reduced.gcd_eq_one] at gcd
    exact prime.ne_one (Nat.dvd_one.mp gcd)
  have reduction := congrArg (Int.castRingHom (ZMod p)) cross
  change ((w.num*den:ℤ):ZMod p)=((f*(w.den:ℤ):ℤ):ZMod p) at reduction
  push_cast at reduction
  rw [fz,zero_mul] at reduction
  have z := (mul_eq_zero.mp reduction).resolve_right denUnit
  exact Finset.mem_union_left _ (supp p prime ((ZMod.intCast_zmod_eq_zero_iff_dvd w.num p).mp z))

def inCubeClasses (Q : Finset ℚ) (r : ℚ) : Prop :=
  ∃ q ∈ Q, ∃ t : ℚ, t ≠ 0 ∧ r=q*t^3

/-- Thue--Mahler is needed for one cubic factor only. The bounded support
of that factor and a fixed cubic class bound the actual ratio. -/
theorem finite_ratios_of_one_factor (Q : Finset ℚ) (S : Finset ℕ)
    (nonzero : ∀ q ∈ Q, q ≠ 0)
    (thue : ∀ q ∈ Q, ∀ sign, (thuePairs q sign (S ∪ coefficientPrimes q)).Finite) :
    {r : ℚ | inCubeClasses Q r ∧ oneFactorSupport S r}.Finite := by
  let make (q : ℚ) (z : ℤ × ℕ) : ℚ := q*((z.1:ℚ)/(z.2:ℚ))^3
  let U := ⋃ q ∈ (Q : Set ℚ), ⋃ sign : Bool, make q '' thuePairs q sign (S ∪ coefficientPrimes q)
  have finite : U.Finite := Q.finite_toSet.biUnion fun q hq =>
    Set.finite_iUnion fun sign => (thue q hq sign).image _
  apply finite.subset
  rintro r ⟨⟨q,hq,t,tn,eq⟩,sign,nz,supp⟩
  refine Set.mem_iUnion₂.mpr ⟨q,hq,Set.mem_iUnion.mpr ⟨sign,(t.num,t.den),?_ ,?_⟩⟩
  · exact pair_in_thue (nonzero q hq) eq nz supp
  · simp [make,Rat.num_div_den,eq]

theorem finite_ratios_of_product_support (Q : Finset ℚ) (S : Finset ℕ)
    (nonzero : ∀ q ∈ Q, q ≠ 0)
    (thue : ∀ q ∈ Q, ∀ sign, (thuePairs q sign (S ∪ coefficientPrimes q)).Finite) :
    {r : ℚ | inCubeClasses Q r ∧ (r^2-1).num ≠ 0 ∧
      ∀ p : ℕ, p.Prime → (p:ℤ) ∣ (r^2-1).num → p ∈ S}.Finite :=
  (finite_ratios_of_one_factor Q S nonzero thue).subset
    (fun _ h => ⟨h.1,one_factor_of_product_support h.2.1 h.2.2⟩)

theorem neg_inCubeClasses {Q : Finset ℚ} {r : ℚ} :
    inCubeClasses Q (-r) ↔ inCubeClasses Q r := by
  constructor
  · rintro ⟨q,hq,t,tn,eq⟩
    exact ⟨q,hq,-t,neg_ne_zero.mpr tn,by linear_combination -eq⟩
  · rintro ⟨q,hq,t,tn,eq⟩
    exact ⟨q,hq,-t,neg_ne_zero.mpr tn,by linear_combination -eq⟩

theorem mordell_ratio {g : Grid ℤ} (hg : g ∈ candidates) (ev : evenV g ≠ 0) :
    WholeSquareParityMordell.oddK g / WholeSquareParityMordell.evenK g = -vandermondeRatio g := by
  have de : (SixGaps.gapProduct g : ℚ) ≠ 0 := by
    exact_mod_cast (ResidualGapProduct.gapProduct_pos hg.1).ne'
  have ek : WholeSquareParityMordell.evenK g=4*(SixGaps.gapProduct g:ℚ)*evenV g := by
    dsimp [WholeSquareParityMordell.evenK,WholeSquareParityMordell.twist,
      WholeSquareParityMordell.coeff,evenV,vand,alt,cubes,roots,even]
    ring
  have ok : WholeSquareParityMordell.oddK g= -4*(SixGaps.gapProduct g:ℚ)*oddV g := by
    dsimp [WholeSquareParityMordell.oddK,WholeSquareParityMordell.twist,
      WholeSquareParityMordell.coeff,oddV,vand,alt,cubes,roots,odd]
    ring
  rw [ok,ek,ratio_eq]
  field_simp [de,ev]

theorem eligible_from_actual_ratio {g : Grid ℤ} {B : Finset Triple} (dir : suppliedDirections B g)
    (ev : evenV g ≠ 0) (ov : oddV g ≠ 0) :
    ∃ β ∈ B, eligibleAt g β (vandermondeRatio g) ∨ eligibleAt g β (vandermondeRatio g)⁻¹ := by
  obtain ⟨e,β,m,R,hβ,rn,br⟩ := dir
  refine ⟨β,hβ,?_⟩
  cases e
  · refine Or.inr ⟨false,m,R,rn,br,?_⟩
    change evenV g=((vandermondeRatio g)⁻¹)*oddV g
    rw [ratio_eq,inv_div]
    field_simp [ov]
  · refine Or.inl ⟨true,m,R,rn,br,?_⟩
    change oddV g=vandermondeRatio g*evenV g
    rw [ratio_eq,div_mul_cancel₀ _ ev]

/-- One controlled factor and the finite menu of Mordell class ratios
produce a finite menu of the actual Vandermonde ratios and hence grids. -/
theorem finite_with_one_factor (G : SpectralFiniteness) (RF : FibreFinite) (SF : ShiftFiniteness)
    (B : Finset Triple) (Q : Finset ℚ) (S : Finset ℕ)
    (inj : ∀ β ∈ B, Function.Injective β) (qnonzero : ∀ q ∈ Q, q ≠ 0)
    (zero : ∀ β ∈ B, (zeroCover β).Finite)
    (nonzero : ∀ β ∈ B, ∀ r : ℚ, r ≠ 0 → (nonzeroCover β (r*vand β)).Finite)
    (thue : ∀ q ∈ Q, ∀ sign, (thuePairs q sign (S ∪ coefficientPrimes q)).Finite) :
    {g ∈ candidates | suppliedDirections B g ∧
      (¬ exceptional g → inCubeClasses Q
        (WholeSquareParityMordell.oddK g / WholeSquareParityMordell.evenK g) ∧
        oneFactorSupport S (vandermondeRatio g))}.Finite := by
  let U := {r : ℚ | inCubeClasses Q r ∧ oneFactorSupport S r}
  let R := (exceptionLevels : Set ℚ) ∪ (U ∪ (fun q : ℚ => q⁻¹) '' U)
  have ufin : U.Finite := finite_ratios_of_one_factor Q S qnonzero thue
  have rfin : R.Finite := exceptionLevels.finite_toSet.union (ufin.union (ufin.image _))
  have fibres : ∀ β ∈ (B : Set Triple), ∀ r ∈ R, (locus β (r*vand β)).Finite := by
    intro β hβ r _
    by_cases e : r=0
    · subst r
      simpa using locus_zero_finite_from_cover (zero β hβ)
    · exact locus_finite_from_cover (nonzero β hβ r e)
  apply (finite_from_ratio G RF SF B.finite_toSet rfin fibres).subset
  rintro g ⟨hg,dir,arith⟩
  refine ⟨hg,?_⟩
  by_cases exc : exceptional g
  · obtain ⟨β,hβ,r,hr,eligible⟩ := eligible_exceptional inj dir exc
    exact ⟨β,hβ,r,Or.inl hr,eligible⟩
  · have ev : evenV g ≠ 0 := fun h => exc (Or.inl h)
    have ov : oddV g ≠ 0 := fun h => exc (Or.inr (Or.inl h))
    obtain ⟨classes,primes⟩ := arith exc
    rw [mordell_ratio hg ev, neg_inCubeClasses] at classes
    have mark : vandermondeRatio g ∈ U := ⟨classes,primes⟩
    obtain ⟨β,hβ,eligible|eligible⟩ := eligible_from_actual_ratio dir ev ov
    · exact ⟨β,hβ,_,Or.inr (Or.inl mark),eligible⟩
    · exact ⟨β,hβ,_,Or.inr (Or.inr ⟨_,mark,rfl⟩),eligible⟩

def evenProducts {R : Type*} [CommRing R] (f : I → I → R) : I → R :=
  ![f 0 0*f 1 1*f 2 2, f 0 2*f 1 0*f 2 1, f 2 0*f 0 1*f 1 2]

def oddProducts {R : Type*} [CommRing R] (f : I → I → R) : I → R :=
  ![f 0 1*f 1 0*f 2 2, f 0 0*f 1 2*f 2 1, f 0 2*f 1 1*f 2 0]

theorem transpose_products {R : Type*} [CommRing R] (f : I → I → R) :
    vandermonde (evenProducts (fun i j => f j i)) = -vandermonde (evenProducts f) ∧
    vandermonde (oddProducts (fun i j => f j i))=vandermonde (oddProducts f) := by
  constructor <;> dsimp [evenProducts,oddProducts,vandermonde] <;> ring

theorem equal_rows_same_sign {R : Type*} [CommRing R] {f : I → I → R} {i j : I} (ne : i ≠ j)
    (eq : ∀ k, f i k=f j k) : vandermonde (oddProducts f)=vandermonde (evenProducts f) := by
  have pair : ∀ i j : I, i ≠ j →
      (i=0 ∧ j=1) ∨ (i=0 ∧ j=2) ∨ (i=1 ∧ j=0) ∨
      (i=1 ∧ j=2) ∨ (i=2 ∧ j=0) ∨ (i=2 ∧ j=1) := by decide
  rcases pair i j ne with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals dsimp [evenProducts,oddProducts,vandermonde]
  all_goals rw [eq 0,eq 1,eq 2] <;> ring

theorem equal_columns_opposite_sign {R : Type*} [CommRing R] {f : I → I → R}
    {i j : I} (ne : i ≠ j) (eq : ∀ k, f k i=f k j) :
    vandermonde (oddProducts f)= -vandermonde (evenProducts f) := by
  have h := equal_rows_same_sign (f := fun i j => f j i) ne eq
  obtain ⟨e,o⟩ := transpose_products f
  rw [e,o] at h
  exact h

theorem ratio_transpose (g : Grid ℤ) :
    vandermondeRatio (fun i j => g j i) = -vandermondeRatio g := by
  have e (k : Grid ℤ) :
      cubes (roots k true)=evenProducts (fun i j => (k i j : ℚ)^3) := by
    funext i
    fin_cases i <;> dsimp [cubes,roots,even,evenProducts,WholeSquareCyclicGrowth.a,
      WholeSquareCyclicGrowth.b,WholeSquareCyclicGrowth.c,WholeSquareCanonicalCyclic.cycle,
      WholeSquareCanonicalCyclic.trGrid] <;> push_cast <;> ring
  have o (k : Grid ℤ) :
      cubes (roots k false)=oddProducts (fun i j => (k i j : ℚ)^3) := by
    funext i
    fin_cases i <;> dsimp [cubes,roots,odd,oddProducts,WholeSquareCyclicGrowth.x,
      WholeSquareCyclicGrowth.y,WholeSquareCyclicGrowth.z] <;> push_cast <;> ring
  unfold vandermondeRatio
  rw [e,e,o,o,(transpose_products (fun i j => (g i j : ℚ)^3)).1,
    (transpose_products (fun i j => (g i j : ℚ)^3)).2,div_neg]

#print axioms locus_finite_from_cover
#print axioms locus_zero_finite_from_cover
#print axioms ratio_eq
#print axioms exceptional_iff
#print axioms eligible_exceptional
#print axioms finite_exceptional
#print axioms finite_with_exceptional
#print axioms ratio_numerator_factorization
#print axioms common_sign_prime
#print axioms dyadic_split
#print axioms cube_mod9_units
#print axioms one_factor_of_product_support
#print axioms finite_ratios_of_one_factor
#print axioms finite_ratios_of_product_support
#print axioms mordell_ratio
#print axioms finite_with_one_factor
#print axioms equal_rows_same_sign
#print axioms equal_columns_opposite_sign
#print axioms ratio_transpose

end OMA.SemiMagicCubes.WholeSquareVandermondeCompletion
