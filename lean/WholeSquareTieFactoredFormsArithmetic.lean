import WholeSquareTieFactoredForms
import RectangleQuotientRank
import WholeSquareBlackboard

/-! Prime support and Fermat obstructions for the factored numerators. -/
namespace OMA.SemiMagicCubes.WholeSquareTieFactoredForms

open ResearchClaims WholeSquarePrimitiveFiniteness WholeSquareTieTranslation

/-- At a prime dividing neither opposite gap, the only potentially
nontrivial case is when both gaps at this corner are divisible. The edge
factorization then isolates the first gap. Signs of the gaps are arbitrary. -/
private theorem outside_depth {p : ℕ} [Fact p.Prime] {a b c d k X Y E : ℤ}
    (an : a ≠ 0) (bn : b ≠ 0) (cn : c ≠ 0) (dn : d ≠ 0)
    (kn : k ≠ 0) (xn : X ≠ 0) (yn : Y ≠ 0) (en : E ≠ 0)
    (opp : ¬ (p : ℤ) ∣ c*d) (kd : k ∣ c*d-a*b)
    (corners : (a*b)*Y^3 = (c*d)*X^3) (edge : a*(b+c)*(b+d) = k*E^3) :
    3 ∣ padicValInt p a := by
  by_cases ha : (p : ℤ) ∣ a
  · by_cases hb : (p : ℤ) ∣ b
    · have join (z : ℤ) (hz : ¬ (p : ℤ) ∣ z) : ¬ (p : ℤ) ∣ b+z := by
        intro h
        apply hz
        simpa using dvd_sub h hb
      have bc := join c (fun h => opp (dvd_mul_of_dvd_left h d))
      have bd := join d (fun h => opp (dvd_mul_of_dvd_right h c))
      have hk : ¬ (p : ℤ) ∣ k := by
        intro h
        apply opp
        simpa using dvd_add (h.trans kd) (dvd_mul_of_dvd_left ha b)
      have bc₀ : b+c ≠ 0 := fun h => bc (h ▸ dvd_zero _)
      have bd₀ : b+d ≠ 0 := fun h => bd (h ▸ dvd_zero _)
      have he := congrArg (padicValInt p) edge
      rw [padicValInt.mul (mul_ne_zero an bc₀) bd₀, padicValInt.mul an bc₀,
        padicValInt.mul kn (pow_ne_zero _ en), WholeSquareBlackboard.padicValInt_pow en,
        padicValInt.eq_zero_of_not_dvd bc, padicValInt.eq_zero_of_not_dvd bd,
        padicValInt.eq_zero_of_not_dvd hk] at he
      omega
    · have he := congrArg (padicValInt p) corners
      rw [padicValInt.mul (mul_ne_zero an bn) (pow_ne_zero _ yn),
        padicValInt.mul (mul_ne_zero cn dn) (pow_ne_zero _ xn),
        padicValInt.mul an bn, WholeSquareBlackboard.padicValInt_pow yn,
        WholeSquareBlackboard.padicValInt_pow xn, padicValInt.eq_zero_of_not_dvd hb,
        padicValInt.eq_zero_of_not_dvd opp] at he
      omega
  · rw [padicValInt.eq_zero_of_not_dvd ha]
    exact dvd_zero _

private theorem signed_depths {p : ℕ} [Fact p.Prime] {s : Shape} {k : ℤ} {g : Grid ℤ}
    (an : s.a ≠ 0) (bn : s.b ≠ 0) (cn : s.c ≠ 0) (dn : s.d ≠ 0)
    (kn : k ≠ 0) (nz : ∀ i j, g i j ≠ 0)
    (kd : k ∣ coefficient s .diagonal)
    (f : ∀ i j, raw s .diagonal i j = k*g i j^3) (span_ne : s.a+s.c+(s.b+s.d) ≠ 0)
    (support : ¬ (p : ℤ) ∣ s.a*s.b ∨ ¬ (p : ℤ) ∣ s.c*s.d) :
    3 ∣ padicValInt p s.a ∧ 3 ∣ padicValInt p s.b ∧
    3 ∣ padicValInt p s.c ∧ 3 ∣ padicValInt p s.d := by
  simp only [diagonal_factors] at f
  have f00 := f 0 0
  have f22 := f 2 2
  have f10 := f 1 0
  have f01 := f 0 1
  have f12 := f 1 2
  have f21 := f 2 1
  simp [diagonalForms,Matrix.cons_val_two] at f00 f22 f10 f01 f12 f21
  have corners : (s.a*s.b)*g 2 2^3 = (s.c*s.d)*g 0 0^3 := by
    apply mul_left_cancel₀ span_ne
    linear_combination g 2 2^3*f00-g 0 0^3*f22
  have far : k ∣ s.c*s.d-s.a*s.b := kd
  have near : k ∣ s.a*s.b-s.c*s.d := by
    simpa [neg_sub] using dvd_neg.mpr far
  have first {a b c d E : ℤ}
      (an : a ≠ 0) (bn : b ≠ 0) (cn : c ≠ 0) (dn : d ≠ 0) (en : E ≠ 0)
      (D : k ∣ c*d-a*b)
      (hc : (a*b)*g 2 2^3 = (c*d)*g 0 0^3)
      (e : a*(b+c)*(b+d) = k*E^3)
      (hd : ¬ (p : ℤ) ∣ c*d) : 3 ∣ padicValInt p a :=
    outside_depth an bn cn dn kn (nz 0 0) (nz 2 2) en hd D hc e
  have second {a b c d E : ℤ}
      (an : a ≠ 0) (bn : b ≠ 0) (cn : c ≠ 0) (dn : d ≠ 0) (en : E ≠ 0)
      (D : k ∣ c*d-a*b)
      (hc : (a*b)*g 0 0^3 = (c*d)*g 2 2^3)
      (e : a*(b+c)*(b+d) = k*E^3)
      (hd : ¬ (p : ℤ) ∣ c*d) : 3 ∣ padicValInt p a :=
    outside_depth an bn cn dn kn (nz 2 2) (nz 0 0) en hd D hc e
  rcases support with h | h
  · refine ⟨?_,?_,?_,?_⟩
    · rw [padicValInt.eq_zero_of_not_dvd (fun hd => h (dvd_mul_of_dvd_left hd s.b))]
      exact dvd_zero _
    · rw [padicValInt.eq_zero_of_not_dvd (fun hd => h (dvd_mul_of_dvd_right hd s.a))]
      exact dvd_zero _
    · exact second cn dn an bn (nz 1 2) near corners.symm (by linear_combination f12) h
    · exact second dn cn bn an (nz 2 1) (by simpa [mul_comm] using near)
        (by simpa [mul_comm, mul_left_comm] using corners.symm) (by linear_combination f21)
        (by simpa [mul_comm] using h)
  · refine ⟨?_,?_,?_,?_⟩
    · exact first an bn cn dn (nz 1 0) far corners (by linear_combination f10) h
    · exact first bn an dn cn (nz 0 1) (by simpa [mul_comm] using far)
        (by simpa [mul_comm, mul_left_comm] using corners) (by linear_combination f01)
        (by simpa [mul_comm] using h)
    · rw [padicValInt.eq_zero_of_not_dvd (fun hd => h (dvd_mul_of_dvd_left hd s.d))]
      exact dvd_zero _
    · rw [padicValInt.eq_zero_of_not_dvd (fun hd => h (dvd_mul_of_dvd_right hd s.c))]
      exact dvd_zero _

def oppositeContent (s : Shape) (e : Tie) : ℕ :=
  match e with
  | .diagonal => Int.gcd (s.a*s.b) (s.c*s.d)
  | .offDiagonal => Int.gcd (s.a*s.d) (s.c*s.b)

/-- All four gap valuations are multiples of three outside the common
prime support of the pair of corner products in the relevant tie. -/
theorem gap_depths {p : ℕ} [pr : Fact p.Prime] {s : Shape} (hs : Admissible s)
    {g : Grid ℤ} (hg : g ∈ candidates) {G : ℤ} (Gp : 0 < G) (m : Matches s G g)
    {e : Tie} (h : Holds e g) (outside : ¬ (p : ℤ) ∣ (oppositeContent s e : ℤ)) :
    3 ∣ padicValInt p s.a ∧ 3 ∣ padicValInt p s.b ∧
    3 ∣ padicValInt p s.c ∧ 3 ∣ padicValInt p s.d := by
  obtain ⟨k,kn,kf,raws⟩ := raw_scale hs hg Gp m h
  have nz (i j : I) := (hg.1.2.1 i j).ne'
  have ap : 0 < s.a := hs.1 0
  have bp : 0 < s.b := hs.1 1
  have cp : 0 < s.c := hs.1 2
  have dp : 0 < s.d := hs.1 3
  have kd : k ∣ coefficient s e := ⟨G, by simpa [mul_comm] using kf⟩
  have support {x y : ℤ} (ho : ¬ (p : ℤ) ∣ (Int.gcd x y : ℤ)) :
      ¬ (p : ℤ) ∣ x ∨ ¬ (p : ℤ) ∣ y := by
    by_cases h : (p : ℤ) ∣ x
    · right
      intro hy
      apply ho
      exact_mod_cast (Int.dvd_gcd h hy)
    · exact Or.inl h
  cases e
  · exact signed_depths ap.ne' bp.ne' cp.ne' dp.ne' kn nz kd raws (by positivity) (support outside)
  · have f (i j : I) : raw (reverseColumns s) .diagonal i j = k*g i (2-j)^3 := by
      rw [reversed_forms,raws]
    have hn : s.a+s.c+ (-(s.d)+ -(s.b)) ≠ 0 := by
      intro hz
      apply (show (0 : I) ≠ 2 by decide)
      exact (hs.2.2 (a₁ := 0) (a₂ := 2) (b₁ := 2) (b₂ := 0)
        (by change 0+(s.b+s.d)=s.a+s.c+0; linarith)).1
    have hc : ¬ (p : ℤ) ∣ (reverseColumns s).a*(reverseColumns s).b ∨
        ¬ (p : ℤ) ∣ (reverseColumns s).c*(reverseColumns s).d := by
      simpa [reverseColumns, mul_neg] using (support outside :
        ¬ (p : ℤ) ∣ s.a*s.d ∨ ¬ (p : ℤ) ∣ s.c*s.b)
    have dd := signed_depths (s := reverseColumns s) (g := fun i j => g i (2-j))
      ap.ne' (neg_ne_zero.mpr dp.ne') cp.ne' (neg_ne_zero.mpr bp.ne') kn
      (fun i j => nz i (2-j)) (by rw [reversed_coefficient]; exact kd) f hn hc
    simpa [reverseColumns, padicValInt, and_assoc, and_left_comm, and_comm] using dd

/-- Coprimality of the opposite products suffices for all four gaps to
be cubes. Individual gaps on the same side may share prime factors. -/
theorem cubes_of_opposite_coprime {s : Shape} (hs : Admissible s)
    {g : Grid ℤ} (hg : g ∈ candidates) {G : ℤ} (Gp : 0 < G) (m : Matches s G g)
    {e : Tie} (h : Holds e g) (cop : oppositeContent s e = 1) :
    ∃ a b c d : ℤ, s.a=a^3 ∧ s.b=b^3 ∧ s.c=c^3 ∧ s.d=d^3 := by
  have depth (p : ℕ) (hp : p.Prime) := by
    letI : Fact p.Prime := ⟨hp⟩
    apply gap_depths hs hg Gp m h (p := p)
    rw [cop, Nat.cast_one]
    intro hd
    exact hp.not_dvd_one (by exact_mod_cast hd)
  obtain ⟨a,ha⟩ := RectangleQuotientRank.int_cube (show 0<s.a from hs.1 0).ne'
    (fun p hp => (depth p hp).1)
  obtain ⟨b,hb⟩ := RectangleQuotientRank.int_cube (show 0<s.b from hs.1 1).ne'
    (fun p hp => (depth p hp).2.1)
  obtain ⟨c,hc⟩ := RectangleQuotientRank.int_cube (show 0<s.c from hs.1 2).ne'
    (fun p hp => (depth p hp).2.2.1)
  obtain ⟨d,hd⟩ := RectangleQuotientRank.int_cube (show 0<s.d from hs.1 3).ne'
    (fun p hp => (depth p hp).2.2.2)
  exact ⟨a,b,c,d,ha,hb,hc,hd⟩

/-- Equal cube classes and a cubical common divisor force both integers
to be cubes, including when either integer is negative. -/
private theorem cubes_of_join {X Y u v x y : ℤ} (Xn : X ≠ 0) (Yn : Y ≠ 0)
    (un : u ≠ 0) (vn : v ≠ 0) (xn : x ≠ 0) (yn : y ≠ 0)
    (edge : x^3*(u^3*X) = y^3*(v^3*Y))
    (cube : ∃ q : ℤ, (Int.gcd X Y : ℤ)=q^3) :
    (∃ a : ℤ, X=a^3) ∧ (∃ b : ℤ, Y=b^3) := by
  obtain ⟨q,hq⟩ := cube
  have dep (p : ℕ) (pr : p.Prime) : 3 ∣ padicValInt p X ∧ 3 ∣ padicValInt p Y := by
    let _ : Fact p.Prime := ⟨pr⟩
    have hg : padicValInt p (Int.gcd X Y : ℤ) = min (padicValInt p X) (padicValInt p Y) := by
      rw [padicValInt.of_nat,←Nat.factorization_def _ pr,Int.gcd_def,
        Nat.factorization_gcd (Int.natAbs_ne_zero.mpr Xn) (Int.natAbs_ne_zero.mpr Yn)]
      simp only [Finsupp.inf_apply,padicValInt,Nat.factorization_def _ pr]
    rw [hq,RectangleQuotientRank.val_pow] at hg
    have ev := congrArg (padicValInt p) edge
    rw [padicValInt.mul (pow_ne_zero _ xn) (mul_ne_zero (pow_ne_zero _ un) Xn),
      padicValInt.mul (pow_ne_zero _ yn) (mul_ne_zero (pow_ne_zero _ vn) Yn),
      padicValInt.mul (pow_ne_zero _ un) Xn,padicValInt.mul (pow_ne_zero _ vn) Yn,
      RectangleQuotientRank.val_pow,RectangleQuotientRank.val_pow,
      RectangleQuotientRank.val_pow,RectangleQuotientRank.val_pow] at ev
    omega
  exact ⟨RectangleQuotientRank.int_cube Xn (fun p hp => (dep p hp).1),
    RectangleQuotientRank.int_cube Yn (fun p hp => (dep p hp).2)⟩

def secondJoin (s : Shape) (e : Tie) : ℤ × ℤ :=
  match e with
  | .diagonal => (s.a+s.d,s.b+s.c)
  | .offDiagonal => (s.b-s.a,s.d-s.c)

private theorem signed_join_bound {s : Shape} {k : ℤ}
    (ku : k ∣ raw s .diagonal 0 0) (kv : k ∣ coefficient s .diagonal) :
    k.natAbs ∣ Int.gcd (s.a*s.b) (s.c*s.d) *
      Int.gcd (s.a+s.c) (s.b+s.d) * Int.gcd (s.a+s.d) (s.b+s.c) := by
  let R := s.a+s.c
  let C := s.b+s.d
  let J := s.a+s.d
  let K := s.b+s.c
  let M := R+C
  let L := Int.gcd (s.a*s.b) (s.c*s.d)
  let D := coefficient s .diagonal
  have bound : Int.gcd M (R*K) ∣ Int.gcd R C * Int.gcd J K := by
    have q := Nat.gcd_mul_right_dvd_mul_gcd M.natAbs R.natAbs K.natAbs
    rw [←Int.natAbs_mul] at q
    change Int.gcd M (R*K) ∣ Int.gcd M R * Int.gcd M K at q
    have r : Int.gcd M R = Int.gcd R C := by
      change Int.gcd (R+C) R = Int.gcd R C
      rw [Int.gcd_comm (R+C) R,add_comm R C,Int.gcd_add_self_right]
    have j : Int.gcd M K = Int.gcd J K := by
      have m : M = J+K := by dsimp [M,R,C,J,K]; ring
      rw [m,Int.gcd_comm (J+K) K,Int.gcd_add_self_right,Int.gcd_comm K J]
    rwa [r,j] at q
  have f : raw s .diagonal 0 0 = (s.a*s.b)*M := by rw [diagonal_factors]; rfl
  have near : k ∣ M*(s.a*s.b) := by simpa only [f,mul_comm (s.a*s.b) M] using ku
  have far : k ∣ M*(s.c*s.d) := by
    have e : M*(s.c*s.d) = M*(s.a*s.b)+D*M := by dsimp [D,coefficient]; ring
    rw [e]
    exact near.add (kv.mul_right _)
  have both : k ∣ (L:ℤ)*M := by
    have q := Int.dvd_coe_gcd near far
    have d : k ∣ (M.natAbs : ℤ)*(L:ℤ) := by simpa only [Int.gcd_mul_left,Nat.cast_mul] using q
    rcases Int.natAbs_eq M with h | h
    · rw [h]
      simpa only [mul_comm] using d
    · rw [h,mul_neg,dvd_neg]
      simpa only [mul_comm] using d
  have cross : k ∣ (L:ℤ)*(R*K) := by
    have e : (L:ℤ)*(R*K) = ((L:ℤ)*M)*s.c-D*L := by dsimp [D,M,R,C,K,coefficient]; ring
    rw [e]
    exact (both.mul_right _).sub (kv.mul_right _)
  have common := Int.dvd_coe_gcd both cross
  have common' : k ∣ ((L * Int.gcd M (R*K) : ℕ) : ℤ) := by
    simpa only [Int.gcd_mul_left,Int.natAbs_natCast] using common
  change k.natAbs ∣ L * Int.gcd R C * Int.gcd J K
  rw [mul_assoc]
  have nat : k.natAbs ∣ L * Int.gcd M (R*K) :=
    by simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr common'
  exact nat.trans (Nat.mul_dvd_mul_left L bound)

/-- The common cancellation in the nine numerators divides the product
of the opposite-corner content and both join contents. -/
theorem common_numerator_divisibility (s : Shape) (e : Tie) (k : ℤ)
    (kd : k ∣ coefficient s e) (kf : ∀ i j, k ∣ raw s e i j) :
    k.natAbs ∣ oppositeContent s e * Int.gcd (s.a+s.c) (s.b+s.d) *
      Int.gcd (secondJoin s e).1 (secondJoin s e).2 := by
  cases e
  · exact signed_join_bound (kf 0 0) kd
  · have a : k ∣ raw (reverseColumns s) .diagonal 0 0 := by
      rw [reversed_forms]
      exact kf 0 _
    have b : k ∣ coefficient (reverseColumns s) .diagonal := by
      rw [reversed_coefficient]
      exact kd
    have q := signed_join_bound a b
    have e1 : -s.d + -s.b = -(s.b+s.d) := by ring
    have e2 : s.a + -s.b = -(s.b-s.a) := by ring
    have e3 : -s.d+s.c = -(s.d-s.c) := by ring
    change k.natAbs ∣ Int.gcd (s.a * -s.d) (s.c * -s.b) *
      Int.gcd (s.a+s.c) (-s.d + -s.b) * Int.gcd (s.a + -s.b) (-s.d+s.c) at q
    rw [e1,e2,e3] at q
    simpa only [oppositeContent,secondJoin,mul_neg,Int.gcd_def,Int.natAbs_neg] using q

/-- The maximal common divisor is bounded by the same product. -/
theorem numerator_content_divisibility (s : Shape) (e : Tie) :
    Int.gcd (constant s e) (coefficient s e) ∣
      oppositeContent s e * Int.gcd (s.a+s.c) (s.b+s.d) *
        Int.gcd (secondJoin s e).1 (secondJoin s e).2 := by
  have hn := Int.gcd_dvd_left (constant s e) (coefficient s e)
  have hd := Int.gcd_dvd_right (constant s e) (coefficient s e)
  simpa only [Int.natAbs_natCast] using
    common_numerator_divisibility s e _ hd (fun i j => dvd_add hn (hd.mul_right (offset s i j)))

/-- Each of the nine raw numerators has cubical prime depth outside the
product of the three shape contents. -/
theorem numerator_depths {p : ℕ} [Fact p.Prime] {s : Shape} (hs : Admissible s)
    {g : Grid ℤ} (hg : g ∈ candidates) {G : ℤ} (Gp : 0 < G) (m : Matches s G g)
    {e : Tie} (h : Holds e g)
    (outside : ¬ (p : ℤ) ∣ ((oppositeContent s e * Int.gcd (s.a+s.c) (s.b+s.d) *
      Int.gcd (secondJoin s e).1 (secondJoin s e).2 : ℕ) : ℤ)) :
    ∀ i j, 3 ∣ padicValInt p (raw s e i j) := by
  obtain ⟨k,kn,kf,f⟩ := raw_scale hs hg Gp m h
  have kd : k ∣ coefficient s e := ⟨G, by simpa [mul_comm] using kf⟩
  have content := common_numerator_divisibility s e k kd (fun i j => ⟨g i j^3,f i j⟩)
  have hk : ¬ (p : ℤ) ∣ k := by
    intro hp
    apply outside
    apply hp.trans (Int.natAbs_dvd_natAbs.mp _)
    simpa only [Int.natAbs_natCast] using content
  intro i j
  have nz := (hg.1.2.1 i j).ne'
  rw [f,padicValInt.mul kn (pow_ne_zero _ nz),padicValInt.eq_zero_of_not_dvd hk,
    WholeSquareBlackboard.padicValInt_pow nz,zero_add]
  exact dvd_mul_right _ _

/-- In the cubical-gap case, each of the two join gcds must be noncubical.
In particular, coprimality at either join gives a Fermat(3) contradiction. -/
theorem join_contents_noncube {s : Shape} (hs : Admissible s)
    {g : Grid ℤ} (hg : g ∈ candidates) {G : ℤ} (Gp : 0 < G) (m : Matches s G g)
    {e : Tie} (h : Holds e g)
    (cubes : ∃ a b c d : ℤ, s.a=a^3 ∧ s.b=b^3 ∧ s.c=c^3 ∧ s.d=d^3) :
    (¬ ∃ z : ℤ, (Int.gcd (s.a+s.c) (s.b+s.d) : ℤ)=z^3) ∧
    (¬ ∃ z : ℤ, (Int.gcd (secondJoin s e).1 (secondJoin s e).2 : ℤ)=z^3) := by
  obtain ⟨a,b,c,d,ha,hb,hc,hd⟩ := cubes
  have ap : 0 < s.a := hs.1 0
  have bp : 0 < s.b := hs.1 1
  have cp : 0 < s.c := hs.1 2
  have dp : 0 < s.d := hs.1 3
  have pos_root {x q : ℤ} (hp : 0 < x) (h : x=q^3) : q ≠ 0 := by
    rintro rfl
    simp [h] at hp
  have an := pos_root ap ha
  have bn := pos_root bp hb
  have cn := pos_root cp hc
  have dn := pos_root dp hd
  have Rn := (add_pos ap cp).ne'
  have Cn := (add_pos bp dp).ne'
  have nz (i j : I) := (hg.1.2.1 i j).ne'
  have flt := fermatLastTheoremFor_iff_int.mp fermatLastTheoremThree
  have join_impossible {w x y : ℤ} (wn : w ≠ 0) (xn : x ≠ 0) (yn : y ≠ 0)
      (hx : w=x^3+y^3) (isCube : ∃ v : ℤ, w=v^3) : False := by
    obtain ⟨v,hv⟩ := isCube
    exact flt x y v xn yn (fun h => wn (by simp [hv,h])) (hx.symm.trans hv)
  have first {x y u v : ℤ} (xn : x ≠ 0) (yn : y ≠ 0) (un : u ≠ 0) (vn : v ≠ 0)
      (h : x^3*(u^3*(s.a+s.c)) = y^3*(v^3*(s.b+s.d))) :
      ¬ ∃ z : ℤ, (Int.gcd (s.a+s.c) (s.b+s.d) : ℤ)=z^3 := by
    intro hz
    exact join_impossible Rn an cn (by rw [←ha,←hc]) (cubes_of_join Rn Cn un vn xn yn h hz).1
  cases e
  · have ed := diagonal_edges hs hg Gp m h
    refine ⟨first (nz 1 0) (nz 2 1) dn an (by simpa only [←hd,←ha] using ed.1),?_⟩
    intro hz
    have Jn := (add_pos ap dp).ne'
    have Kn := (add_pos bp cp).ne'
    exact join_impossible Jn an dn (by rw [←ha,←hd])
      (cubes_of_join Jn Kn cn an (nz 1 0) (nz 1 2) (by rw [←hc,←ha]; exact ed.2.2.1) hz).1
  · have ed := off_diagonal_edges hs hg Gp m h
    refine ⟨first (nz 1 0) (nz 0 1) dn cn (by simpa only [←hd,←hc] using ed.1),?_⟩
    intro hz
    have Jn : s.b-s.a ≠ 0 := by
      intro z
      apply (show (0 : I) ≠ 1 by decide)
      exact (hs.2.2 (a₁ := 0) (a₂ := 1) (b₁ := 1) (b₂ := 0)
        (by change 0+s.b=s.a+0; omega)).1
    have Kn : s.d-s.c ≠ 0 := by
      intro z
      apply (show (1 : I) ≠ 2 by decide)
      exact (hs.2.2 (a₁ := 1) (a₂ := 2) (b₁ := 2) (b₂ := 1)
        (by change s.a+(s.b+s.d)=(s.a+s.c)+s.b; omega)).1
    have hcub := (cubes_of_join Jn Kn cn an (nz 1 2) (nz 1 0) (by rw [←hc,←ha]; exact ed.2.2.1) hz).1
    obtain ⟨v,hv⟩ := hcub
    exact flt a v b an (fun h => Jn (by simp [hv,h])) bn
      (by linear_combination -hv+hb-ha)

/-- Shape-only exclusion using coprimality of the opposite products
and a cubical common divisor at either of the two joins. -/
theorem not_of_coprime_of_cube_join {s : Shape} (hs : Admissible s)
    {g : Grid ℤ} (hg : g ∈ candidates) {G : ℤ} (Gp : 0 < G) (m : Matches s G g)
    {e : Tie} (h : Holds e g) (cop : oppositeContent s e = 1)
    (cube : (∃ z : ℤ, (Int.gcd (s.a+s.c) (s.b+s.d) : ℤ)=z^3) ∨
      ∃ z : ℤ, (Int.gcd (secondJoin s e).1 (secondJoin s e).2 : ℤ)=z^3) : False := by
  have j := join_contents_noncube hs hg Gp m h (cubes_of_opposite_coprime hs hg Gp m h cop)
  exact cube.elim j.1 j.2

#print axioms gap_depths
#print axioms cubes_of_opposite_coprime
#print axioms common_numerator_divisibility
#print axioms numerator_content_divisibility
#print axioms numerator_depths
#print axioms join_contents_noncube
#print axioms not_of_coprime_of_cube_join

end OMA.SemiMagicCubes.WholeSquareTieFactoredForms
