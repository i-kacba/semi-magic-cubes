import WholeSquareAnyRectangleProduct

/-! Cyclotomic forms with a prescribed splitting condition on every support prime. -/
namespace OMA.SemiMagicCubes.WholeSquareCyclotomicRectangleProduct
open ResearchClaims WholeSquarePrimitiveFiniteness
open WholeSquareAnyRectangleProduct (Chart omitted value hit finite_levels)
open WholeSquareCornerComplementProduct (level)
open WholeSquareShiftFinitenessBridge (SmoothSexticFiniteness points no_multiple_root)

def base {R : Type*} [CommRing R] (z : R) := z^6-z^3+1
def phi {R : Type*} [CommRing R] (k : ℕ) (q : R) := base ((q^(3^k))^2)
def form {R : Type*} [CommRing R] (k : ℕ) (a b : R) :=
  let A := a^(3^k)
  let B := b^(3^k)
  A^12-A^6*B^6+B^12

theorem positive (z : ℚ) : 0<base z := by
  dsimp [base]
  nlinarith [sq_nonneg (2*z^3-1)]

theorem homogeneous {K : Type*} [Field K] (k : ℕ) (a b : K) (bn : b≠0) :
    form k a b = phi k (a/b)*((b^(3^k))^4)^3 := by
  simp only [form,phi,base,div_pow]
  field_simp [bn]

theorem marked {d w z : ℚ} (dn : d≠0) (zn : z≠0) (eq : base z=d*w^3) :
    let x := w/z
    let y := (z^3-z⁻¹^3)/d
    (x,y)∈points (2/d) (-3/d^2) ∧ (1+d*x^3+d*y)/2=z^3 := by
  dsimp only
  have sm : 1+d*(w/z)^3=z^3+z⁻¹^3 := by
    unfold base at eq
    field_simp [zn]
    linear_combination -eq
  have sq : (z^3-z⁻¹^3)^2=(1+d*(w/z)^3)^2-4 := by
    rw [sm]
    field_simp [zn]
    ring
  constructor
  · change ((z^3-z⁻¹^3)/d)^2=(w/z)^6+2/d*(w/z)^3+-3/d^2
    field_simp [dn,zn] at sq ⊢
    linear_combination sq
  · rw [sm,mul_div_cancel₀ _ dn]
    ring

theorem base_levels (F : SmoothSexticFiniteness) {d : ℚ} (dn : d≠0) :
    {z : ℚ | ∃ w : ℚ, base z=d*w^3}.Finite := by
  have bn : -3/d^2≠0 := div_ne_zero (by norm_num) (pow_ne_zero _ dn)
  have disc : (2/d)^2≠4*(-3/d^2) := by
    intro e
    field_simp [dn] at e
    linarith
  have fp := F (2/d) (-3/d^2) (no_multiple_root (by exact_mod_cast bn) (by exact_mod_cast disc))
  let recover (p : ℚ × ℚ) := (1+d*p.1^3+d*p.2)/2
  apply Set.Finite.of_injOn (f:=fun z : ℚ => z^3) (ht:=(fp.image recover).insert 0)
  · rintro z ⟨w,eq⟩
    by_cases zero : z=0
    · left; simp [zero]
    · have h := marked dn zero eq
      exact Or.inr ⟨_,h.1,h.2⟩
  · exact (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).injective.injOn

theorem common_levels (F : SmoothSexticFiniteness) (k : ℕ) {d : ℚ} (dn : d≠0) :
    {q : ℚ | ∃ w : ℚ, phi k q=d*w^3}.Finite := by
  let f (q : ℚ) := (q^(3^k))^2
  have fibre (b : ℚ) : {q : ℚ | f q=b}.Finite := by
    by_cases ex : ∃ t, f t=b
    · obtain ⟨t,et⟩ := ex
      apply ((Set.finite_singleton (-t)).insert t).subset
      intro q hq
      have e : (q^2)^(3^k)=(t^2)^(3^k) := by
        simpa [f,pow_right_comm q 2 (3^k),pow_right_comm t 2 (3^k)] using
          (show f q=f t from hq.trans et.symm)
      have sq := (Odd.strictMono_pow (R:=ℚ) ((by decide : Odd (3:ℕ)).pow : Odd (3^k))).injective e
      exact sq_eq_sq_iff_eq_or_eq_neg.mp sq
    · exact Set.finite_empty.subset (fun q hq => (ex ⟨q,hq⟩).elim)
  apply ((base_levels F dn).biUnion fun b _ => fibre b).subset
  rintro q ⟨w,e⟩
  exact Set.mem_iUnion₂.mpr ⟨f q,⟨w,e⟩,rfl⟩

def menu (k : ℕ) (D : Set ℚ) : Set ℚ := {q | ∃ d ∈ D, d≠0 ∧ ∃ w : ℚ, phi k q=d*w^3}

theorem finite_iff_cyclotomic (F : SmoothSexticFiniteness) (k : ℕ) :
    candidates.Finite ↔ ∃ D : Set ℚ, D.Finite ∧ ∀ g∈candidates, hit (menu k D) g := by
  constructor
  · intro finite
    let o : Chart := (1,1)
    let p : Chart := (Equiv.swap 1 2,Equiv.swap 1 2)
    let z (g : Grid ℤ) := phi k (level (value g o) (value g p))
    refine ⟨z '' candidates,finite.image _,?_⟩
    intro g hg
    exact ⟨o,p,by decide,_,⟨g,hg,rfl⟩,(positive _).ne',1,by simp [z]⟩
  · rintro ⟨D,fd,hitD⟩
    have fl : (menu k D).Finite := by
      apply ((fd.subset Set.inter_subset_left : (D ∩ {d : ℚ | d≠0}).Finite).biUnion
        fun d hd => common_levels F k hd.2).subset
      rintro q ⟨d,hd,dn,w,e⟩
      exact Set.mem_iUnion₂.mpr ⟨d,⟨hd,dn⟩,w,e⟩
    exact (finite_levels F fl).subset (fun g hg => ⟨hg,hitD g hg⟩)

private theorem base_two : ∀ t : ZMod 2, base (t^2)≠0 := by decide +kernel
private theorem base_three : ∀ t : ZMod 3, base (t^2)≠0 := by decide +kernel

theorem support {p : ℕ} [hp : Fact p.Prime] (k : ℕ) (x : ZMod p) (e : phi k x=0) :
    4*3^(k+2) ∣ p-1 := by
  have two : p≠2 := by
    rintro rfl
    exact base_two _ e
  have three : p≠3 := by
    rintro rfl
    exact base_three _ e
  have : Fact (2<p) := ⟨lt_of_le_of_ne hp.out.two_le two.symm⟩
  have xnz : x≠0 := by
    rintro rfl
    simp [phi,base,zero_pow (show 3^k≠0 by positivity)] at e
  let z := (x^(3^k))^6
  have eq : z^2-z+1=0 := by
    change ((x^(3^k))^2)^6-((x^(3^k))^2)^3+1=0 at e
    dsimp [z]
    linear_combination e
  have cube : z^3=-1 := by linear_combination (z+1)*eq
  have sn : z^2≠1 := by
    intro h
    have ze : z=2 := by linear_combination h-eq
    rw [ze] at h
    have zp : ((3:ℕ):ZMod p)=0 := by linear_combination h
    exact three (((Nat.dvd_prime Nat.prime_three).mp ((ZMod.natCast_eq_zero_iff 3 p).mp zp)).resolve_left hp.out.ne_one)
  have ex (a b : ℕ) : (x^a)^(3^(k+b)) = (x^(3^k))^(a*3^b) := by
    simp only [←pow_mul,pow_add]
    congr 1
    ring
  have h3 : orderOf (x^4)=3^(k+2) := by
    apply orderOf_eq_prime_pow (p:=3) (n:=k+1)
    · rw [ex 4 1]
      simpa [z,←pow_mul,Nat.mul_assoc] using sn
    · rw [ex 4 2]
      calc
        (x^(3^k))^(4*3^2) = (z^3)^2 := by simp [z,←pow_mul,Nat.mul_assoc]
        _ = 1 := by rw [cube]; norm_num
  have neg : (x^(3^(k+2)))^2=-1 := by
    calc
      _ = z^3 := by simp only [z,←pow_mul,pow_add]; congr 1; ring
      _ = -1 := cube
  have h4 : orderOf (x^(3^(k+2)))=4 := by
    apply orderOf_eq_prime_pow (p:=2) (n:=1)
    · simpa only [pow_one,neg] using (ZMod.neg_one_ne_one (n:=p))
    · calc
        _ = ((x^(3^(k+2)))^2)^2 := by ring
        _ = 1 := by rw [neg]; norm_num
  have d3 := ZMod.orderOf_dvd_card_sub_one (pow_ne_zero 4 xnz)
  have d4 := ZMod.orderOf_dvd_card_sub_one (pow_ne_zero (3^(k+2)) xnz)
  rw [h3] at d3
  rw [h4] at d4
  exact ((by decide : Nat.Coprime 4 3).pow_right _).mul_dvd_of_dvd_of_dvd d4 d3

theorem homogeneous_support {p : ℕ} [Fact p.Prime] (k : ℕ) (a b : ZMod p)
    (cop : ¬(a=0 ∧ b=0)) (vanish : form k a b=0) : 4*3^(k+2) ∣ p-1 := by
  have bn : b≠0 := by
    intro zero
    have an : a≠0 := fun h => cop ⟨h,zero⟩
    simp [form,zero,zero_pow (show 3^k≠0 by positivity),an] at vanish
  apply support k (a/b)
  rw [homogeneous k a b bn] at vanish
  exact (mul_eq_zero.mp vanish).resolve_right (by positivity)

/-- The exponent may vary without an upper bound: a rational root of any
positive integral order has height at most the height of its power. -/
theorem variable_powers (t : ℚ) :
    {q : ℚ | ∃ n : ℕ, n≠0 ∧ q^n=t}.Finite := by
  apply (NumberField.finite_setOfPred_mulHeight₁_le ℚ (Height.mulHeight₁ t)).subset
  rintro q ⟨n,hn,rfl⟩
  change Height.mulHeight₁ q ≤ Height.mulHeight₁ (q^n)
  rw [Height.mulHeight₁_pow]
  exact le_self_pow₀ (Height.one_le_mulHeight₁ q) hn

theorem finite_adaptive_levels (F : SmoothSexticFiniteness) {D : Set ℚ} (fd : D.Finite) :
    (⋃ k : ℕ, menu k D).Finite := by
  let T := ⋃ d∈D ∩ {d : ℚ | d≠0}, {z : ℚ | ∃ w : ℚ, base z=d*w^3}
  have ft : T.Finite := (fd.subset Set.inter_subset_left).biUnion fun d hd => base_levels F hd.2
  apply (ft.biUnion fun z _ => variable_powers z).subset
  intro q hq
  obtain ⟨k,d,hd,dn,w,e⟩ := Set.mem_iUnion.mp hq
  let z := (q^(3^k))^2
  have hz : z∈T := Set.mem_iUnion₂.mpr ⟨d,⟨hd,dn⟩,w,e⟩
  exact Set.mem_iUnion₂.mpr ⟨z,hz,3^k*2,by positivity,pow_mul q _ _⟩

theorem finite_iff_adaptive (F : SmoothSexticFiniteness) :
    candidates.Finite ↔ ∃ D : Set ℚ, D.Finite ∧
      ∀ g∈candidates, hit (⋃ k : ℕ, menu k D) g := by
  constructor
  · intro finite
    obtain ⟨D,fd,all⟩ := (finite_iff_cyclotomic F 0).mp finite
    refine ⟨D,fd,?_⟩
    intro g hg
    obtain ⟨o,p,ne,h⟩ := all g hg
    exact ⟨o,p,ne,Set.mem_iUnion.mpr ⟨0,h⟩⟩
  · rintro ⟨D,fd,all⟩
    exact (finite_levels F (finite_adaptive_levels F fd)).subset fun g hg => ⟨hg,all g hg⟩

/-- The integer used in the test, evaluated on the uniquely reduced fraction. -/
def integerValue (k : ℕ) (q : ℚ) : ℤ := form k q.num (q.den : ℤ)

theorem integer_support {p : ℕ} [Fact p.Prime] (k : ℕ) (q : ℚ)
    (dvd : (p:ℤ) ∣ integerValue k q) : 4*3^(k+2) ∣ p-1 := by
  have cop : IsCoprime q.num (q.den:ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr (by simpa using q.reduced)
  obtain ⟨u,v,bez⟩ := cop
  apply homogeneous_support k (q.num : ZMod p) (q.den : ZMod p)
  · rintro ⟨hn,hd⟩
    have ze : (u:ZMod p)*q.num+(v:ZMod p)*q.den=1 := by
      simpa using congrArg (Int.castRingHom (ZMod p)) bez
    simp [hn,hd] at ze
  · have ze := (ZMod.intCast_zmod_eq_zero_iff_dvd (integerValue k q) p).mpr dvd
    simpa [integerValue,form] using ze

theorem integer_class (k : ℕ) (q d : ℚ) :
    (∃ w : ℚ, (integerValue k q:ℚ)=d*w^3) ↔ ∃ w : ℚ, phi k q=d*w^3 := by
  let t : ℚ := ((q.den:ℚ)^(3^k))^4
  have dn : (q.den:ℚ)≠0 := by exact_mod_cast q.den_nz
  have tn : t≠0 := pow_ne_zero _ (pow_ne_zero _ dn)
  have h : (integerValue k q:ℚ)=phi k q*t^3 := by
    have e := homogeneous k (q.num:ℚ) (q.den:ℚ) dn
    rw [Rat.num_div_den] at e
    simpa [integerValue,form,t] using e
  constructor
  · rintro ⟨w,e⟩
    refine ⟨w/t,?_⟩
    rw [h] at e
    field_simp [tn]
    exact e
  · rintro ⟨w,e⟩
    exact ⟨w*t,by rw [h,e,mul_pow,mul_assoc]⟩

#print axioms positive
#print axioms homogeneous
#print axioms marked
#print axioms base_levels
#print axioms common_levels
#print axioms finite_iff_cyclotomic
#print axioms support
#print axioms homogeneous_support
#print axioms variable_powers
#print axioms finite_adaptive_levels
#print axioms finite_iff_adaptive
#print axioms integer_support
#print axioms integer_class
end OMA.SemiMagicCubes.WholeSquareCyclotomicRectangleProduct
