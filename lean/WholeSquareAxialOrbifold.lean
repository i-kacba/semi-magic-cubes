import WholeSquareArrangementCross
import CubeProgressions

/-! Valuations on the two axial pencils. The curve genus, Kummer geometry and
Faltings are external. -/
namespace OMA.SemiMagicCubes.WholeSquareAxialOrbifold

open ResearchClaims

def ratio (a b : ℚ) : ℚ := a/(a+b)
def tag (t : ℚ) : ℚ := t*(1-t)

theorem tag_formula {a b : ℚ} (hs : a+b ≠ 0) :
    tag (ratio a b) = (a/(a+b))*(b/(a+b)) := by
  unfold tag ratio
  rw [show 1-a/(a+b)=b/(a+b) by field_simp [hs]; ring]

theorem ratio_scale {a b d : ℚ} (hd : d ≠ 0) :
    ratio (d*a) (d*b) = ratio a b := by
  unfold ratio
  rw [← mul_add, mul_div_mul_left _ _ hd]

/-- Local intersection orders after removing the common content of the gaps. -/
def orders (p : ℕ) (a b : ℚ) : ℤ × ℤ × ℤ :=
  let e := min (padicValRat p a) (padicValRat p b)
  (padicValRat p a-e, padicValRat p b-e, padicValRat p (a+b)-e)

theorem orders_one_branch {p : ℕ} [Fact p.Prime] {a b : ℚ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hs : a+b ≠ 0) :
    ∃ k : ℤ, 0 ≤ k ∧
      (orders p a b = (k,0,0) ∨ orders p a b = (0,k,0) ∨ orders p a b = (0,0,k)) := by
  rcases lt_trichotomy (padicValRat p a) (padicValRat p b) with lt | eq | gt
  · have H := padicValRat.add_eq_min hs ha hb lt.ne
    exact ⟨_, sub_nonneg.mpr lt.le, Or.inr (Or.inl (by simp [orders,H,min_eq_left lt.le]))⟩
  · have H := padicValRat.min_le_padicValRat_add (p := p) hs
    refine ⟨padicValRat p (a+b)-padicValRat p b,?_ ,Or.inr (Or.inr ?_)⟩
    · simpa [eq, sub_nonneg] using H
    · unfold orders
      simp only [eq,min_self,sub_self]
  · have H := padicValRat.add_eq_min hs ha hb gt.ne'
    exact ⟨_,sub_nonneg.mpr gt.le,Or.inl (by simp [orders,H,min_eq_right gt.le])⟩

theorem tag_order {p : ℕ} [Fact p.Prime] {a b : ℚ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hs : a+b ≠ 0) :
    padicValRat p (tag (ratio a b)) =
      (orders p a b).1+(orders p a b).2.1-2*(orders p a b).2.2 := by
  rw [tag_formula hs,padicValRat.mul (div_ne_zero ha hs) (div_ne_zero hb hs),
    padicValRat.div ha hs,padicValRat.div hb hs]
  simp only [orders]
  ring

theorem product_order {p : ℕ} [Fact p.Prime] {x y : ℚ} (hx : x ≠ 0) (hy : y ≠ 0)
    (i j : ℤ) : padicValRat p (x^i*y^j) = i*padicValRat p x+j*padicValRat p y := by
  rw [padicValRat.mul (zpow_ne_zero _ hx) (zpow_ne_zero _ hy),padicValRat.zpow,padicValRat.zpow]

theorem ratio_order_zero_iff {p : ℕ} [Fact p.Prime] {x y : ℚ} (hx : x ≠ 0) (hy : y ≠ 0) :
    padicValRat p (x/y)%5=0 ↔ padicValRat p x%5=padicValRat p y%5 := by
  rw [padicValRat.div hx hy]
  omega

theorem branch_tag_residue (e : ℤ) : ((-2)*e)%5=0 ↔ e%5=0 := by omega

theorem same_tag_iff {t s : ℚ} : tag t=tag s ↔ t=s ∨ t+s=1 := by
  have f : tag t-tag s=(t-s)*(1-t-s) := by unfold tag; ring
  rw [← sub_eq_zero,f,mul_eq_zero]
  constructor
  · rintro (e|e)
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rintro (e|e)
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)

def commonTwistPair (u : ℚ) : ℚ × ℚ :=
  let s := (u-32)/(u^2-32)
  (u*s,s)

/-- Cancellation of the mixed fifth twist also occurs off the two
curves where the tag values are equal. -/
theorem common_twist_pair {u : ℚ} (hu : 32 < u) :
    let (t,s) := commonTwistPair u
    0<t ∧ t<1 ∧ 0<s ∧ s<1 ∧ tag t=2^5*tag s ∧ tag t≠tag s := by
  have up : 0 < u := by linarith
  have cmp := mul_pos (sub_pos.mpr hu) up
  have den : 0 < u^2-32 := by nlinarith only [cmp,hu]
  let s := (u-32)/(u^2-32)
  have sp : 0 < s := div_pos (sub_pos.mpr hu) den
  have sl : s < 1 := (div_lt_one den).mpr (by nlinarith only [cmp,hu])
  have tl : u*s < 1 := by
    dsimp [s]
    rw [←mul_div_assoc]
    exact (div_lt_one den).mpr (by nlinarith only [hu])
  have eq : tag (u*s)=2^5*tag s := by
    dsimp [tag,s]
    field_simp [den.ne']
    ring
  refine ⟨mul_pos up sp,tl,sp,sl,eq,?_⟩
  have tpos : 0 < tag s := mul_pos sp (sub_pos.mpr sl)
  intro h
  change tag (u*s)=tag s at h
  linarith only [tpos,eq,h]

theorem twist_hyperelliptic (t w c : ℚ) :
    c*w^5=tag t ↔ (2*t-1)^2=1-4*c*w^5 := by
  unfold tag
  constructor <;> intro H <;> nlinarith only [H]

theorem cube_axis_not_half {x y z : ℚ} (hx : 0 < x) (hxy : x < y) (hyz : y < z) :
    ratio (y^3-x^3) (z^3-y^3) ≠ 1/2 := by
  intro h
  have mo : StrictMono (fun u : ℚ => u^3) := Odd.strictMono_pow (by decide : Odd 3)
  have hsum : (y^3-x^3)+(z^3-y^3) ≠ 0 := (add_pos (sub_pos.mpr (mo hxy)) (sub_pos.mpr (mo hyz))).ne'
  rw [ratio, div_eq_iff hsum] at h
  apply CubeProgressions.no_positive_rational_cube_progression hx hxy hyz
  linarith only [h]

private theorem nat_fifth {a : ℕ} (ha : a ≠ 0) (h : ∀ p, 5 ∣ a.factorization p) :
    ∃ c : ℕ, a = c^5 := by
  let f := a.factorization.mapRange (· / 5) (Nat.zero_div 5)
  refine ⟨f.prod (· ^ ·),?_⟩
  have hf : ∀ p ∈ f.support, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors (Finsupp.support_mapRange hp)
  apply Nat.eq_of_factorization_eq ha (by simp [f])
  intro p
  rw [Nat.factorization_pow, Nat.prod_pow_factorization_eq_self hf]
  simp [f,Nat.mul_div_cancel' (h p)]

theorem reduced_fifth_powers {a b : ℕ} (a0 : 0 < a) (b0 : 0 < b) (cop : a.Coprime b)
    (h : ∀ p, p.Prime → padicValRat p (tag (ratio a b))%5=0) :
    ∃ x y z : ℕ, a=x^5 ∧ b=y^5 ∧ a+b=z^5 := by
  have D (p : ℕ) : 5 ∣ a.factorization p ∧ 5 ∣ b.factorization p ∧ 5 ∣ (a+b).factorization p := by
    by_cases pp : p.Prime
    · let : Fact p.Prime := ⟨pp⟩
      have an : (a : ℚ) ≠ 0 := by exact_mod_cast a0.ne'
      have bn : (b : ℚ) ≠ 0 := by exact_mod_cast b0.ne'
      have sn : (a : ℚ)+b ≠ 0 := by positivity
      have vs := tag_order (p := p) an bn sn
      obtain ⟨k,_,kb⟩ := orders_one_branch (p := p) an bn sn
      have gc : (a.gcd b).factorization p = 0 := by rw [cop.gcd_eq_one]; simp
      rw [Nat.factorization_gcd a0.ne' b0.ne'] at gc
      change min (a.factorization p) (b.factorization p) = 0 at gc
      have ord : orders p a b = ((a.factorization p : ℤ), (b.factorization p : ℤ),
          ((a+b).factorization p : ℤ)) := by
        unfold orders
        rw [← Nat.cast_add]
        simp only [padicValRat.of_nat, ← Nat.factorization_def _ pp, ← Nat.cast_min, gc,
          Nat.cast_zero,sub_zero]
      rw [ord] at vs kb
      have H := h p pp
      rw [vs] at H
      change ((a.factorization p : ℤ)+(b.factorization p : ℤ)-2*((a+b).factorization p : ℤ))%5=0 at H
      rcases kb with kq | kq | kq <;> simp only [Prod.mk.injEq] at kq <;> omega
    · simp [Nat.factorization_eq_zero_of_not_prime _ pp]
  obtain ⟨x,hx⟩ := nat_fifth a0.ne' (fun p => (D p).1)
  obtain ⟨y,hy⟩ := nat_fifth b0.ne' (fun p => (D p).2.1)
  obtain ⟨z,hz⟩ := nat_fifth (Nat.add_pos_left a0 b).ne' (fun p => (D p).2.2)
  exact ⟨x,y,z,hx,hy,hz⟩

theorem some_bad_prime (fermatFive : ∀ x y z : ℕ, x≠0 → y≠0 → z≠0 → x^5+y^5≠z^5)
    {a b : ℕ} (a0 : 0 < a) (b0 : 0 < b) (cop : a.Coprime b) :
    ∃ p, p.Prime ∧ padicValRat p (tag (ratio a b))%5≠0 := by
  by_contra! h
  obtain ⟨x,y,z,hx,hy,hz⟩ := reduced_fifth_powers a0 b0 cop h
  have nz {u v : ℕ} (p : 0 < u) (eq : u=v^5) : v≠0 := by
    rintro rfl
    simp at eq
    omega
  exact fermatFive x y z (nz a0 hx) (nz b0 hy) (nz (Nat.add_pos_left a0 b) hz)
    (by rw [← hx,← hy,← hz])

/-- A prime in both raw contents is absent from every root of a primitive grid. -/
theorem common_content_root_unit {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) {p : ℕ} (hp : p.Prime)
    (h : ∀ j, (p:ℤ) ∣ g 0 j^3-g 0 0^3) (v : ∀ i, (p:ℤ) ∣ g i 0^3-g 0 0^3) :
    ∀ i j, ¬ (p:ℤ) ∣ g i j := by
  have all (i j : Fin 3) : (p:ℤ) ∣ g i j^3-g 0 0^3 := by
    have eq := AxialSearch.rectangle hg i 0 j 0
    rw [show g i j^3-g 0 0^3=(g i 0^3-g 0 0^3)+(g 0 j^3-g 0 0^3) by linarith only [eq]]
    exact dvd_add (v i) (h j)
  intro i j d
  have pp := Nat.prime_iff_prime_int.mp hp
  have z : (p:ℤ) ∣ g 0 0^3 := by
    simpa only [sub_sub_cancel] using dvd_sub (dvd_pow d (by decide : 3 ≠ 0)) (all i j)
  exact prim p hp (fun k l => pp.dvd_of_dvd_pow (n := 3)
    (by simpa only [sub_add_cancel] using dvd_add (all k l) z))

#print axioms tag_formula
#print axioms ratio_scale
#print axioms orders_one_branch
#print axioms tag_order
#print axioms product_order
#print axioms ratio_order_zero_iff
#print axioms branch_tag_residue
#print axioms same_tag_iff
#print axioms common_twist_pair
#print axioms twist_hyperelliptic
#print axioms cube_axis_not_half
#print axioms reduced_fifth_powers
#print axioms some_bad_prime
#print axioms common_content_root_unit

end OMA.SemiMagicCubes.WholeSquareAxialOrbifold

