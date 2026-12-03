import WholeSquareRootStepProduct
import WholeSquareCoupledSecants

/-! Effective primitive height from reduced opposite-edge root increments. -/
namespace OMA.SemiMagicCubes.WholeSquareParallelStepHeight

open ResearchClaims WholeSquarePrimitiveFiniteness

def stepGcd (h k : ℤ) : ℤ := Int.gcd h k
def numerator (h k : ℤ) := h / stepGcd h k

def weight (a b c z : ℤ) :=
  numerator (b-a) (z-c) * numerator (c-a) (z-b)

def content (a b c z : ℤ) : ℤ :=
  Int.gcd (Int.gcd (stepGcd (b-a) (z-c)) (stepGcd (c-a) (z-b)) : ℤ) z

private theorem multiple (h k : ℤ) : h = stepGcd h k * numerator h k := by
  unfold numerator
  exact (Int.mul_ediv_cancel' (Int.gcd_dvd_left h k)).symm

private theorem members (a b c z : ℤ) :
    content a b c z ∣ z ∧ content a b c z ∣ b ∧
    content a b c z ∣ c ∧ content a b c z ∣ a := by
  let G := content a b c z
  have zz : G ∣ z := Int.gcd_dvd_right _ _
  have g : G ∣ (Int.gcd (stepGcd (b-a) (z-c)) (stepGcd (c-a) (z-b)) : ℤ) :=
    Int.gcd_dvd_left _ _
  have h := g.trans (Int.gcd_dvd_left _ _)
  have v := g.trans (Int.gcd_dvd_right _ _)
  have bb := dvd_sub zz (v.trans (Int.gcd_dvd_right (c-a) (z-b)))
  have cc := dvd_sub zz (h.trans (Int.gcd_dvd_right (b-a) (z-c)))
  have b' : G ∣ b := by simpa using bb
  exact ⟨zz,b',by simpa using cc,by simpa using dvd_sub b' (h.trans (Int.gcd_dvd_left (b-a) (z-c)))⟩

private theorem content_pos (a b c z : ℤ) (zp : 0<z) : 0<content a b c z := by
  unfold content
  exact_mod_cast Int.gcd_pos_of_ne_zero_right _ zp.ne'

theorem dvd_content_iff {d a b c z : ℤ} :
    d ∣ content a b c z ↔ d ∣ a ∧ d ∣ b ∧ d ∣ c ∧ d ∣ z := by
  constructor
  · intro h
    obtain ⟨hz,hb,hc,ha⟩ := members a b c z
    exact ⟨h.trans ha,h.trans hb,h.trans hc,h.trans hz⟩
  · rintro ⟨ha,hb,hc,hz⟩
    exact Int.dvd_coe_gcd (Int.dvd_coe_gcd
      (Int.dvd_coe_gcd (dvd_sub hb ha) (dvd_sub hz hc))
      (Int.dvd_coe_gcd (dvd_sub hc ha) (dvd_sub hz hb))) hz

private theorem primitive_bound {a b c z U V h v : ℤ}
    (ap : 0<a) (ab : a<b) (ac : a<c) (bz : b<z)
    (cube : a^3+z^3=b^3+c^3)
    (up : 0<U) (vp : 0<V) (h0 : b-a=U*h) (v0 : c-a=V*v)
    (h1 : U∣z-c) (v1 : V∣z-b) (unit : IsCoprime (Int.gcd U V : ℤ) z) :
    z < 2*h*v := by
  have div := WholeSquareRootStepProduct.rectangle_product cube ⟨h,h0⟩ h1 ⟨v,v0⟩ v1 unit
  have small := Int.le_of_dvd (mixed_difference_pos _ _ _ _ ap ab ac cube) div
  have hlt := WholeSquareCoupledSecants.rectangle_mixed_upper ap ab ac bz cube
  have bound := (mul_le_mul_of_nonneg_left small (ap.trans (ab.trans bz)).le).trans_lt hlt
  rw [h0,v0] at bound
  apply (mul_lt_mul_iff_right₀ (mul_pos up vp)).mp
  calc U*V*z = z*(U*V) := by ring
       _ < 2*(U*h*(V*v)) := bound
       _ = U*V*(2*h*v) := by ring

/-- The nonprimitive factor in a single corner is exactly its common content. -/
theorem rectangle_bound {a b c z : ℤ} (ap : 0<a) (ab : a<b) (ac : a<c) (bz : b<z)
    (cube : a^3+z^3=b^3+c^3) :
    z < 2*content a b c z*weight a b c z := by
  let G := content a b c z
  let A := stepGcd (b-a) (z-c)
  let B := stepGcd (c-a) (z-b)
  have gp : 0<G := content_pos _ _ _ _ (ap.trans (ab.trans bz))
  have gAB : G ∣ (Int.gcd A B : ℤ) := Int.gcd_dvd_left _ _
  obtain ⟨U,hU⟩ := gAB.trans (Int.gcd_dvd_left A B)
  obtain ⟨V,hV⟩ := gAB.trans (Int.gcd_dvd_right A B)
  obtain ⟨dz,db,dc,da⟩ := members a b c z
  obtain ⟨z',ez⟩ := dz
  obtain ⟨a',ea⟩ := da
  obtain ⟨b',eb⟩ := db
  obtain ⟨c',ec⟩ := dc
  change z=G*z' at ez
  change a=G*a' at ea
  change b=G*b' at eb
  change c=G*c' at ec
  have unit : IsCoprime (Int.gcd U V : ℤ) z' := by
    apply RationalGapDenominator.isCoprime_of_primes
    intro p hp pu pz
    have common {s t : ℤ} (eq : s=G*t) (d : (p:ℤ)∣t) : G*(p:ℤ)∣s :=
      eq ▸ mul_dvd_mul (dvd_refl G) d
    have big : G*(p:ℤ) ∣ G := Int.dvd_coe_gcd
      (Int.dvd_coe_gcd (common hU (pu.trans (Int.gcd_dvd_left U V)))
        (common hV (pu.trans (Int.gcd_dvd_right U V)))) (common ez pz)
    have h := Int.le_of_dvd gp big
    have lt : (1:ℤ)<p := by exact_mod_cast hp.one_lt
    nlinarith only [h, mul_pos gp (sub_pos.mpr lt)]
  have scale {x y : ℤ} (eq : G*x=G*y) : x=y := mul_left_cancel₀ gp.ne' eq
  have hz {x y u v : ℤ} (ex : x=G*u) (ey : y=G*v) (h : x<y) : u<v :=
    (mul_lt_mul_iff_right₀ gp).mp (ex ▸ ey ▸ h)
  have cub' : a'^3+z'^3=b'^3+c'^3 := by
    apply mul_left_cancel₀ (pow_ne_zero 3 gp.ne')
    rw [ea,eb,ec,ez] at cube
    linear_combination cube
  have hA : 0<A := Int.natCast_pos.mpr
    (Int.gcd_pos_of_ne_zero_left (z-c) (sub_ne_zero.mpr ab.ne'))
  have hB : 0<B := Int.natCast_pos.mpr
    (Int.gcd_pos_of_ne_zero_left (z-b) (sub_ne_zero.mpr ac.ne'))
  have hu : b'-a'=U*numerator (b-a) (z-c) := by
    apply scale
    linear_combination (multiple (b-a) (z-c)) - eb + ea + (numerator (b-a) (z-c))*hU
  have hv : c'-a'=V*numerator (c-a) (z-b) := by
    apply scale
    linear_combination (multiple (c-a) (z-b)) - ec + ea + (numerator (c-a) (z-b))*hV
  obtain ⟨i,hi⟩ := Int.gcd_dvd_right (b-a) (z-c)
  obtain ⟨j,hj⟩ := Int.gcd_dvd_right (c-a) (z-b)
  change z-c=A*i at hi
  change z-b=B*j at hj
  have x : U ∣ z'-c' := by
    refine ⟨i,scale ?_⟩
    linear_combination hi - ez + ec + i*hU
  have y : V ∣ z'-b' := by
    refine ⟨j,scale ?_⟩
    linear_combination hj - ez + eb + j*hV
  have pos' : 0<a' := pos_of_mul_pos_right (ea ▸ ap) gp.le
  have u' : 0<U := pos_of_mul_pos_right (hU ▸ hA) gp.le
  have v' : 0<V := pos_of_mul_pos_right (hV ▸ hB) gp.le
  have claim := primitive_bound pos' (hz ea eb ab) (hz ea ec ac) (hz eb ez bz) cub'
    u' v' hu hv x y unit
  change z < 2*G*(numerator (b-a) (z-c)*numerator (c-a) (z-b))
  calc
    z = G*z' := ez
    _ < G*(2*numerator (b-a) (z-c)*numerator (c-a) (z-b)) :=
      mul_lt_mul_of_pos_left claim gp
    _ = _ := by ring

def gridWeight (g : Grid ℤ) (i j : Fin 3) := weight (g i j) (g i 2) (g 2 j) (g 2 2)
def gridContent (g : Grid ℤ) (i j : Fin 3) := content (g i j) (g i 2) (g 2 j) (g 2 2)

/-- The union contains the two full axes through the largest root. -/
theorem complementary_contents {g : Grid ℤ} (hg : g∈candidates) {i k j l : Fin 3}
    (rows : ∀ t, t=i ∨ t=k ∨ t=2) (cols : ∀ t, t=j ∨ t=l ∨ t=2) :
    IsCoprime (gridContent g i j) (gridContent g k l) := by
  apply RationalGapDenominator.isCoprime_of_primes
  intro p hp h1 h2
  obtain ⟨z1,b1,c1,_⟩ := members (g i j) (g i 2) (g 2 j) (g 2 2)
  obtain ⟨_,b2,c2,_⟩ := members (g k l) (g k 2) (g 2 l) (g 2 2)
  have dz := h1.trans z1
  have dh (t : Fin 3) : (p:ℤ) ∣ g t 2 := by
    rcases rows t with rfl|rfl|rfl
    exacts [h1.trans b1,h2.trans b2,dz]
  have dv (t : Fin 3) : (p:ℤ) ∣ g 2 t := by
    rcases cols t with rfl|rfl|rfl
    exacts [h1.trans c1,h2.trans c2,dz]
  apply hg.2 p hp
  intro u v
  apply (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow (n:=3)
  have eq : g u v^3 = g 2 v^3+g u 2^3-g 2 2^3 := by
    linarith only [AxialSearch.rectangle hg.1 u 2 v 2]
  rw [eq]
  exact dvd_sub (dvd_add ((dv v).trans (dvd_pow_self _ (by decide)))
    ((dh u).trans (dvd_pow_self _ (by decide)))) (dz.trans (dvd_pow_self _ (by decide)))

private theorem corner_bound {g : Grid ℤ} (hg : g∈candidates) {i j : Fin 3}
    (hi : i<2) (hj : j<2) : g 2 2<2*gridContent g i j*gridWeight g i j := by
  apply rectangle_bound (hg.1.2.1 i j) (hg.1.2.2.1 i hj) (hg.1.2.2.2.1 j hi)
    (hg.1.2.2.2.1 2 hi)
  linarith only [AxialSearch.rectangle hg.1 i 2 j 2]

theorem grid_bound {g : Grid ℤ} (hg : g∈candidates) {i k j l : Fin 3}
    (hi : i<2) (hk : k<2) (hj : j<2) (hl : l<2)
    (rows : ∀ t, t=i ∨ t=k ∨ t=2) (cols : ∀ t, t=j ∨ t=l ∨ t=2) :
    g 2 2 < 4*gridWeight g i j*gridWeight g k l := by
  have h := corner_bound hg hi hj
  have h' := corner_bound hg hk hl
  have zp := hg.1.2.1 2 2
  have a := content_pos (g i j) (g i 2) (g 2 j) _ zp
  have b := content_pos (g k l) (g k 2) (g 2 l) _ zp
  change 0<gridContent g i j at a
  change 0<gridContent g k l at b
  have g1 := (members (g i j) (g i 2) (g 2 j) (g 2 2)).1
  have g2 := (members (g k l) (g k 2) (g 2 l) (g 2 2)).1
  have le := Int.le_of_dvd zp ((complementary_contents hg rows cols).mul_dvd g1 g2)
  have pw : 0<gridWeight g i j := pos_of_mul_pos_right (zp.trans h) (by positivity)
  have pw' : 0<gridWeight g k l := pos_of_mul_pos_right (zp.trans h') (by positivity)
  have prod := mul_lt_mul_of_pos_right h zp
  have prod' := mul_lt_mul_of_pos_left h' (zp.trans h)
  apply (mul_lt_mul_iff_right₀ zp).mp
  calc
    g 2 2*(g 2 2) < (2*gridContent g i j*gridWeight g i j)*(2*gridContent g k l*gridWeight g k l) := prod.trans prod'
    _ = (gridContent g i j*gridContent g k l)*(4*gridWeight g i j*gridWeight g k l) := by ring
    _ ≤ g 2 2*(4*gridWeight g i j*gridWeight g k l) := mul_le_mul_of_nonneg_right le (by positivity)

theorem best_pair {g : Grid ℤ} (hg : g∈candidates) :
    g 2 2 < 4*min (gridWeight g 0 0*gridWeight g 1 1) (gridWeight g 0 1*gridWeight g 1 0) := by
  rw [mul_min_of_nonneg _ _ (by decide)]
  apply lt_min
  · simpa only [mul_assoc] using grid_bound hg (i:=0) (k:=1) (j:=0) (l:=1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_assoc] using grid_bound hg (i:=0) (k:=1) (j:=1) (l:=0)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

open WholeSquareRootStepProduct

/-- Every consecutive mixed difference contributes at least the product of the
two common edge divisors. The four contributions telescope on the outer rectangle. -/
theorem outer_area {g : Grid ℤ} (hg : g∈candidates) {A B : ℤ}
    (row : RowSteps g A) (col : ColSteps g B) :
    2*g 2 2*(A*B) < (g 0 2-g 0 0)*(g 2 0-g 0 0) := by
  have cell (i k j l : Fin 3) (ik : i<k) (jl : j<l) :
      A*B ≤ g i l+g k j-g i j-g k l := by
    apply Int.le_of_dvd _ (grid_product hg.1 hg.2 row col i k j l)
    exact mixed_difference_pos _ _ _ _ (hg.1.2.1 i j) (hg.1.2.2.1 i jl)
      (hg.1.2.2.2.1 j ik) (by linarith only [AxialSearch.rectangle hg.1 i k j l])
  have whole : 4*(A*B) ≤ g 0 2+g 2 0-g 0 0-g 2 2 := by
    linarith only [cell 0 1 0 1 (by decide) (by decide),cell 0 1 1 2 (by decide) (by decide),
      cell 1 2 0 1 (by decide) (by decide),cell 1 2 1 2 (by decide) (by decide)]
  have lt : (0:Fin 3)<2 := by decide
  have mixed := WholeSquareCoupledSecants.rectangle_mixed_upper (hg.1.2.1 0 0)
    (hg.1.2.2.1 0 lt) (hg.1.2.2.2.1 0 lt) (hg.1.2.2.2.1 2 lt)
    (by linarith only [AxialSearch.rectangle hg.1 0 2 0 2])
  linarith only [(mul_le_mul_of_nonneg_left whole (hg.1.2.1 2 2).le).trans_lt mixed]

theorem affine_width {g : Grid ℤ} (hg : g∈candidates) {D : ℤ}
    (row : RowSteps g D) (col : ColSteps g D) :
    2*g 2 2*D^2 < (g 2 2-g 0 0)^2 := by
  have lt : (0:Fin 3)<2 := by decide
  have cmp := mul_le_mul (sub_le_sub_right (hg.1.2.2.2.1 2 lt).le (g 0 0))
    (sub_le_sub_right (hg.1.2.2.1 2 lt).le (g 0 0))
    (sub_nonneg.mpr (hg.1.2.2.2.1 0 lt).le)
    (sub_nonneg.mpr ((hg.1.2.2.1 0 lt).trans (hg.1.2.2.2.1 2 lt)).le)
  simpa only [pow_two] using (outer_area hg row col).trans_le cmp

theorem normalized_width {g : Grid ℤ} (hg : g∈candidates) {D : ℤ} (dp : 0<D)
    (row : RowSteps g D) (col : ColSteps g D) :
    2*g 2 2 < ((g 2 2-g 0 0)/D)^2 := by
  have divides : D ∣ g 2 2-g 0 0 := by
    simpa only [sub_add_sub_cancel] using dvd_add (col 2 0 2) (row 0 0 2)
  have e := Int.mul_ediv_cancel' divides
  apply (mul_lt_mul_iff_left₀ (pow_pos dp 2)).mp
  calc
    (2*g 2 2)*D^2 < (g 2 2-g 0 0)^2 := affine_width hg row col
    _ = (D*((g 2 2-g 0 0)/D))^2 := congrArg (·^2) e.symm
    _ = _ := by ring

#print axioms dvd_content_iff
#print axioms rectangle_bound
#print axioms complementary_contents
#print axioms grid_bound
#print axioms best_pair
#print axioms outer_area
#print axioms affine_width
#print axioms normalized_width

end OMA.SemiMagicCubes.WholeSquareParallelStepHeight
