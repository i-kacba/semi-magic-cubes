import WholeSquareTwistMenuDescent
import WholeSquareThirdStarts
import WholeSquareScoreFermatDefects

/-! A valuation budget for the six transversal ratios and finite slices
after stripping common factors along the six transversals. -/
namespace OMA.SemiMagicCubes.WholeSquareXiaoMatching

open ResearchClaims WholeSquarePrimitiveFiniteness
open WholeSquareTwistMenuDescent (commonRow commonCol)

abbrev I := Fin 3

def rowMass (a x y z : ℤ) : ℤ := |a-x|+|a-y|+|a-z|

def starMass (a b c x y z : ℤ) : ℤ := rowMass a a b c + rowMass a x y z

theorem star_shift (a b c x y z q : ℤ) :
    starMass (a-q) (b-q) (c-q) (x-q) (y-q) (z-q) = starMass a b c x y z := by
  have e (u v : ℤ) : (u-q)-(v-q)=u-v := by ring
  simp only [starMass,rowMass,e]

private theorem pair_lower (a b c : ℤ) :
    |2*a-b-c| ≤ |a-b|+|a-c| := by
  have eq : 2*a-b-c=(a-b)+(a-c) := by ring
  rw [eq]
  exact abs_add_le _ _

private theorem row_one_zero {a x y z m : ℤ}
    (ap : 0≤a) (s : x+y+z=m) (u : x=0 ∨ y=0 ∨ z=0) :
    a+|m-2*a| ≤ rowMass a x y z := by
  rcases u with h|h|h
  · simp only [rowMass,h,sub_zero,abs_of_nonneg ap]
    rw [h,zero_add] at s
    have eq : |m-2*a|=|2*a-y-z| := by rw [←s,←abs_neg]; congr 1; ring
    linarith only [eq,pair_lower a y z]
  · simp only [rowMass,h,sub_zero,abs_of_nonneg ap]
    rw [h,add_zero] at s
    have eq : |m-2*a|=|2*a-x-z| := by rw [←s,←abs_neg]; congr 1; ring
    linarith only [eq,pair_lower a x z]
  · simp only [rowMass,h,sub_zero,abs_of_nonneg ap]
    rw [h,add_zero] at s
    have eq : |m-2*a|=|2*a-x-y| := by rw [←s,←abs_neg]; congr 1; ring
    linarith only [eq,pair_lower a x y]

private theorem row_two_zero {a x y z m : ℤ}
    (ap : 0≤a) (s : x+y+z=m)
    (u : (x=0 ∧ y=0) ∨ (x=0 ∧ z=0) ∨ (y=0 ∧ z=0)) :
    m ≤ rowMass a x y z := by
  rcases u with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  all_goals simp only [rowMass,sub_zero,abs_of_nonneg ap,add_zero,zero_add] at *
  · linarith only [s,ap,neg_le_abs (a-z)]
  · linarith only [s,ap,neg_le_abs (a-y)]
  · linarith only [s,ap,neg_le_abs (a-x)]

/-- In a primitive balanced trace there are at least two unit scores. Their
orders force one whole common-product order into every anchored sum. -/
theorem star_lower {a b c x y z m : ℤ} (ap : 0≤a)
    (s : a+b+c=m) (t : x+y+z=m)
    (units : ((a=0 ∨ b=0 ∨ c=0) ∧ (x=0 ∨ y=0 ∨ z=0)) ∨
      ((a=0 ∧ b=0) ∨ (a=0 ∧ c=0) ∨ (b=0 ∧ c=0)) ∨
      ((x=0 ∧ y=0) ∨ (x=0 ∧ z=0) ∨ (y=0 ∧ z=0))) :
    m ≤ starMass a b c x y z := by
  unfold starMass
  rcases units with ⟨u,v⟩|u|v
  · have l := row_one_zero ap s u
    have r := row_one_zero ap t v
    linarith only [l,r,le_abs_self (m-2*a),abs_nonneg (m-2*a)]
  · exact (row_two_zero ap s u).trans (le_add_of_nonneg_right (by unfold rowMass; positivity))
  · exact (row_two_zero ap t v).trans (le_add_of_nonneg_left (by unfold rowMass; positivity))

theorem no_single_unit {K : Type*} [CommRing K] [IsDomain K]
    {a b c x y z : K} (trace : a^3+b^3+c^3=x^3+y^3+z^3)
    (b0 : b=0) (c0 : c=0) (x0 : x=0) (y0 : y=0) (z0 : z=0) : a=0 := by
  by_contra nz
  exact pow_ne_zero 3 nz (by simpa [b0,c0,x0,y0,z0] using trace)

theorem star_upper {a b c x y z m : ℤ}
    (ap : 0≤a) (bp : 0≤b) (cp : 0≤c) (xp : 0≤x) (yp : 0≤y) (zp : 0≤z)
    (s : a+b+c=m) (t : x+y+z=m) :
    starMass a b c x y z ≤ 4*m := by
  have par : rowMass a a b c ≤ 2*m := by
    simp only [rowMass,sub_self,abs_eq_max_neg]
    omega
  have opp : rowMass a x y z ≤ 2*m := by
    simp only [rowMass,abs_eq_max_neg]
    omega
  exact (add_le_add par opp).trans (by omega)

private theorem distance_min (a b : ℤ) : |a-b|=a+b-2*min a b := by
  rcases le_total a b with h|h
  · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]; ring

/-- The valuation of the mixed row product is the axial charge plus
three times the order of its marked score. -/
theorem star_axial_lower {a b c x y z m d : ℤ}
    (s : a+b+c=m) (t : x+y+z=m)
    (credit : 3*(min a x+min a y+min a z) ≤ d+3*a) :
    4*m ≤ 3*starMass a b c x y z+2*d := by
  have h : |3*a-m| ≤ rowMass a a b c := by
    unfold rowMass
    simp only [sub_self,abs_zero,zero_add]
    have eq : 3*a-m=2*a-b-c := by omega
    rw [eq]
    exact pair_lower a b c
  have p := le_abs_self (3*a-m)
  have q := neg_le_abs (3*a-m)
  have xh : rowMass a x y z=3*a+m-2*(min a x+min a y+min a z) := by
    unfold rowMass
    rw [distance_min a x,distance_min a y,distance_min a z]
    omega
  unfold starMass
  omega

/-- The product of mixed gcds in one row retains its score, and the
cube of the extra factor divides the axial charge. -/
theorem row_gcd_factor {a x y z D : ℤ} (ha : a≠0) (prod : a ∣ x*y*z)
    (mixed : (a^3-x^3)*(a^3-y^3)*(a^3-z^3)=D*a^3) :
    ∃ k : ℤ, (Int.gcd a x:ℤ)*Int.gcd a y*Int.gcd a z=a*k ∧ k^3 ∣ D := by
  obtain ⟨uv,w,uvxy,wz,fa⟩ := exists_dvd_and_dvd_of_dvd_mul prod
  obtain ⟨u,v,ux,vy,fu⟩ := exists_dvd_and_dvd_of_dvd_mul uvxy
  have ua : u ∣ a := by rw [fa,fu]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have va : v ∣ a := by rw [fa,fu]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have wa : w ∣ a := by rw [fa]; exact dvd_mul_left _ _
  have dvd : a ∣ (Int.gcd a x:ℤ)*Int.gcd a y*Int.gcd a z := by
    calc
      a = u*v*w := by rw [fa,fu]
      _ ∣ _ := mul_dvd_mul (mul_dvd_mul (Int.dvd_coe_gcd ua ux) (Int.dvd_coe_gcd va vy))
        (Int.dvd_coe_gcd wa wz)
  have cube (b : ℤ) : (Int.gcd a b:ℤ)^3 ∣ a^3-b^3 :=
    dvd_sub (pow_dvd_pow_of_dvd (Int.gcd_dvd_left _ _) 3)
      (pow_dvd_pow_of_dvd (Int.gcd_dvd_right _ _) 3)
  have allD : ((Int.gcd a x:ℤ)*Int.gcd a y*Int.gcd a z)^3 ∣ D*a^3 := by
    simp only [mul_pow,← mixed]
    exact mul_dvd_mul (mul_dvd_mul (cube x) (cube y)) (cube z)
  obtain ⟨k,eq⟩ := dvd
  refine ⟨k,eq,?_⟩
  rw [eq,mul_pow,mul_comm D] at allD
  exact (mul_dvd_mul_iff_left (pow_ne_zero 3 ha)).mp allD

theorem matched_orders {a b c : ℤ} (ap : 0≤a) (bp : 0≤b) (cp : 0≤c) :
    let m:=a+b+c
    starMass m 0 0 a b c = 4*m ∧
      3*starMass a b c m 0 0 ≥ 4*m := by
  dsimp only
  constructor
  · simp only [starMass,rowMass,abs_eq_max_neg]
    omega
  · simp only [starMass,rowMass,abs_eq_max_neg]
    omega

theorem equal_depth_mass {w : ℤ} (hn : 0≤w) :
    starMass w w w (3*w) 0 0=4*w ∧ starMass (3*w) 0 0 w w w=12*w := by
  simp only [starMass,rowMass,abs_eq_max_neg]
  omega

theorem norm_common_dvd_three {a b d : ℤ} (ab : IsCoprime a b)
    (left : d ∣ a-b) (right : d ∣ a^2+a*b+b^2) : d ∣ 3 := by
  obtain ⟨k,ak⟩ := left
  obtain ⟨r,s,bezout⟩ := ab
  have DB : IsCoprime d b := ⟨r*k,r+s,by linear_combination bezout-r*ak⟩
  have eq : a^2+a*b+b^2-(a-b)*(a+2*b)=3*b^2 := by ring
  have dvd : d∣3*b^2 := eq ▸ dvd_sub right (dvd_mul_of_dvd_left ⟨k,ak⟩ _)
  exact DB.pow_right.dvd_of_dvd_mul_right dvd

open WholeSquareScoreFermatDefects (evenScores oddScores product complement_mul physical_data
  physical_order mixed_row mixed pairC)

theorem physical_row_gcd {g : Grid ℤ} (hg : g∈candidates) (i : I) :
    let a := evenScores g i
    let o := oddScores g
    ∃ k : ℤ, (Int.gcd a (o 0):ℤ)*Int.gcd a (o 1)*Int.gcd a (o 2)=a*k ∧
      k^3 ∣ SixGaps.gapProduct g := by
  obtain ⟨hp,hs,hd⟩ := physical_data hg
  have div : evenScores g i ∣ product (oddScores g) := by
    rw [←hp,←complement_mul (evenScores g) i]
    exact dvd_mul_left _ _
  have mix := mixed_row hp hs i
  rw [Fin.prod_univ_three,hd] at mix
  dsimp only [mixed] at mix
  obtain ⟨k,hk,hD⟩ := row_gcd_factor (physical_order hg i 0).1.ne' div mix
  exact ⟨k,hk,by simpa only [dvd_neg] using hD⟩

def cross {K : Type} (g : Grid K) (i j : I) := g (commonRow i j) (commonCol i j)

theorem cross_back {K : Type} (g : Grid K) (i j : I) :
    cross g (j-i) (j+i)=g i j := by
  fin_cases i <;> fin_cases j <;> rfl

def transversalTotal (a : Grid ℚ) := a 0 0+a 1 1+a 2 2

theorem cross_sums {a : Grid ℚ} (additive : ∀ i j, a i j+a 0 0=a i 0+a 0 j) :
    (∀ i, ∑ j, cross a i j=transversalTotal a) ∧
    (∀ j, ∑ i, cross a i j=transversalTotal a) := by
  constructor <;> intro k <;> rw [Fin.sum_univ_three] <;> fin_cases k <;>
    dsimp [cross,commonRow,commonCol,transversalTotal] <;>
    linarith only [additive 1 1,additive 1 2,additive 2 1,additive 2 2]

/-- A positive matrix with common sum one along both axes admits only the
trivial positive row and column scaling that preserves those sums. -/
theorem scaling_unique {a : Grid ℚ} {u v : I → ℚ}
    (positive : ∀ i j, 0<a i j) (up : ∀ i, 0<u i)
    (rows : ∀ i, ∑ j, a i j=1) (cols : ∀ j, ∑ i, a i j=1)
    (r' : ∀ i, ∑ j, u i*a i j*v j=1) (c' : ∀ j, ∑ i, u i*a i j*v j=1) :
    ∀ i j, u i*a i j*v j=a i j := by
  obtain ⟨j,_,largest⟩ := Finset.exists_max_image (Finset.univ : Finset I) v Finset.univ_nonempty
  have top (k : I) := largest k (Finset.mem_univ _)
  have constant : ∀ k, v k=v j := by
    intro k
    by_contra ne
    have lt : v k<v j := lt_of_le_of_ne (top k) ne
    have factor (i : I) : 1<u i*v j := by
      have sumlt : (∑ l, u i*a i l*v l) < ∑ l, u i*a i l*v j :=
        Finset.sum_lt_sum (fun l _ =>
          mul_le_mul_of_nonneg_left (top l) (mul_pos (up i) (positive i l)).le)
          ⟨k,Finset.mem_univ _,mul_lt_mul_of_pos_left lt (mul_pos (up i) (positive i k))⟩
      rw [r' i,← Finset.sum_mul,← Finset.mul_sum,rows i,mul_one] at sumlt
      exact sumlt
    have entry (i : I) : a i j<u i*a i j*v j := by
      have e := mul_lt_mul_of_pos_right (factor i) (positive i j)
      linarith only [e, show u i*v j*a i j=u i*a i j*v j by ring]
    have sumlt : (∑ i, a i j) < ∑ i, u i*a i j*v j :=
      Finset.sum_lt_sum (fun i _ => (entry i).le) ⟨0,Finset.mem_univ _,entry 0⟩
    rw [cols j,c' j] at sumlt
    exact (lt_irrefl _ sumlt)
  intro i k
  have h : (∑ l, u i*a i l*v j)=1 := by
    calc
      _ = ∑ l, u i*a i l*v l := Finset.sum_congr rfl fun l _ => by rw [constant l]
      _ = 1 := r' i
  rw [← Finset.sum_mul,← Finset.mul_sum,rows i,mul_one] at h
  rw [constant k,show u i*a i k*v j=(u i*v j)*a i k by ring,h,one_mul]

/-- Two positive sorted primitive grids with the same residual array after
transversal scalings are identical. -/
theorem same_residue {g h : Grid ℤ} (gg : g∈candidates) (hh : h∈candidates)
    {r : Grid ℕ} {u v U V : I → ℕ}
    (up : ∀ i, 0<u i) (vp : ∀ j, 0<v j) (Up : ∀ i, 0<U i)
    (gf : ∀ i j, cross g i j=(u i:ℤ)*r i j*v j)
    (hf : ∀ i j, cross h i j=(U i:ℤ)*r i j*V j) : g=h := by
  let a : Grid ℚ := fun i j => (g i j:ℚ)^3
  let b : Grid ℚ := fun i j => (h i j:ℚ)^3
  let A := transversalTotal a
  let B := transversalTotal b
  have ap (i j : I) : 0<a i j := pow_pos (by exact_mod_cast gg.1.2.1 i j) 3
  have bp (i j : I) : 0<b i j := pow_pos (by exact_mod_cast hh.1.2.1 i j) 3
  have An : 0<A := add_pos (add_pos (ap _ _) (ap _ _)) (ap _ _)
  have Bn : 0<B := add_pos (add_pos (bp _ _) (bp _ _)) (bp _ _)
  have ra := cross_sums (a:=a) (fun i j => by dsimp only [a]; exact_mod_cast gg.1.2.2.2.2 i j)
  have rb := cross_sums (a:=b) (fun i j => by dsimp only [b]; exact_mod_cast hh.1.2.2.2.2 i j)
  let am : Grid ℚ := fun i j => cross a i j/A
  let X (i : I) : ℚ := ((U i:ℚ)/u i)^3*(A/B)
  let Y (j : I) : ℚ := ((V j:ℚ)/v j)^3
  have xn (i : I) : 0<X i := by
    exact mul_pos (pow_pos (div_pos (by exact_mod_cast Up i) (by exact_mod_cast up i)) _)
      (div_pos An Bn)
  have eq (i j : I) : X i*am i j*Y j=cross b i j/B := by
    have e : ((cross g i j:ℤ):ℚ)=(u i:ℚ)*r i j*v j := by exact_mod_cast gf i j
    have f : ((cross h i j:ℤ):ℚ)=(U i:ℚ)*r i j*V j := by exact_mod_cast hf i j
    have n : (u i:ℚ)≠0 := by exact_mod_cast (up i).ne'
    have m : (v j:ℚ)≠0 := by exact_mod_cast (vp j).ne'
    change X i*(((cross g i j:ℤ):ℚ)^3/A)*Y j=((cross h i j:ℤ):ℚ)^3/B
    rw [e,f]
    dsimp only [X,Y]
    field_simp [n,m,An.ne',Bn.ne']
  have R (i : I) : ∑ j, am i j=1 := by
    dsimp only [am]; rw [← Finset.sum_div,ra.1 i,div_self An.ne']
  have C (j : I) : ∑ i, am i j=1 := by
    dsimp only [am]; rw [← Finset.sum_div,ra.2 j,div_self An.ne']
  have R' (i : I) : ∑ j, X i*am i j*Y j=1 := by
    rw [show (∑ j, X i*am i j*Y j) = ∑ j, cross b i j/B from
      Finset.sum_congr rfl fun j _ => eq i j,← Finset.sum_div,rb.1 i]
    exact div_self Bn.ne'
  have C' (j : I) : ∑ i, X i*am i j*Y j=1 := by
    rw [show (∑ i, X i*am i j*Y j) = ∑ i, cross b i j/B from
      Finset.sum_congr rfl fun i _ => eq i j,← Finset.sum_div,rb.2 j]
    exact div_self Bn.ne'
  have normalized (i j : I) : b i j/B=a i j/A := by
    have e := (eq (j-i) (j+i)).symm.trans
      (scaling_unique (fun i j => div_pos (ap _ _) An) xn R C R' C' (j-i) (j+i))
    change cross b (j-i) (j+i)/B=cross a (j-i) (j+i)/A at e
    simpa only [cross_back] using e
  refine (WholeSquareThirdStarts.primitive_scale_unique gg.1 hh.1 gg.2 hh.2 (hh.1.2.1 0 0)
    (gg.1.2.1 0 0) ?_).2
  intro i j
  have e : b i j*A=a i j*B := (div_eq_div_iff Bn.ne' An.ne').mp (normalized i j)
  have f : b 0 0*A=a 0 0*B := (div_eq_div_iff Bn.ne' An.ne').mp (normalized 0 0)
  have d : b 0 0*a i j=a 0 0*b i j := by
    apply (mul_left_inj' An.ne').mp
    linear_combination a i j*f-a 0 0*e
  have cube : (h 0 0*g i j)^3=(g 0 0*h i j)^3 := by
    exact_mod_cast (show ((h 0 0:ℚ)*g i j)^3=((g 0 0:ℚ)*h i j)^3 by
      rw [mul_pow,mul_pow]; exact d)
  exact (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).injective cube

/-- Bounded residual product gives a finite set of primitive grids. Prime
supports of the six scale factors may vary over arbitrary primes. -/
def boundedResidue (B : ℕ) : Set (Grid ℤ) :=
  {g | g∈candidates ∧ ∃ (r : Grid ℕ) (u v : I → ℕ),
    (∀ i j, 0 < r i j) ∧ (∀ i, 0 < u i) ∧ (∀ j, 0 < v j) ∧
      (∏ i, ∏ j, r i j) ≤ B ∧ ∀ i j, cross g i j=(u i:ℤ)*r i j*v j}

theorem finite_residue (B : ℕ) : (boundedResidue B).Finite := by
  classical
  have boxes : {r : Grid ℕ | ∀ i j, r i j ∈ Set.Icc 1 B}.Finite :=
    Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => Set.finite_Icc _ _
  choose r u v rp up vp bd fac using fun g : boundedResidue B => g.property.2
  have inj : Function.Injective r := by
    intro g h eq
    apply Subtype.ext
    exact same_residue g.property.1 h.property.1 (up g) (vp g) (up h)
      (fac g) (by simpa [eq] using fac h)
  have dest (g : boundedResidue B) : r g ∈ {r : Grid ℕ | ∀ i j, r i j ∈ Set.Icc 1 B} := by
    intro i j
    have D : r g i j ∣ ∏ a, ∏ b, r g a b :=
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)).trans
        (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
    exact ⟨rp g i j,(Nat.le_of_dvd (Finset.prod_pos fun _ _ =>
      Finset.prod_pos fun _ _ => rp g _ _) D).trans (bd g)⟩
  let box : Set (Grid ℕ) := {r | ∀ i j, r i j ∈ Set.Icc 1 B}
  have : Finite box := Set.finite_coe_iff.mpr boxes
  let f (g : boundedResidue B) : box := ⟨r g,dest g⟩
  exact Set.finite_coe_iff.mp (Finite.of_injective f (fun _ _ h => inj (congrArg Subtype.val h)))

/-- Complete removal of the roots would give a constant cube array. -/
theorem pure_scaling_impossible {g : Grid ℤ} (hg : g∈candidates) {u v : I → ℕ}
    (vp : ∀ j, 0<v j) (fact : ∀ i j, cross g i j=(u i:ℤ)*v j) : False := by
  let a : Grid ℚ := fun i j => (g i j:ℚ)^3
  have sums := (cross_sums (a:=a) (fun i j => by
    dsimp only [a]; exact_mod_cast hg.1.2.2.2.2 i j)).1
  have e (i j : I) : cross a i j=(u i:ℚ)^3*(v j:ℚ)^3 := by
    have cast : ((cross g i j:ℤ):ℚ)=(u i:ℚ)*v j := by exact_mod_cast fact i j
    change ((cross g i j:ℤ):ℚ)^3=_
    rw [cast,mul_pow]
  have line (i : I) : (u i:ℚ)^3*(∑ j, (v j:ℚ)^3)=transversalTotal a := by
    rw [Finset.mul_sum]
    simpa only [e] using sums i
  have pp : 0 < (∑ j, (v j:ℚ)^3) :=
    Finset.sum_pos (fun j _ => pow_pos (by exact_mod_cast vp j) 3) Finset.univ_nonempty
  have uv3 : (u 0:ℚ)^3=(u 1:ℚ)^3 := mul_right_cancel₀ pp.ne' ((line 0).trans (line 1).symm)
  have uv : u 0=u 1 := by
    exact_mod_cast (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).injective uv3
  have root : g 0 0=g 1 2 := by
    change cross g 0 0=cross g 1 0
    rw [fact,fact,uv]
  have small : g 0 0<g 1 2 := (hg.1.2.2.1 0 (by decide : (0:I)<2)).trans
    (hg.1.2.2.2.1 2 (by decide : (0:I)<1))
  exact small.ne root

def tripleGcd (a : I → ℕ) := (a 0).gcd ((a 1).gcd (a 2))

private theorem triple_dvd (a : I → ℕ) (i : I) : tripleGcd a ∣ a i := by
  fin_cases i
  · exact Nat.gcd_dvd_left _ _
  · exact (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
  · exact (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)

def rowFactor (a : Grid ℕ) (i : I) := tripleGcd (a i)
def rowReduced (a : Grid ℕ) (i j : I) := a i j / rowFactor a i
def colFactor (a : Grid ℕ) (j : I) := tripleGcd (fun i => rowReduced a i j)
def remainder (a : Grid ℕ) (i j : I) := rowReduced a i j / colFactor a j

theorem removal_factor (a : Grid ℕ) (i j : I) :
    a i j=rowFactor a i*remainder a i j*colFactor a j := by
  rw [mul_assoc, show remainder a i j*colFactor a j=rowReduced a i j from
    Nat.div_mul_cancel (triple_dvd (fun k => rowReduced a k j) i)]
  exact (Nat.mul_div_cancel' (triple_dvd (a i) j)).symm

theorem removal_product (a : Grid ℕ) :
    (∏ i, ∏ j, a i j)=(∏ i, rowFactor a i)^3*(∏ j, colFactor a j)^3*
      ∏ i, ∏ j, remainder a i j := by
  have line (i : I) : (∏ j, a i j)=
      (rowFactor a i)^3*(∏ j, colFactor a j)*(∏ j, remainder a i j) := by
    simp only [Fin.prod_univ_three]
    rw [removal_factor a i 0,removal_factor a i 1,removal_factor a i 2]
    ring
  simp_rw [line]
  simp only [Fin.prod_univ_three]
  ring

def crossNat (g : Grid ℤ) : Grid ℕ := fun i j => (cross g i j).toNat
def budget (g : Grid ℤ) : ℕ := ∏ i, ∏ j, remainder (crossNat g) i j

theorem finite_budget (B : ℕ) : {g ∈ candidates | budget g ≤ B}.Finite := by
  apply (finite_residue B).subset
  rintro g ⟨hg, bound⟩
  let a := crossNat g
  have gp (i j : I) : 0 < cross g i j := hg.1.2.1 _ _
  have lift (i j : I) : (a i j:ℤ)=cross g i j := Int.toNat_of_nonneg (gp i j).le
  have pos (i j : I) : 0 < a i j := by
    exact_mod_cast (show (0:ℤ)<(a i j:ℤ) by rw [lift]; exact gp i j)
  have product_pos (i j : I) : 0 < rowFactor a i*remainder a i j*colFactor a j := by
    rw [←removal_factor]; exact pos i j
  refine ⟨hg, remainder a, rowFactor a,colFactor a, ?_, ?_, ?_, bound, ?_⟩
  · intro i j
    apply Nat.pos_of_ne_zero
    intro zero
    simpa [zero] using product_pos i j
  · intro i
    apply Nat.pos_of_ne_zero
    intro zero
    simpa [zero] using product_pos i 0
  · intro j
    apply Nat.pos_of_ne_zero
    intro zero
    simpa [zero] using product_pos 0 j
  · intro i j
    have eq := congrArg (fun n : ℕ => (n:ℤ)) (removal_factor a i j)
    rw [lift i j] at eq
    exact_mod_cast eq

#print axioms star_shift
#print axioms star_lower
#print axioms no_single_unit
#print axioms star_upper
#print axioms star_axial_lower
#print axioms row_gcd_factor
#print axioms matched_orders
#print axioms equal_depth_mass
#print axioms norm_common_dvd_three
#print axioms physical_row_gcd
#print axioms cross_back
#print axioms cross_sums
#print axioms scaling_unique
#print axioms same_residue
#print axioms finite_residue
#print axioms pure_scaling_impossible
#print axioms removal_factor
#print axioms removal_product
#print axioms finite_budget
end OMA.SemiMagicCubes.WholeSquareXiaoMatching
