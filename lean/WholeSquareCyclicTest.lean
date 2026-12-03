import WholeSquareCyclicWeighted
import WholeSquareCyclicGrowth

/-! The exact gap-factor test on all nine complementary rectangles. -/
namespace OMA.SemiMagicCubes.WholeSquareCyclicContent

open ResearchClaims PrimitiveRoots WholeSquareCanonicalFibres
open WholeSquareCubicSlopeDet (three_cases next prev next_zero next_one next_two prev_zero prev_one prev_two)
open WholeSquareFaceNormCofactor (vertical horizontal diag anti cof faceNorm cof_norm)

private theorem pair_scale (f : Grid ℤ) (i : I) :
    scale f (next i)*scale f (prev i) = (strip f i : ℤ)*axis f := by
  rw [←axis_scale f i]
  rcases three_cases i with rfl | rfl | rfl <;>
    simp only [scale,next_zero,next_one,next_two,prev_zero,prev_one,prev_two] <;> ring

/-- The complementary minors of the normalized cube matrix are the
outer product of its two residual gap vectors, with cyclic signs. -/
theorem residual_face {g u : Grid ℤ} (hg : SortedRootGrid g) (i j : I)
    (fac : ∀ k l, g k l = (scale g k * scale (flip g) l)*u k l)
    {s d : ℤ}
    (vs : vertical g i = ((strip g i : ℤ)*axis (flip g))^3*s)
    (hd : horizontal g j = ((strip (flip g) j : ℤ)*axis g)^3*d) :
    (diag u i j)^3-(anti u i j)^3 = -(s*d) := by
  let L := scale g (next i)*scale g (prev i)* (scale (flip g) (next j)*scale (flip g) (prev j))
  have p : 0 < L := by
    exact mul_pos (mul_pos (scale_pos hg.2.1 _) (scale_pos hg.2.1 _))
      (mul_pos (scale_pos (fun i j => hg.2.1 j i) _) (scale_pos (fun i j => hg.2.1 j i) _))
  have e1 : diag g i j = L*diag u i j := by
    unfold diag
    rw [fac (next i) (next j),fac (prev i) (prev j)]
    dsimp only [L]
    ring
  have e2 : anti g i j = L*anti u i j := by
    unfold anti
    rw [fac (next i) (prev j),fac (prev i) (next j)]
    dsimp only [L]
    ring
  have pq : ((strip g i : ℤ)*axis (flip g))*((strip (flip g) j : ℤ)*axis g) = L := by
    dsimp only [L]
    rw [pair_scale,pair_scale]
    ring
  have e := cof_norm hg i j
  unfold cof faceNorm WholeSquareUncreditedGapNorm.quad at e
  have eq : (diag g i j)^3-(anti g i j)^3 = -(vertical g i*horizontal g j) := by
    linear_combination e
  rw [e1,e2,vs,hd] at eq
  have rhs : (((strip g i : ℤ)*axis (flip g))^3*s) *
      (((strip (flip g) j : ℤ)*axis g)^3*d) = L^3*(s*d) := by
    rw [←pq]
    ring
  rw [rhs] at eq
  apply mul_left_cancel₀ (pow_pos p 3).ne'
  linear_combination eq

private theorem prime_cleared_on_strip {g u : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    (fac : ∀ i j, g i j = (scale g i * scale (flip g) j)*u i j)
    {p : ℕ} (hp : p.Prime) {i : I} (d : (p : ℤ) ∣ (strip g i : ℤ)) :
    ¬ (p : ℤ) ∣ (content u : ℤ) := by
  let prime := Nat.prime_iff_prime_int.mp hp
  have outside := (strip_iff g i _).mp d
  obtain ⟨t, ht⟩ : ∃ t, ¬ (p : ℤ) ∣ g i t := by
    by_contra! h
    apply prim p hp
    intro k j
    by_cases ki : k = i
    · simpa only [ki] using h j
    · exact outside k j ki
  have survivor (j : I) : ¬ (p : ℤ) ∣ u i j := by
    intro h
    have d' : (p : ℤ) ∣ g i j := by rw [fac i j]; exact dvd_mul_of_dvd_right h _
    obtain ⟨k,ki⟩ := exists_ne i
    apply ht (prime.dvd_of_dvd_pow (n:=3) ?_)
    rw [show g i t^3 = g i j^3 + g k t^3 - g k j^3 by
      linarith only [AxialSearch.rectangle hg i k t j]]
    exact dvd_sub (dvd_add (dvd_pow d' (by decide)) (dvd_pow (outside k t ki) (by decide)))
      (dvd_pow (outside k j ki) (by decide))
  intro e
  have all := (content_iff u _).mp e
  have rd : (p : ℤ)*(strip g i : ℤ) ∣ (strip g i : ℤ) := by
    apply (strip_iff g i _).mpr
    intro k j ki
    obtain ⟨l,lj⟩ := exists_ne j
    have pu := (prime.dvd_or_dvd (all i l k j ki.symm lj)).resolve_left (survivor l)
    have cover : ∀ i k : I, k ≠ i → i = next k ∨ i = prev k := by decide
    have rs : (strip g i : ℤ) ∣ scale g k := by
      rcases cover i k ki with he|he
      · rw [he]; exact dvd_mul_right _ _
      · rw [he]; exact dvd_mul_left _ _
    have step := mul_dvd_mul (dvd_mul_of_dvd_left rs (scale (flip g) j)) pu
    rw [fac k j,mul_comm (p:ℤ)]
    exact step
  have rp : (0 : ℤ) < strip g i := by exact_mod_cast strip_pos hg.2.1 i
  have pp : (1 : ℤ) < p := by exact_mod_cast hp.one_lt
  exact (Int.le_of_dvd rp rd).not_gt (by simpa only [one_mul] using mul_lt_mul_of_pos_right pp rp)

theorem normalized_content_one {g u : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    (fac : ∀ i j, g i j = (scale g i * scale (flip g) j)*u i j) :
    content u = 1 := by
  by_contra h
  obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd h
  have pdu : (p : ℤ) ∣ (content u : ℤ) := Int.natCast_dvd.mpr pd
  have pdg : (p : ℤ) ∣ (content g : ℤ) := by
    apply (content_iff g _).mpr
    intro i j k l ik jl
    have e := (content_iff u _).mp pdu i j k l ik jl
    rw [fac i j,fac k l,show (scale g i * scale (flip g) j * u i j) *
      (scale g k * scale (flip g) l * u k l) =
      (u i j*u k l)*((scale g i*scale (flip g) j)*(scale g k*scale (flip g) l)) by ring]
    exact dvd_mul_of_dvd_left e _
  have pdg' : (p : ℤ)^1 ∣ (content g : ℤ) := by simpa only [pow_one] using pdg
  rcases (prime_power_iff hg prim hp Nat.one_pos).mp pdg' with ⟨i,h⟩ | ⟨j,h⟩
  · exact prime_cleared_on_strip hg prim fac hp (by simpa only [pow_one] using h) pdu
  · have tr (i j : I) : flip g i j =
        (scale (flip g) i * scale (flip (flip g)) j)*flip u i j := by
      change g j i = (scale (flip g) i * scale g j)*u j i
      rw [fac j i,mul_comm (scale g j)]
    have pdut : (p : ℤ) ∣ (content (flip u) : ℤ) := (content_iff (flip u) _).mpr
      (fun i j k l ik jl => (content_iff u _).mp pdu j i l k jl ik)
    exact prime_cleared_on_strip (g:=flip g) (u:=flip u) (AxialSearch.transpose_grid hg)
      (fun p pp h => prim p pp (fun i j => h j i)) tr hp (by simpa only [pow_one] using h) pdut

/-- Given six positive contents and a normalized integer array, the nine
vertical equations suffice to check cube additivity of its reconstruction. -/
theorem weighted_test_sound (u : Grid ℤ) (r c s : I → ℤ)
    (test : ∀ i j, (c j)^3*s i=(r (next i)*u (prev i) j)^3-(r (prev i)*u (next i) j)^3) :
    SixGaps.AdditiveCubes
      (fun i j => ((r (next i)*r (prev i))*(c (next j)*c (prev j)))*u i j) := by
  let g : Grid ℤ := fun i j => ((r (next i)*r (prev i))*(c (next j)*c (prev j)))*u i j
  have eq (i j : I) : g (prev i) j^3-g (next i) j^3 =
      (r i*(c 0*c 1*c 2))^3*s i := by
    have e := test i j
    have ci : c j * (c (next j)*c (prev j)) = c 0*c 1*c 2 := by
      rcases three_cases j with rfl | rfl | rfl <;>
        simp only [next_zero,next_one,next_two,prev_zero,prev_one,prev_two] <;> ring
    rw [←ci]
    rcases three_cases i with rfl | rfl | rfl <;>
      simp only [g,next_zero,next_one,next_two,prev_zero,prev_one,prev_two] at e ⊢
    · linear_combination -(r 0 * (c (next j)*c (prev j)))^3*e
    · linear_combination -(r 1 * (c (next j)*c (prev j)))^3*e
    · linear_combination -(r 2 * (c (next j)*c (prev j)))^3*e
  change ∀ i j, g i j^3+g 0 0^3=g i 0^3+g 0 j^3
  intro i j
  rcases three_cases i with rfl | rfl | rfl
  · ring
  · simpa only [next_two,prev_two] using (show g 1 j^3+g 0 0^3=g 1 0^3+g 0 j^3 from by
      have e := eq 2 j
      have f := eq 2 0
      simp only [next_two,prev_two] at e f
      linarith only [e,f])
  · have e := eq 1 j
    have f := eq 1 0
    simp only [next_one,prev_one] at e f
    linarith only [e,f]

/-- The nonzero pivot `s 2` and the corner determine the four
remaining coefficient cubes from the first two row coefficient cubes. -/
theorem reconstruction_pivots (u : Grid ℤ) (r c s : I → ℤ)
    (test : ∀ i j, (c j)^3*s i=(r (next i)*u (prev i) j)^3-(r (prev i)*u (next i) j)^3) :
    (∀ j, s 2*(c j)^3=(r 0)^3*(u 1 j)^3-(r 1)^3*(u 0 j)^3) ∧
      (u 0 0)^3*(r 2)^3=(r 0)^3*(u 2 0)^3+s 1*(c 0)^3 := by
  constructor
  · intro j
    have e := test 2 j
    simp only [next_two,prev_two,mul_pow] at e
    linear_combination e
  · have e := test 1 0
    simp only [next_one,prev_one,mul_pow] at e
    linear_combination -e

open WholeSquareCyclicGrowth
open WholeSquareCanonicalCyclic (cycle trGrid)

theorem product_balance (u : Grid ℤ) : a u*b u*c u=x u*y u*z u := by
  unfold a b c x y z cycle trGrid
  ring

/-- At fixed smaller cycle and three smaller products, the larger cycle
is determined by a single divisibility and perfect-cube test. -/
theorem cycle_reconstruction {a b c x y z : ℤ} (ord : Comparisons a b c x y z)
    (product : a*b*c=x*y*z) (sum : a^3+b^3+c^3=x^3+y^3+z^3) :
    x*y<a*b ∧ ((a*b)^3-(x*y)^3)*c^3 = (x*y)^3*(a^3+b^3-x^3-y^3) := by
  obtain ⟨ap,ax,ay,_,_,xc,_,_,cz⟩ := ord
  have xy := mul_pos (ap.trans ax) (ap.trans ay)
  have cp := (ap.trans ax).trans xc
  have near : x*y*c < a*b*c := by
    calc x*y*c < x*y*z := mul_lt_mul_of_pos_left cz xy
         _ = _ := product.symm
  have pe := congrArg (fun t : ℤ => t^3) product
  refine ⟨(mul_lt_mul_iff_left₀ cp).mp near,?_⟩
  linear_combination pe - (x*y)^3*sum

#print axioms residual_face
#print axioms normalized_content_one
#print axioms weighted_test_sound
#print axioms reconstruction_pivots
#print axioms product_balance
#print axioms cycle_reconstruction

end OMA.SemiMagicCubes.WholeSquareCyclicContent
