import WholeSquareSelectedCrossing

/-! Exact cubed residual minors and the ninth value on the selected crossing. -/
namespace OMA.SemiMagicCubes.WholeSquareCentreMinor

open ResearchClaims WholeSquareRunge WholeSquareTransversalWidths
open WholeSquareSelectedCrossing WholeSquarePhysicalScale
open WholeSquareAdaptiveLineRadical (rowLine)
open WholeSquareSexticPrivateCredit (outer)
open WholeSquareCyclicContent (scale)

def residual (g : Grid ℤ) (i j : I) : ℤ := crossGcd g i j

def vSpan {R : Type} [CommRing R] (g : Grid R) : R := g 2 0^3-g 0 0^3
def hSpan {R : Type} [CommRing R] (g : Grid R) : R := g 0 2^3-g 0 0^3

def vGap {R : Type} [CommRing R] (g : Grid R) (i : I) : R :=
  g (rightCol i) 0^3-g (leftCol i) 0^3
def hGap {R : Type} [CommRing R] (g : Grid R) (j : I) : R :=
  g 0 (rightCol j)^3-g 0 (leftCol j)^3

def diagonal {R : Type} [CommRing R] (c : Grid R) (i j : I) : R :=
  c (leftCol i) (leftCol j)*c (rightCol i) (rightCol j)
def opposite {R : Type} [CommRing R] (c : Grid R) (i j : I) : R :=
  c (leftCol i) (rightCol j)*c (rightCol i) (leftCol j)
def minor {R : Type} [CommRing R] (c : Grid R) (i j : I) : R :=
  opposite c i j-diagonal c i j
def norm {R : Type} [CommRing R] (c : Grid R) (i j : I) : R :=
  (opposite c i j)^2+opposite c i j*diagonal c i j+(diagonal c i j)^2

def faceScale {R : Type} [CommRing R] (d e : I → R) (i j : I) : R :=
  d (leftCol i)*d (rightCol i)*e (leftCol j)*e (rightCol j)

theorem weighted_face {R : Type} [CommRing R] {g c : Grid R} {d e : I → R}
    (shape : ∀ i j, g i j=d i*e j*c i j)
    (add : ∀ i j, g i j^3+g 0 0^3=g i 0^3+g 0 j^3) (i j : I) :
    (faceScale d e i j)^3*minor c i j*norm c i j=vGap g i*hGap g j := by
  have ep : opposite g i j=faceScale d e i j*opposite c i j := by
    unfold opposite faceScale
    rw [shape (leftCol i) (rightCol j),shape (rightCol i) (leftCol j)]
    ring
  have eq : diagonal g i j=faceScale d e i j*diagonal c i j := by
    unfold diagonal faceScale
    rw [shape (leftCol i) (leftCol j),shape (rightCol i) (rightCol j)]
    ring
  have phys : (opposite g i j)^3-(diagonal g i j)^3=vGap g i*hGap g j := by
    have cubes (i j : I) : g i j^3=g i 0^3+g 0 j^3-g 0 0^3 := by
      linear_combination add i j
    unfold opposite diagonal
    rw [mul_pow,mul_pow,cubes (leftCol i) (rightCol j),
      cubes (rightCol i) (leftCol j),cubes (leftCol i) (leftCol j),
      cubes (rightCol i) (rightCol j)]
    unfold vGap hGap
    ring
  rw [ep,eq] at phys
  unfold minor norm
  linear_combination phys

/-- The ratios of the fully weighted cube cofactors are the ratios of
the corresponding two raw gap products. This cross-multiplied form
applies simultaneously to all pairs of markings. -/
theorem face_ratio {g c : Grid ℤ} {d e : I → ℤ}
    (shape : ∀ i j, g i j=d i*e j*c i j) (hg : SortedRootGrid g) (i j a b : I) :
    ((faceScale d e i j)^3*minor c i j*norm c i j)*(vGap g a*hGap g b) =
      ((faceScale d e a b)^3*minor c a b*norm c a b)*(vGap g i*hGap g j) := by
  rw [weighted_face shape hg.2.2.2.2,weighted_face shape hg.2.2.2.2]
  ring

/-- On every marking the remaining sextic expression is exactly the
product of the two raw outer spans divided by the cubed overlap. -/
theorem remaining_exact {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    (i j : I) :
    remaining hg i j*((shared hg i:ℤ)*shared (AxialSearch.transpose_grid hg) j)^3 =
      vSpan g*hSpan g := by
  let ht := AxialSearch.transpose_grid hg
  have pt : PrimitiveRoots.Primitive (fun a b => g b a) := fun p hp all => prim p hp (fun i j => all j i)
  have he : (rowLine hg i).d=scale g i*(shared hg i:ℤ) := row_scale_exact hg prim i
  have ve : (rowLine ht j).d=scale (fun a b => g b a) j*(shared ht j:ℤ) := row_scale_exact ht pt j
  have raw {f : Grid ℤ} (hf : SortedRootGrid f) (i : I) :
      hSpan f = (rowLine hf i).d^3*outer (rowLine hf i) := by
    have r := AxialSearch.rectangle hf i 0 2 0
    have e (b : I) : f i b=(rowLine hf i).d*(rowLine hf i).a b := (rowLine hf i).eq b
    rw [e 2,e 0] at r
    unfold hSpan outer
    linear_combination -r
  have heq := raw hg i
  have veq : vSpan g = (rowLine ht j).d^3*outer (rowLine ht j) := raw ht j
  rw [veq,heq,he,ve]
  unfold remaining
  ring

/-- The selected crossing still carries the original mixed divisibility,
with the exact remaining factor available on that very pair. -/
theorem selected_face {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) (σ : Equiv.Perm I) :
    ∃ i,
      let j := σ i
      let ht := AxialSearch.transpose_grid hg
      let D : ℤ := nonsplit hg i
      let E : ℤ := nonsplit ht j
      let w := (shared hg i:ℤ)*shared ht j
      w^3 ≤ normalized g 1 ∧
      (D*E)^3 ∣ 3*WholeSquareSexticCrossOverlap.mixed g i j ∧
      (min D E)^6 < 3*g 2 2 ∧
      g 2 2^4 < remaining hg i j*normalized g 1 ∧
      remaining hg i j*w^3=vSpan g*hSpan g ∧
      (faceScale (fun a => (rowScale g a:ℤ)) (fun b => (colScale g b:ℤ)) i j)^3 *
        minor (residual g) i j*norm (residual g) i j=vGap g i*hGap g j := by
  obtain ⟨i,cap,dvd,six,height⟩ := one_crossing hg prim σ 1
  refine ⟨i,cap,dvd,six,height,remaining_exact hg prim i (σ i),?_⟩
  apply weighted_face _ hg.2.2.2.2
  intro a b
  have e := congrArg (fun n : ℕ => (n:ℤ)) (cell_factors hg prim a b)
  simpa only [Int.natAbs_of_nonneg (hg.2.1 a b).le,Nat.cast_mul,residual] using e

def topLeft {R : Type} [CommRing R] (g : Grid R) : R := g 0 1^3+g 1 0^3-g 0 0^3
def bottomRight {R : Type} [CommRing R] (g : Grid R) : R := g 1 2^3+g 2 1^3-g 2 2^3

/-- The difference of the two prescriptions is the sum of the three
perimeter defects. None of the terms uses the center. -/
theorem centre_difference {R : Type} [CommRing R] (g : Grid R) :
    topLeft g-bottomRight g =
      (g 0 1^3+g 2 0^3-g 0 0^3-g 2 1^3) +
      (g 1 0^3+g 0 2^3-g 0 0^3-g 1 2^3) +
      (g 0 0^3+g 2 2^3-g 0 2^3-g 2 0^3) := by
  unfold topLeft bottomRight
  ring

/-- Even with prescribed integral residual z, the two weighted center
conditions are one equation on the additive perimeter. -/
theorem prescribed_centre {g : Grid ℤ} (d e z : ℤ)
    (h : g 0 1^3+g 2 0^3=g 0 0^3+g 2 1^3)
    (v : g 1 0^3+g 0 2^3=g 0 0^3+g 1 2^3)
    (c : g 0 0^3+g 2 2^3=g 0 2^3+g 2 0^3) :
    (d*e*z)^3=topLeft g ↔ (d*e*z)^3=bottomRight g := by
  have eq : topLeft g=bottomRight g := by linarith only [centre_difference g,h,v,c]
  rw [eq]

/-- At the two diagonal exterior markings, comparison of the normalized
cube minors removes the common center cube times a bounded difference. -/
theorem diagonal_minor_difference {R : Type} [CommRing R] (c : Grid R) :
    minor c 2 2*norm c 2 2-minor c 0 0*norm c 0 0 =
      (c 0 1*c 1 0)^3-(c 1 2*c 2 1)^3+(c 1 1)^3*((c 2 2)^3-(c 0 0)^3) := by
  unfold minor norm diagonal opposite
  norm_num [leftCol,rightCol,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.head_cons,Matrix.tail_cons]
  ring

/-- The only center correction in the difference of the two cleared
diagonal-face cube minors is bounded by the identity score cubed. -/
theorem centre_correction {c : Grid ℤ} {k : ℤ}
    (a : 1 ≤ c 0 0) (b : 1 ≤ c 1 1) (d : 1 ≤ c 2 2)
    (bound : c 0 0*c 1 1*c 2 2 ≤ k) :
    |(c 1 1)^3*((c 2 2)^3-(c 0 0)^3)| ≤ k^3 := by
  have ab : 0 ≤ c 0 0*c 1 1 := mul_nonneg (by omega) (by omega)
  have bd : 0 ≤ c 1 1*c 2 2 := mul_nonneg (by omega) (by omega)
  have abk : c 0 0*c 1 1 ≤ k := (le_mul_of_one_le_right ab d).trans bound
  have bdk : c 1 1*c 2 2 ≤ k := calc
    _ ≤ c 0 0*(c 1 1*c 2 2) := le_mul_of_one_le_left bd a
    _ = _ := by ring
    _ ≤ _ := bound
  have ca := pow_le_pow_left₀ ab abk 3
  have cd := pow_le_pow_left₀ bd bdk 3
  have ac := pow_nonneg ab 3
  have dc := pow_nonneg bd 3
  rw [show (c 1 1)^3*((c 2 2)^3-(c 0 0)^3) =
    (c 1 1*c 2 2)^3-(c 0 0*c 1 1)^3 by ring]
  exact abs_le.mpr ⟨by linarith only [dc,ca],by linarith only [ac,cd]⟩

/-- To make the two off-diagonal products agree, it suffices to reach
one actual integer cube spacing after allowing for the center term. -/
theorem cube_spacing {A B t k : ℤ} (h : |t| ≤ k^3)
    (small : |A^3-B^3+t|+k^3 < 3*(min A B)^2+3*min A B+1) :
    A=B := by
  have tri : |A^3-B^3| ≤ |A^3-B^3+t|+k^3 := by
    have hn : |-t| ≤ k^3 := by simpa only [abs_neg] using h
    calc
      _ = |(A^3-B^3+t)+(-t)| := by congr 1; ring
      _ ≤ _ := (abs_add_le ..).trans (add_le_add le_rfl hn)
  let cb : StrictMono (fun u : ℤ => u^3) := Odd.strictMono_pow (by decide)
  by_contra hn
  rcases lt_or_gt_of_ne hn with hAB|hBA
  · have j := cb.monotone (show A+1≤B by omega)
    rw [min_eq_left hAB.le] at small
    rw [abs_of_nonpos (sub_nonpos.mpr (cb hAB).le)] at tri
    nlinarith only [j,small,tri]
  · have j := cb.monotone (show B+1≤A by omega)
    rw [min_eq_right hBA.le] at small
    rw [abs_of_nonneg (sub_nonneg.mpr (cb hBA).le)] at tri
    nlinarith only [j,small,tri]

/-- The nonzero opposite products of this array are the fourteen
opposite products visible on the eight-cell perimeter. -/
def withoutCentre (g : Grid ℤ) : Grid ℤ :=
  fun i j => if i=1 ∧ j=1 then 0 else g i j

def centreProducts (g : Grid ℤ) : ℤ :=
  Int.gcd (g 0 0*g 1 1) (Int.gcd (g 0 2*g 1 1)
    (Int.gcd (g 2 0*g 1 1) (g 2 2*g 1 1):ℤ):ℤ)

/-- Adding the center appends just four opposite products. -/
theorem content_update (g : Grid ℤ) :
    (WholeSquareCanonicalFibres.content g:ℤ) =
      (Int.gcd (WholeSquareCanonicalFibres.content (withoutCentre g):ℤ) (centreProducts g):ℤ) := by
  let G : ℤ := WholeSquareCanonicalFibres.content g
  let H : ℤ := WholeSquareCanonicalFibres.content (withoutCentre g)
  let C := centreProducts g
  let D : ℤ := Int.gcd H C
  have full := (WholeSquareCyclicContent.content_iff g G).mp dvd_rfl
  have h : G∣H := by
    apply (WholeSquareCyclicContent.content_iff (withoutCentre g) G).mpr
    intro i j k l ik jl
    by_cases hij : i=1 ∧ j=1
    · simp [withoutCentre,hij]
    by_cases hkl : k=1 ∧ l=1
    · simp [withoutCentre,hkl]
    simpa only [withoutCentre,if_neg hij,if_neg hkl] using full i j k l ik jl
  have c : G∣C := by
    dsimp [C,centreProducts]
    exact Int.dvd_coe_gcd (full 0 0 1 1 (by decide) (by decide))
      (Int.dvd_coe_gcd (full 0 2 1 1 (by decide) (by decide))
        (Int.dvd_coe_gcd (full 2 0 1 1 (by decide) (by decide))
          (full 2 2 1 1 (by decide) (by decide))))
  have dc : D∣C := Int.gcd_dvd_right ..
  have dh : D∣H := Int.gcd_dvd_left ..
  have eight := (WholeSquareCyclicContent.content_iff (withoutCentre g) D).mp dh
  have corner (i j : I) (hi : i≠1) (hj : j≠1) : D∣g i j*g 1 1 := by
    dsimp [C,centreProducts] at dc
    obtain ⟨a,bc⟩ := Int.dvd_coe_gcd_iff.mp dc
    obtain ⟨b,cd⟩ := Int.dvd_coe_gcd_iff.mp bc
    obtain ⟨c,d⟩ := Int.dvd_coe_gcd_iff.mp cd
    have index (n : I) (h : n≠1) : n=0 ∨ n=2 := by
      fin_cases n
      · exact Or.inl rfl
      · exact (h rfl).elim
      · exact Or.inr rfl
    rcases index i hi with rfl|rfl <;> rcases index j hj with rfl|rfl <;> assumption
  have d : D∣G := by
    apply (WholeSquareCyclicContent.content_iff g D).mpr
    intro i j k l ik jl
    by_cases hij : i=1 ∧ j=1
    · obtain ⟨rfl,rfl⟩ := hij
      simpa only [mul_comm] using corner k l ik.symm jl.symm
    by_cases hkl : k=1 ∧ l=1
    · obtain ⟨rfl,rfl⟩ := hkl
      exact corner i j ik jl
    simpa only [withoutCentre,if_neg hij,if_neg hkl] using eight i j k l ik jl
  exact Int.dvd_antisymm (by positivity) (by positivity) (Int.dvd_coe_gcd h c) d

/-- At fixed identity score the sole prescribed ninth cube identifies
the sixth power of the completed opposite-product content. -/
theorem identity_sixth {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g) :
    (g 0 0*g 2 2)^3*topLeft g =
      (normalized g 1)^3*(WholeSquareCanonicalFibres.content g:ℤ)^6 := by
  let G : ℤ := WholeSquareCanonicalFibres.content g
  let k := normalized g 1
  obtain ⟨u,_,fac⟩ := WholeSquareCyclicContent.integral_factors hg prim
  let p := WholeSquareCanonicalPrimitive.transProd g 1
  have dvd : G^2∣p := ⟨_,WholeSquareCyclicContent.transProd_factored hg prim fac 1⟩
  have key : G^2*k=p := Int.mul_ediv_cancel' dvd
  have c : topLeft g=(g 1 1)^3 := by
    unfold topLeft
    linarith only [AxialSearch.rectangle hg 1 0 1 0]
  change (g 0 0*g 2 2)^3*topLeft g=k^3*G^6
  rw [c,show k^3*G^6=(G^2*k)^3 by ring,key]
  change (g 0 0*g 2 2)^3*(g 1 1)^3=(g 0 0*g 1 1*g 2 2)^3
  ring

#print axioms weighted_face
#print axioms face_ratio
#print axioms remaining_exact
#print axioms selected_face
#print axioms centre_difference
#print axioms prescribed_centre
#print axioms diagonal_minor_difference
#print axioms centre_correction
#print axioms cube_spacing
#print axioms content_update
#print axioms identity_sixth

end OMA.SemiMagicCubes.WholeSquareCentreMinor
