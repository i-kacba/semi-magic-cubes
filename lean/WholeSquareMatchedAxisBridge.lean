import WholeSquareMatchedAxisOrbits
import WholeSquareMatchedClassFibre

/-! The two cubic classes of the moving marked chart, on the primitive grids themselves. -/
namespace OMA.SemiMagicCubes.WholeSquareMatchedAxisBridge

open ResearchClaims (Grid)
open WholeSquarePrimitiveFiniteness (candidates)
open WholeSquareProjectiveUniform (normalize normalize_mem normalized tr tr_normalized ShiftFiniteness)
open WholeSquareMatchedAxisOrbits
open WholeSquareMatchedClassFibre (physicalL physicalV anchored)
open WholeSquareTwistCouplingProducts (prodGap CrossFiniteness DiagonalCover)
open WholeSquareTwistCouplingEscape (supported)
open WholeSquareMixedCubicBand (lo hi horizontalGap verticalGap)
open WholeSquareTransversalThreeClasses (axisProduct)
open WholeSquareScalarBoundaryArc (axialQuotient)

theorem normalized_anchor {g : Grid ℤ} (hg : g∈candidates) (i j : Fin 3) :
    anchoredRoot (normalize g) i j=anchored g i j := by
  have nz (i j : Fin 3) : (g i j : ℚ)≠0 := by exact_mod_cast (hg.1.2.1 i j).ne'
  unfold anchoredRoot WholeSquareProjectiveUniform.normalize anchored
  field_simp [nz]

theorem physical_read {g : Grid ℤ} (hg : g∈candidates) : physicalV g=line (normalize g) 0 := by
  let r := normalize g
  have hr : r∈normalized := normalize_mem hg
  have mono := Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)
  have dn : 1-anchoredRoot r 1 2^3≠0 := by
    rw [anchored_complement hr]
    exact div_ne_zero (mul_ne_zero (sub_pos.mpr (mono (hr.1.2.2.2.1 0 (show (0:Fin 3)<1 by decide)))).ne'
      (sub_pos.mpr (mono (hr.1.2.2.1 0 (show (0:Fin 3)<2 by decide)))).ne')
      (mul_ne_zero (pow_ne_zero _ (hr.1.2.1 1 0).ne') (pow_ne_zero _ (hr.1.2.1 0 2).ne'))
  unfold physicalV
  rw [←normalized_anchor hg,←normalized_anchor hg]
  apply (div_eq_iff dn).2
  exact (matched_direction hr).1.symm.trans (mul_comm _ _)

theorem normalized_products {g : Grid ℤ} (hg : g∈candidates) :
    prodGap (normalize g)=axisProduct (horizontalGap g)/(g 0 0:ℚ)^9 ∧
    prodGap (tr (normalize g))=axisProduct (verticalGap g)/(g 0 0:ℚ)^9 := by
  have nz : (g 0 0:ℚ)≠0 := by exact_mod_cast (hg.1.2.1 0 0).ne'
  constructor <;> simp only [prodGap,WholeSquareTwistCouplingBounds.gap,tr,WholeSquareProjectiveUniform.normalize,axisProduct,
    Fin.prod_univ_three,horizontalGap,verticalGap,show hi 0=2 by rfl,show hi 1=2 by rfl,
    show hi 2=1 by rfl,show lo 0=1 by rfl,show lo 1=0 by rfl,show lo 2=0 by rfl,div_pow] <;> field_simp [nz]

private theorem product_ne {r : Grid ℚ} (hr : r∈normalized) : prodGap r≠0 := by
  obtain ⟨a,b,eq,_⟩ := WholeSquareTwistCouplingProducts.axis_data hr
  intro z; rw [z,zero_div] at eq
  exact (mul_pos a (sub_pos.mpr b)).ne' eq

theorem two_classes {g : Grid ℤ} (hg : g∈candidates) :
    ∃ k w : ℚ, k≠0 ∧ w≠0 ∧
      physicalL g=(prodGap (tr (normalize g))/prodGap (normalize g))*k^3 ∧
      physicalV g*(1-physicalV g)=prodGap (normalize g)*w^3 := by
  obtain ⟨k,kn,e⟩ := WholeSquareMatchedClassFibre.matched_axial_class hg
  have h := normalize_mem hg
  obtain ⟨w,ew⟩ := elliptic_read h 0 (d:=prodGap (normalize g)) ⟨1,one_ne_zero,by ring⟩
  have wd : w≠0 := by
    intro z; rw [z] at ew
    have d := line_data h 0
    exact (mul_pos d.1 (sub_pos.mpr d.2.1)).ne' (by simpa using ew)
  obtain ⟨eh,ev⟩ := normalized_products hg
  have nz : (g 0 0:ℚ)≠0 := by exact_mod_cast (hg.1.2.1 0 0).ne'
  refine ⟨k,w,kn,wd,?_,by rw [physical_read hg]; exact ew⟩
  rw [e,ev,eh]
  unfold axialQuotient
  have axis_ne : axisProduct (horizontalGap g)≠0 := by
    intro z; apply product_ne h; rw [eh,z,zero_div]
  field_simp [nz,axis_ne]

private theorem supported_of_cube {x y k : ℚ} (yn : y≠0) (kn : k≠0) (eq : x=y*k^3)
    {S : Finset ℕ} (sup : supported S x) : supported S y := by
  intro p pr out; have : Fact p.Prime := ⟨pr⟩
  have h := sup p pr out
  rw [eq,padicValRat.mul yn (pow_ne_zero 3 kn),padicValRat.pow] at h
  push_cast at h
  omega

theorem marked_class_cap (C : CommonReadCover) (D : DiagonalCover) (F : CrossFiniteness)
    (sh : ShiftFiniteness) (S : Finset ℕ) : ∃ B : ℤ, ∀ g∈candidates,
    supported S (physicalL g) → supported S (physicalV g*(1-physicalV g)) → g 2 2≤B := by
  obtain ⟨M,cap⟩ := primitive_cap C D F sh S
  refine ⟨M,?_⟩
  intro g hg ls vs
  have h := normalize_mem hg
  have hn := product_ne h
  have vn := product_ne (tr_normalized h)
  obtain ⟨k,w,kn,wn,le,ve⟩ := two_classes hg
  have hs := supported_of_cube hn wn ve vs
  have rs := supported_of_cube (div_ne_zero vn hn) kn le ls
  apply cap g hg hs
  intro p pr out; have : Fact p.Prime := ⟨pr⟩
  have rel := rs p pr out
  have hor := hs p pr out
  rw [padicValRat.div vn hn] at rel
  omega

/-- Row readings from cubed rooted marks in row order. Transpose by interchanging B and C. -/
def profileRead (A B C D : ℚ) : Fin 3 → ℚ :=
  let v := (1-A)/(1-B)
  ![v,v*B/A,v*D/C]

theorem profile_relations {A B C D : ℚ} (ord : WholeSquareRectangleTorus.Ordered A B C D)
    (det : WholeSquareRectangleTorus.determinant A B C D) :
    let R := profileRead A B C D
    0<R 0 ∧ R 0<1 ∧ R 1<R 0 ∧ R 2<R 1 ∧ 0<R 2 ∧
    1-R 1=(1-R 0)/A ∧ 1-R 2=(1-R 0)/C := by
  obtain ⟨dp,db,dc,ba,ca,a1⟩ := ord
  have bp := dp.trans db
  have cp := dp.trans dc
  have ap := cp.trans ca
  have zp := sub_pos.mpr a1
  have den := sub_pos.mpr (ba.trans a1)
  have vp := div_pos zp den
  have v1 : (1-A)/(1-B)<1 := (div_lt_one den).2 (by linarith)
  unfold WholeSquareRectangleTorus.determinant at det
  have cross : B*C>A*D := by
    have e : (B*C-A*D)*(1-A)=(A-B)*(A-C) := by linear_combination A*det
    have pos := mul_pos (sub_pos.mpr ba) (sub_pos.mpr ca)
    have h := (mul_pos_iff_of_pos_right zp).mp (e.symm ▸ pos)
    linarith
  change 0<(1-A)/(1-B) ∧ (1-A)/(1-B)<1 ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
  refine ⟨vp,v1,?_,?_,div_pos (mul_pos vp dp) cp,?_,?_⟩
  · exact (div_lt_iff₀ ap).2 (mul_lt_mul_of_pos_left ba vp)
  · apply (div_lt_div_iff₀ cp ap).2
    simpa only [mul_assoc,mul_comm D A] using mul_lt_mul_of_pos_left cross vp
  · change 1-(1-A)/(1-B)*B/A=(1-(1-A)/(1-B))/A
    field_simp [ap.ne',den.ne']; ring
  · change 1-(1-A)/(1-B)*D/C=(1-(1-A)/(1-B))/C
    field_simp [cp.ne',den.ne']
    linear_combination det

theorem profile_recovers {A B C D : ℚ} (ord : WholeSquareRectangleTorus.Ordered A B C D)
    (det : WholeSquareRectangleTorus.determinant A B C D) :
    let R := profileRead A B C D
    A=(1-R 0)/(1-R 1) ∧ C=(1-R 0)/(1-R 2) ∧
    B=A*R 1/R 0 ∧ D=C*R 2/R 0 := by
  obtain ⟨vp,v1,r10,r21,_,e1,e2⟩ := profile_relations ord det
  obtain ⟨dp,_,dc,_,ca,_⟩ := ord
  have cp := dp.trans dc
  have ap := cp.trans ca
  constructor
  · apply (eq_div_iff (sub_pos.mpr (r10.trans v1)).ne').2
    rw [e1]; field_simp [ap.ne']
  constructor
  · apply (eq_div_iff (sub_pos.mpr (r21.trans (r10.trans v1))).ne').2
    rw [e2]; field_simp [cp.ne']
  constructor
  · apply (eq_div_iff vp.ne').2
    change B*((1-A)/(1-B))=A*(((1-A)/(1-B))*B/A)
    field_simp [ap.ne']
  · apply (eq_div_iff vp.ne').2
    change D*((1-A)/(1-B))=C*(((1-A)/(1-B))*D/C)
    field_simp [cp.ne']

theorem profile_excludes {a b c d : ℚ}
    (ord : WholeSquareRectangleTorus.Ordered (a^3) (b^3) (c^3) (d^3))
    (det : WholeSquareRectangleTorus.determinant (a^3) (b^3) (c^3) (d^3)) :
    ¬moving (profileRead (a^3) (b^3) (c^3) (d^3)) (profileRead (a^3) (c^3) (b^3) (d^3)) := by
  intro packet
  obtain ⟨_,agree,sum⟩ := moving_forces_exception packet
  obtain ⟨dp,db,dc,ba,ca,a1⟩ := ord
  have od : WholeSquareRectangleTorus.Ordered (a^3) (c^3) (b^3) (d^3) := ⟨dp,dc,db,ca,ba,a1⟩
  have ed : WholeSquareRectangleTorus.determinant (a^3) (c^3) (b^3) (d^3) := by
    simpa only [WholeSquareRectangleTorus.determinant,mul_comm (1-b^3) (1-c^3)] using det
  obtain ⟨_,_,hi,lo,_,_,_⟩ := profile_relations ⟨dp,db,dc,ba,ca,a1⟩ det
  obtain ⟨_,_,_,_,_,e1,e2⟩ := profile_relations od ed
  have an : a≠0 := by intro h; rw [h] at ca; norm_num at ca; linarith
  have bn : b≠0 := by intro h; rw [h] at db; norm_num at db; linarith
  have cn : c≠0 := by intro h; rw [h] at dc; norm_num at dc; linarith
  have dn : d≠0 := by intro h; rw [h] at dp; norm_num at dp
  refine cube_corner_obstruction (r1:=profileRead (a^3) (b^3) (c^3) (d^3) 1)
    (c1:=profileRead (a^3) (c^3) (b^3) (d^3) 1) (lo.trans hi).ne' (div_ne_zero an bn)
    (div_ne_zero (mul_ne_zero an dn) (mul_ne_zero bn cn)) ?_ ?_ ?_ ?_ agree sum
  · change (a/b)^3*((1-a^3)/(1-b^3)*b^3/a^3)=(1-a^3)/(1-b^3)
    field_simp [an,bn]
  · rw [e1,e2]; field_simp [an,bn]
  · change (a*d/(b*c))^3*((1-a^3)/(1-b^3)*b^3/a^3)=(1-a^3)/(1-b^3)*d^3/c^3
    field_simp [an,bn,cn]
  · change (a*d/(b*c))^3*((1-a^3)/(1-c^3)*c^3/a^3)=(1-a^3)/(1-c^3)*d^3/b^3
    field_simp [an,bn,cn]

#print axioms profile_relations
#print axioms profile_recovers
#print axioms profile_excludes

#print axioms normalized_anchor
#print axioms physical_read
#print axioms normalized_products
#print axioms two_classes
#print axioms marked_class_cap
end OMA.SemiMagicCubes.WholeSquareMatchedAxisBridge
