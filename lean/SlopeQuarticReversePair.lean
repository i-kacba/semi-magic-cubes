import SlopeQuarticReverseFiniteness
import WholeSquareTwistCouplingBounds

/-! The common cube class makes a pair of fixed slopes sufficient. The
genus of the cyclic cover and the two uses of Faltings are external. -/
namespace OMA.SemiMagicCubes.SlopeQuarticReverse

open ResearchClaims RowSlopeSquare SlopeQuarticFibers
open WholeSquarePrimitiveFiniteness WholeSquareProjectiveUniform
open WholeSquareTwistCouplingBounds (colKey finite_key_fiber)

def U (k q : ℚ) : ℚ := 1+2*(k-1)*q-k*q^2

theorem numerator_product {k q y : ℚ} (e : y^2=D k q) :
    (U k q+y)*(U k q-y)=4*(k*q-1)^2*(q^2-q+1) := by
  have f : (U k q+y)*(U k q-y)-4*(k*q-1)^2*(q^2-q+1) = -(y^2-D k q) := by
    unfold U D; ring
  rw [e,sub_self,neg_zero] at f
  exact sub_eq_zero.mp f

theorem pole_data {q : ℚ} (q0 : q≠0) :
    U (1/q) q=3*(1-q) ∧ D (1/q) q=(3*(1-q))^2 := by
  constructor <;> simp only [U,D] <;> field_simp [q0] <;> ring

theorem infinity_data (q : ℚ) :
    (2*q-q^2)^2+3*q^4=4*q^2*(q^2-q+1) := by ring

theorem smaller_pole_regular {a b : ℚ} (a0 : 0<a) (ab : a<b) (cube : b^3<a) :
    0<D (1/a) b := by
  have u := sub_pos.mpr ((one_lt_div a0).mpr ab)
  have v := sub_pos.mpr ((div_lt_one a0).mpr cube)
  rw [window_shape,one_div,mul_comm a⁻¹ b,← div_eq_mul_inv,
    mul_comm a⁻¹ (b^3),← div_eq_mul_inv]
  positivity

theorem compatible_pole_example :
    let a : ℚ := 19/280
    let b : ℚ := 6859/28000
    0<a ∧ a<b ∧ b<1 ∧ b^3<a ∧ D (1/b) a=0 := by
  norm_num [D]

def pairRatios (a b : ℚ) : Set ℚ :=
  {k | ∃ y z d : ℚ, OnBranch k a y ∧ OnBranch k b z ∧ d^3*firstGap k b z=firstGap k a y}

/-- External input from the connected cubic cover of the biquadratic genus-one curve. -/
def PairFiniteness : Prop :=
  ∀ a b : ℚ, 0<a → a<b → b<1 → b^3<a → (pairRatios a b).Finite

theorem pair_square_cube {g : Grid ℚ} (hg : SortedRootGrid g) (i j : Fin 3) :
    ratio g ∈ pairRatios (slope g i) (slope g j) := by
  have gp := gap_pos hg (by decide : (0:Fin 3)<1)
  have lift (r : Fin 3) := (row_iff_quartic gp (slope_range hg r).1 (slope_range hg r).2).mp
    (positive_row hg r)
  obtain ⟨y,d,py,dp,ed⟩ := lift i
  obtain ⟨z,f,pz,_,ef⟩ := lift j
  refine ⟨y,z,f/d,py,pz,?_⟩
  rw [div_pow]; field_simp [dp.ne']
  exact ef.trans ed.symm

def startOverWidth (g : Grid ℚ) (i : Fin 3) : ℚ := g i 0/(g i 2-g i 0)

theorem dimensionless_equation {g : Grid ℚ} (hg : SortedRootGrid g) (i : Fin 3) :
    let k := ratio g
    let q := slope g i
    let u := startOverWidth g i
    3*(k*q-1)*u^2+3*(k*q^2-1)*u=1-k*q^3 := by
  let k := ratio g
  let q := slope g i
  let x := g i 0
  let d := g i 2-g i 0
  have dn : d ≠ 0 := (sub_pos.mpr (hg.2.2.1 i (by decide : (0:Fin 3)<2))).ne'
  have e : q*d=g i 1-g i 0 := div_mul_cancel₀ _ dn
  have b : d^3*((x/d+q)^3-(x/d)^3)=gap g 1 := by
    have eq : x+q*d=g i 1 := by rw [e]; dsimp [x]; ring
    have h := rowgap hg i 1
    rw [←eq] at h
    field_simp [dn]
    dsimp [x] at h ⊢
    linear_combination h
  have c : d^3*((x/d+1)^3-(x/d)^3)=gap g 2 := by
    have eq : x+d=g i 2 := by dsimp [x,d]; ring
    have h := rowgap hg i 2
    rw [←eq] at h
    field_simp [dn]
    dsimp [x] at h ⊢
    linear_combination h
  have rc : k*gap g 1=gap g 2 := div_mul_cancel₀ _ (gap_pos hg (by decide : (0:Fin 3)<1)).ne'
  have e : k*((x/d+q)^3-(x/d)^3)-((x/d+1)^3-(x/d)^3)=0 := by
    apply (mul_left_cancel₀ (pow_ne_zero 3 dn))
    linear_combination k*b-c+rc
  change 3*(k*q-1)*(x/d)^2+3*(k*q^2-1)*(x/d)=1-k*q^3
  linear_combination e

theorem integer_coefficients (K L m n : ℤ) (L0 : L≠0) (n0 : n≠0) (u : ℚ)
    (e : let k : ℚ := K/L; let q : ℚ := m/n;
      3*(k*q-1)*u^2+3*(k*q^2-1)*u=1-k*q^3) :
    (3*(n:ℚ)^2*(K*(m:ℚ)-L*(n:ℚ)))*u^2+
      (3*(n:ℚ)*(K*(m:ℚ)^2-L*(n:ℚ)^2))*u=L*(n:ℚ)^3-K*(m:ℚ)^3 := by
  have ln : (L:ℚ)≠0 := by exact_mod_cast L0
  have nn : (n:ℚ)≠0 := by exact_mod_cast n0
  dsimp only at e
  field_simp [ln,nn] at e
  linear_combination e

theorem key_of_same_slope {g h : Grid ℚ} (hg : SortedRootGrid g) (hh : SortedRootGrid h)
    {i : Fin 3} (qeq : slope g i=slope h i) (keq : ratio g=ratio h) :
    colKey i (tr g)=colKey i (tr h) := by
  let u := startOverWidth g i
  let v := startOverWidth h i
  let k := ratio h
  let q := slope h i
  have up : 0<u := div_pos (hg.2.1 i 0) (sub_pos.mpr (hg.2.2.1 i (by decide : (0:Fin 3)<2)))
  have vp : 0<v := div_pos (hh.2.1 i 0) (sub_pos.mpr (hh.2.2.1 i (by decide : (0:Fin 3)<2)))
  have e := dimensionless_equation hg i
  have f := dimensionless_equation hh i
  dsimp only at e f
  rw [qeq,keq] at e
  change 3*(k*q-1)*u^2+3*(k*q^2-1)*u=1-k*q^3 at e
  change 3*(k*q-1)*v^2+3*(k*q^2-1)*v=1-k*q^3 at f
  obtain ⟨z,pz⟩ := ordinates hh i
  have ka : 0<k*q-1 := sub_pos.mpr pz.2.2.1
  have kb : 0<1-k*q^3 := sub_pos.mpr pz.2.2.2.1
  have e0 : (u-v)*(3*(k*q-1)*u*v+(1-k*q^3))=0 := by linear_combination v*e-u*f
  have uv : u=v := sub_eq_zero.mp ((mul_eq_zero.mp e0).resolve_right (by positivity))
  have normalizeRow (x : Grid ℚ) (hx : SortedRootGrid x) :
      colKey i (tr x) = ![1,1+slope x i/startOverWidth x i,1+1/startOverWidth x i] := by
    have p := hx.2.1 i 0
    have w := sub_pos.mpr (hx.2.2.1 i (by decide : (0:Fin 3)<2))
    funext j
    fin_cases j <;> simp [colKey,tr,slope,startOverWidth,p.ne'] <;> field_simp [p.ne',w.ne'] <;> ring
  rw [normalizeRow g hg,normalizeRow h hh,qeq]
  change ![1,1+q/u,1+1/u]=![1,1+q/v,1+1/v]
  rw [uv]

theorem fixed_slope_and_ratio (S : ShiftFiniteness) (i : Fin 3) (a k : ℚ) :
    {g ∈ normalized | slope g i=a ∧ ratio g=k}.Finite := by
  by_cases used : ( {g ∈ normalized | slope g i=a ∧ ratio g=k} : Set (Grid ℚ)).Nonempty
  · obtain ⟨g,hg,gs,gr⟩ := used
    apply Set.Finite.of_injOn (f := tr) (ht := finite_key_fiber S i (colKey i (tr g)))
    · rintro h ⟨hh,hs,hr⟩
      exact ⟨tr_normalized hh,key_of_same_slope hh.1 hg.1 (hs.trans gs.symm) (hr.trans gr.symm)⟩
    · intro a _ b _ eq
      exact congrArg tr eq
  · rw [Set.not_nonempty_iff_eq_empty.mp used]
    exact Set.finite_empty

theorem fixed_pair_finite (F : PairFiniteness) (S : ShiftFiniteness) (i j : Fin 3) {a b : ℚ} (ab : a<b) :
    {g ∈ normalized | slope g i=a ∧ slope g j=b}.Finite := by
  by_cases used : ( {g ∈ normalized | slope g i=a ∧ slope g j=b} : Set (Grid ℚ)).Nonempty
  · obtain ⟨g,hg,ha,hb⟩ := used
    have ap : 0<a := ha ▸ (slope_range hg.1 i).1
    have b1 : b<1 := hb ▸ (slope_range hg.1 j).2
    obtain ⟨_,pa⟩ := ordinates hg.1 i
    obtain ⟨_,pb⟩ := ordinates hg.1 j
    have kp : 0<ratio g := div_pos (gap_pos hg.1 (by decide : (0:Fin 3)<2))
      (gap_pos hg.1 (by decide : (0:Fin 3)<1))
    have d : b^3<a :=
      (mul_lt_mul_iff_right₀ kp).mp (by
        have e := pb.2.2.2.1.trans pa.2.2.1
        rwa [ha,hb] at e)
    apply ((F a b ap ab b1 d).biUnion fun k _ => fixed_slope_and_ratio S i a k).subset
    rintro h ⟨hh,hs,ht⟩
    have mem := pair_square_cube hh.1 i j
    rw [hs,ht] at mem
    exact Set.mem_iUnion₂.mpr ⟨ratio h,mem,hh,hs,rfl⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp used]
    exact Set.finite_empty

def twoSmall (B : ℕ) (g : Grid ℚ) : Prop :=
  ∃ i j : Fin 3, i≠j ∧ (slope g i).den≤B ∧ (slope g j).den≤B

theorem two_small_finite (F : PairFiniteness) (S : ShiftFiniteness) (B : ℕ) :
    {g ∈ normalized | twoSmall B g}.Finite := by
  let T := {(a,b) : ℚ×ℚ | a ∈ smallSlopes B ∧ b ∈ smallSlopes B ∧ a<b}
  have tf : T.Finite := ((small_slopes_finite B).prod (small_slopes_finite B)).subset
    (fun _ z => ⟨z.1,z.2.1⟩)
  apply (Set.finite_iUnion fun i : Fin 3 => Set.finite_iUnion fun j : Fin 3 =>
    tf.biUnion fun z hz => fixed_pair_finite F S i j hz.2.2).subset
  rintro h ⟨hh,i,j,ne,hi,hj⟩
  have ini := slopes_injective hh.1
  have put (i j : Fin 3) (hi : (slope h i).den≤B) (hj : (slope h j).den≤B)
      (lt : slope h i<slope h j) :
      ∃ (a b : ℚ), (a,b) ∈ T ∧ slope h i=a ∧ slope h j=b := by
    have li := slope_range hh.1 i
    have lj := slope_range hh.1 j
    exact ⟨_,_,⟨⟨li.1,li.2,hi⟩,⟨lj.1,lj.2,hj⟩,lt⟩,rfl,rfl⟩
  rcases lt_or_gt_of_ne (show slope h i≠slope h j from fun e => ne (ini e)) with lt|lt
  · obtain ⟨a,b,t,e,f⟩ := put i j hi hj lt
    exact Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion₂.mpr ⟨(a,b),t,hh,e,f⟩⟩⟩
  · obtain ⟨a,b,t,e,f⟩ := put j i hj hi lt
    exact Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion₂.mpr ⟨(a,b),t,hh,e,f⟩⟩⟩

def boundedPair (B : ℕ) : Set (Grid ℤ) := {g ∈ candidates |
  twoSmall B (normalize g) ∨ twoSmall B (tr (normalize g))}

theorem bounded_pair_finite (F : PairFiniteness) (S : ShiftFiniteness) (B : ℕ) :
    (boundedPair B).Finite := by
  let A := {g ∈ normalized | twoSmall B g}
  have af : A.Finite := two_small_finite F S B
  apply Set.Finite.of_injOn (f := normalize) (ht := af.union (af.image tr))
  · rintro g ⟨hg,h|h⟩
    · exact Or.inl ⟨normalize_mem hg,h⟩
    · exact Or.inr ⟨tr (normalize g),⟨tr_normalized (normalize_mem hg),h⟩,rfl⟩
  · exact normalize_inj.mono (fun _ hg => hg.1)

#print axioms numerator_product
#print axioms pole_data
#print axioms infinity_data
#print axioms smaller_pole_regular
#print axioms compatible_pole_example
#print axioms pair_square_cube
#print axioms dimensionless_equation
#print axioms integer_coefficients
#print axioms key_of_same_slope
#print axioms fixed_slope_and_ratio
#print axioms fixed_pair_finite
#print axioms two_small_finite
#print axioms bounded_pair_finite

end OMA.SemiMagicCubes.SlopeQuarticReverse

