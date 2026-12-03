import WholeSquarePrimitiveFiniteness
import WitnessSearch

/-! Finite covers of the complement of the nine cell divisors, and the Picard
quartics obtained on deleting one axial collision. The fundamental-group
theorem for graphic arrangements and Faltings are external geometric inputs. -/
namespace OMA.SemiMagicCubes.WholeSquareProjectiveUniform

open ResearchClaims

/-- The graph of the nine cell hyperplanes is bipartite. -/
def cross (i j : Fin 3 ⊕ Fin 3) : Prop := i.isLeft ≠ j.isLeft

theorem triangle_free (i j k : Fin 3 ⊕ Fin 3) : ¬ (cross i j ∧ cross j k ∧ cross k i) := by
  cases i <;> cases j <;> cases k <;> simp [cross]

abbrev Lattice (n : ℕ) := Fin n → ℤ

/-- Killing a common multiple of the coordinate meridians kills that multiple
of every winding vector, including one not initially in the cover subgroup. -/
theorem meridian_span {n : ℕ} (I : AddSubgroup (Lattice n)) (N : ℤ)
    (axis : ∀ i, N • Pi.single i (1 : ℤ) ∈ I) (x : Lattice n) : N • x ∈ I := by
  classical
  have e : N • x = ∑ i, x i • (N • Pi.single i (1 : ℤ)) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply, mul_comm]
  rw [e]
  exact I.sum_mem fun i _ => I.zsmul_mem (axis i) _

/-- An abelian quotient of the covering lattice after filling the boundary is
finite. The only topological input here is that lifted meridians die. -/
theorem finite_filled {n N : ℕ} [NeZero N] (H : AddSubgroup (Lattice n))
    {G : Type*} [AddCommGroup G] (f : H →+ G) (onto : Function.Surjective f)
    (meridians : ∀ i, (N : ℤ) • Pi.single i (1 : ℤ) ∈ f.ker.map H.subtype) : Finite G := by
  classical
  let chooseLift := Function.surjInv onto
  let residues (g : G) : Fin n → ZMod N := fun i => ((chooseLift g : Lattice n) i : ZMod N)
  apply Finite.of_injective residues
  intro a b hab
  have dvd (i : Fin n) : (N : ℤ) ∣ (chooseLift a : Lattice n) i - (chooseLift b : Lattice n) i :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (congrFun hab.symm i)
  choose w hw using dvd
  have diff : H.subtype (chooseLift a - chooseLift b) = (N : ℤ) • w := by
    funext i; exact hw i
  have mem := meridian_span (f.ker.map H.subtype) (N : ℤ) meridians w
  rw [← diff] at mem
  obtain ⟨k, hk, ek⟩ := mem
  have keq := H.subtype_injective ek
  have kzero : f k = 0 := hk
  have sectionEq (g : G) : f (chooseLift g) = g := Function.surjInv_eq onto g
  rw [keq, map_sub, sectionEq, sectionEq] at kzero
  exact sub_eq_zero.mp kzero

/-- Every meridian already bounds at a generic one-cell zero of the root
fourfold itself. Hence filling the zero cells kills the whole lattice. -/
theorem trivial_filled {n : ℕ} {G : Type*} [AddCommGroup G] (f : Lattice n →+ G)
    (onto : Function.Surjective f) (meridians : ∀ i, Pi.single i (1 : ℤ) ∈ f.ker) :
    Subsingleton G := by
  have zero (g : G) : g = 0 := by
    obtain ⟨x,rfl⟩ := onto g
    have h := meridian_span f.ker 1 (by simpa using meridians) x
    simpa using h
  exact ⟨fun a b => (zero a).trans (zero b).symm⟩

/-- The affine equation is c y³ = x (1-x³). -/
def quartic {K : Type*} [Field K] (c x y z : K) := x^4 + c*y^3*z - x*z^3

/-- The three formal partials of the homogeneous quartic have no common
projective zero in characteristic zero, for every nonzero twist. -/
theorem quartic_partials {K : Type*} [Field K] [CharZero K] {c x y z : K} (hc : c ≠ 0)
    (hx : 4*x^3-z^3=0) (hy : 3*c*y^2*z=0) (hz : c*y^3-3*x*z^2=0) :
    x=0 ∧ y=0 ∧ z=0 := by
  by_cases z0 : z=0
  · subst z
    simp_all
  · have y0 : y=0 := by simpa [hc, z0] using hy
    subst y
    have x0 : x=0 := by simpa [z0] using hz
    subst x
    simp_all

def tag (u : ℚ) := u*(1-u^3)

theorem pair_tag (a b : ℚ) (hb : b ≠ 0) : tag (a/b) = a*(b^3-a^3)/b^4 := by
  unfold tag; field_simp

theorem lift_iff (c u y : ℚ) : quartic c u y 1 = 0 ↔ tag u = c*y^3 := by
  unfold quartic tag; constructor <;> intro h <;> linear_combination -h

def ratios (c : ℚ) : Set ℚ := {u | ∃ y : ℚ, tag u = c*y^3}

/-- The untwisted Picard quartic has just the affine ratios 0 and 1,
over all of Q. No rank or Faltings input is needed for this twist. -/
theorem untwisted : ratios 1 = {0, 1} := by
  ext u
  constructor
  · rintro ⟨y,hy⟩
    by_contra outside
    have u0 : u ≠ 0 := fun e => outside (e ▸ Set.mem_insert _ _)
    have u1 : u ≠ 1 := fun e => outside (by simp [e])
    let a := u.num
    let b : ℤ := u.den
    have bq : (b : ℚ) ≠ 0 := by dsimp [b]; exact_mod_cast u.den_ne_zero
    have frac : (a : ℚ)/(b : ℚ) = u := by simpa [a,b] using u.num_div_den
    have cop : IsCoprime a b := Int.isCoprime_iff_nat_coprime.mpr (by simpa [a,b] using u.reduced)
    let D := b^3-a^3
    have ca : IsCoprime a D := by
      change IsCoprime a (b^3-a^3); rw [pow_succ a, IsCoprime.sub_mul_right_right_iff]
      exact cop.pow_right
    have cb : IsCoprime b D := by
      change IsCoprime b (b^3-a^3); rw [pow_succ b, IsCoprime.mul_sub_right_right_iff]
      exact cop.symm.pow_right
    have eq1 : (a : ℚ)*((b : ℚ)^3-(a : ℚ)^3) = y^3*(b : ℚ)^4 := by
      rw [← frac, pair_tag _ _ bq,one_mul] at hy
      exact (div_eq_iff (pow_ne_zero _ bq)).mp hy
    have eq2 : (((a*b^2)*D : ℤ) : ℚ) = (y*(b : ℚ)^2)^3 := by
      dsimp [D]; push_cast; linear_combination (b : ℚ)^2*eq1
    obtain ⟨k,hk⟩ := OMA.WitnessSearch.int_cube_of_rat_cube eq2
    obtain ⟨v,hv⟩ := Int.eq_pow_of_mul_eq_pow_odd_right (ca.mul_left cb.pow_left)
      (by decide : Odd 3) hk
    have av : (a : ℚ) ≠ 0 := fun e => u0 (by rw [← frac,e,zero_div])
    have vn : (v : ℚ) ≠ 0 := by
      intro vn
      have v0 : v=0 := by exact_mod_cast vn
      have eq : b^3=a^3 := by change b^3-a^3=v^3 at hv; simp [v0] at hv; omega
      have ba := (Odd.strictMono_pow (R := ℤ) (by decide : Odd 3)).injective eq
      exact u1 (by rw [← frac,ba,div_self av])
    apply fermatLastTheoremFor_iff_rat.mp fermatLastTheoremThree (a : ℚ) (v : ℚ) (b : ℚ) av vn bq
    exact_mod_cast (show a^3+v^3=b^3 by change b^3-a^3=v^3 at hv; linarith)
  · intro hu
    rcases Set.mem_insert_iff.mp hu with e|e
    · subst u; exact ⟨0,by norm_num [tag]⟩
    · have h : u=1 := e; subst u; exact ⟨0,by norm_num [tag]⟩

#print axioms untwisted
theorem untwisted_projective (x y z : ℚ) : quartic 1 x y z = 0 ↔
    (x=0 ∧ y=0) ∨ (x=z ∧ y=0) ∨ (x=0 ∧ z=0) := by
  constructor
  · intro h
    by_cases hz : z=0
    · subst z; exact Or.inr (Or.inr ⟨by simpa [quartic] using h,rfl⟩)
    · have eq : quartic 1 (x/z) (y/z) 1 = 0 := by
        unfold quartic at h ⊢
        field_simp [hz]; linear_combination h
      have mem : x/z ∈ ratios 1 := ⟨y/z,(lift_iff ..).mp eq⟩
      rw [untwisted] at mem
      rcases Set.mem_insert_iff.mp mem with e|e
      · have zero := (div_eq_zero_iff.mp e).resolve_right hz
        subst x
        exact Or.inl ⟨rfl, by simpa [quartic,hz] using h⟩
      · have eqxz : x=z := (div_eq_one_iff_eq hz).mp (show x/z=1 from e)
        subst x
        have yz : y^3*z=0 := by unfold quartic at h; linear_combination h
        exact Or.inr (Or.inl ⟨rfl,by simpa [hz] using yz⟩)
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> unfold quartic <;> ring

#print axioms untwisted_projective


def PicardFiniteness : Prop := ∀ c : ℚ, c ≠ 0 → (ratios c).Finite

/-- A finite collection of Picard twists accounts for only finitely many
edge ratios. Thus an infinite family of varying ratios requires infinitely
many twists even if the gaps are all in a single ordinary cube class. -/
theorem finite_ratio_menu (faltings : PicardFiniteness) {T : Set ℚ} (hT : T.Finite)
    (nz : ∀ c ∈ T, c ≠ 0) : (⋃ c ∈ T, ratios c).Finite :=
  hT.biUnion fun c hc => faltings c (nz c hc)

/-- If two outer root ratios can simultaneously approach zero in an
eight-cube family, both can simultaneously escape any fixed list of twists. -/
theorem outer_ratios_escape (pic : PicardFiniteness) {T : Set ℚ} (hT : T.Finite)
    (nz : ∀ c ∈ T, c ≠ 0) (E : ℚ → ℚ → Prop)
    (small : ∀ ε : ℚ, 0 < ε → ∃ u v, E u v ∧ 0 < u ∧ u < ε ∧ 0 < v ∧ v < ε) :
    ∃ u v, E u v ∧ (∀ c ∈ T, u ∉ ratios c) ∧ (∀ c ∈ T, v ∉ ratios c) := by
  let vals := ⋃ c ∈ T, ratios c
  have hv : vals.Finite := finite_ratio_menu pic hT nz
  obtain ⟨M,hm⟩ := (hv.image (fun u : ℚ => u⁻¹)).bddAbove
  let B : ℚ := |M|+1
  have bp : 0 < B := by dsimp [B]; positivity
  have bm : M < B := by dsimp [B]; linarith [le_abs_self M]
  obtain ⟨u,v,e,up,us,vp,vs⟩ := small B⁻¹ (inv_pos.mpr bp)
  have avoid {x : ℚ} (xp : 0 < x) (xs : x < B⁻¹) : ∀ c ∈ T, x ∉ ratios c := by
    intro c hc hx
    have xm : x ∈ vals := Set.mem_iUnion₂.mpr ⟨c,hc,hx⟩
    have bound : x⁻¹ ≤ M := hm ⟨x,xm,rfl⟩
    have contra := (inv_lt_inv₀ (inv_pos.mpr bp) xp).2 xs
    rw [inv_inv] at contra
    linarith
  exact ⟨u,v,e,avoid up us,avoid vp vs⟩

def shifts (b c : ℚ) : Set ℚ :=
  {t | ∃ y : ℚ, y^3 = (t+1)*(t+b^3)*(t+c^3)^2}

/-- The cyclic cubic has four branch points for 1 < b < c, hence genus two. -/
def ShiftFiniteness : Prop := ∀ b c : ℚ, 1 < b → b < c → (shifts b c).Finite

def withRow (b c : ℚ) : Set (Grid ℚ) :=
  {g | SortedRootGrid g ∧ g 0 0 = 1 ∧ g 0 1 = b ∧ g 0 2 = c}

theorem fixed_row_finite (shiftFin : ShiftFiniteness) (b c : ℚ) : (withRow b c).Finite := by
  by_cases order : 1 < b ∧ b < c
  · let code (g : Grid ℚ) (i : Fin 3) := g i 0^3-1
    have finite : {f : Fin 3 → ℚ | ∀ i, f i ∈ shifts b c}.Finite :=
      Set.Finite.pi' fun _ => shiftFin b c order.1 order.2
    apply Set.Finite.of_injOn (f := code) (ht := finite)
    · rintro g ⟨hg, ha, hb, hc⟩ i
      have eq1 := hg.2.2.2.2 i 1
      have eq2 := hg.2.2.2.2 i 2
      rw [ha,hb] at eq1; rw [ha,hc] at eq2
      have e1 : code g i + b^3 = g i 1^3 := by dsimp [code]; linarith
      have e2 : code g i + c^3 = g i 2^3 := by dsimp [code]; linarith
      refine ⟨g i 0 * g i 1 * g i 2^2, ?_⟩
      rw [e1,e2]; dsimp [code]; ring
    · rintro g ⟨hg,ga,gb,gc⟩ h ⟨hh,ha,hb,hc⟩ e
      have row : ∀ j, g 0 j = h 0 j := by intro j; fin_cases j <;> simp_all
      funext i j
      apply (Odd.strictMono_pow (R := ℚ) (by decide : Odd 3)).injective
      have ei : g i 0^3-1 = h i 0^3-1 := congrFun e i
      have eg := hg.2.2.2.2 i j
      rw [row 0,row j] at eg
      linarith [hh.2.2.2.2 i j]
  · apply Set.finite_empty.subset
    rintro g ⟨hg,ha,hb,hc⟩
    exact (order ⟨ha ▸ hb ▸ hg.2.2.1 0 (show (0:Fin 3)<1 by decide),
      hb ▸ hc ▸ hg.2.2.1 0 (show (1:Fin 3)<2 by decide)⟩).elim

def normalized : Set (Grid ℚ) := {g | SortedRootGrid g ∧ g 0 0 = 1}

def inMenu (T : Set ℚ) (b : ℚ) : Prop := ∃ c ∈ T, b⁻¹ ∈ ratios c

def rowMenu (T : Set ℚ) (g : Grid ℚ) : Prop := inMenu T (g 0 1) ∧ inMenu T (g 0 2)

def tr (g : Grid ℚ) : Grid ℚ := fun i j => g j i

theorem tr_normalized {g : Grid ℚ} (hg : g ∈ normalized) : tr g ∈ normalized := by
  obtain ⟨⟨inj,pos,rows,cols,add⟩,one⟩ := hg
  refine ⟨⟨?_,fun i j => pos j i,cols,rows,fun i j => ?_⟩, one⟩
  · intro i k j l h
    exact (inj h).symm
  · simpa only [tr, add_comm (g 0 i^3)] using add j i

theorem row_menu_finite (pic : PicardFiniteness) (shiftFin : ShiftFiniteness)
    {T : Set ℚ} (hT : T.Finite) (nz : ∀ c ∈ T, c ≠ 0) :
    {g ∈ normalized | rowMenu T g}.Finite := by
  let vals : Set ℚ := {b | inMenu T b}
  have fv : vals.Finite := by
    refine ((finite_ratio_menu pic hT nz).image (fun u : ℚ => u⁻¹)).subset ?_
    rintro b ⟨c,hc,hm⟩
    exact ⟨b⁻¹,Set.mem_iUnion₂.mpr ⟨c,hc,hm⟩,inv_inv b⟩
  apply (fv.biUnion fun b _ => fv.biUnion fun c _ => fixed_row_finite shiftFin b c).subset
  rintro g ⟨⟨hg,one⟩,h1,h2⟩
  exact Set.mem_iUnion₂.mpr ⟨g 0 1,h1,Set.mem_iUnion₂.mpr ⟨g 0 2,h2,hg,one,rfl,rfl⟩⟩

/-- The global input reduces to two scale-invariant cubic twist classes on
one of the two axes. The chosen axis may depend on the grid. -/
theorem finite_iff_menu_on (pic : PicardFiniteness) (shiftFin : ShiftFiniteness)
    (S : Set (Grid ℚ)) (sub : S ⊆ normalized) :
    S.Finite ↔ ∃ T : Set ℚ, T.Finite ∧ (∀ c ∈ T, c ≠ 0) ∧
      ∀ g ∈ S, rowMenu T g ∨ rowMenu T (tr g) := by
  constructor
  · intro hn
    let f (j : Fin 3) (g : Grid ℚ) := tag ((g 0 j)⁻¹)
    let T := ((f 1 '' S) ∪ (f 2 '' S)) \ {0}
    refine ⟨T,((hn.image (f 1)).union (hn.image (f 2))).sdiff,fun _ h => h.2,?_⟩
    intro g gS
    have hg := sub gS
    have member (j : Fin 3) (hj : 0 < j) (valid : f j g ∈ (f 1 '' S) ∪ (f 2 '' S)) :
        inMenu T (g 0 j) := by
      have gt := hg.1.2.2.1 0 hj
      rw [hg.2] at gt
      have p := inv_pos.mpr (lt_trans zero_lt_one gt)
      have u : (g 0 j)⁻¹ < 1 := (inv_lt_one₀ (lt_trans zero_lt_one gt)).mpr gt
      have cu := (Odd.strictMono_pow (R := ℚ) (by decide : Odd 3)) u
      have zp : 0 < tag ((g 0 j)⁻¹) := mul_pos p (sub_pos.mpr (by simpa using cu))
      exact ⟨f j g,⟨valid,zp.ne'⟩,1,by simp [f]⟩
    exact Or.inl ⟨member 1 (by decide) (Or.inl ⟨g,gS,rfl⟩),member 2 (by decide) (Or.inr ⟨g,gS,rfl⟩)⟩
  · rintro ⟨T,hT,nz,all⟩
    have hf := row_menu_finite pic shiftFin hT nz
    apply (hf.union (hf.image tr)).subset
    intro g gS
    have hg := sub gS
    obtain hm|hm := all g gS
    · exact Or.inl ⟨hg,hm⟩
    · exact Or.inr ⟨tr g,⟨tr_normalized hg,hm⟩,rfl⟩

#print axioms fixed_row_finite
#print axioms tr_normalized
#print axioms row_menu_finite
#print axioms finite_iff_menu_on

def normalize (g : Grid ℤ) : Grid ℚ := fun i j => (g i j : ℚ) / (g 0 0 : ℚ)

open WholeSquarePrimitiveFiniteness

theorem normalize_mem {g : Grid ℤ} (hg : g ∈ candidates) : normalize g ∈ normalized := by
  obtain ⟨⟨inj,pos,rows,cols,add⟩,_⟩ := hg
  have hp : (0 : ℚ) < g 0 0 := by exact_mod_cast pos 0 0
  refine ⟨⟨?_,?_,?_,?_,?_⟩,div_self hp.ne'⟩
  · intro i k j l e
    apply inj
    apply Int.cast_injective (α := ℚ)
    exact (div_left_inj' hp.ne').mp e
  · intro i j; exact div_pos (by exact_mod_cast pos i j) hp
  · intro i j l e; exact (div_lt_div_iff_of_pos_right hp).mpr (by exact_mod_cast rows i e)
  · intro j i k e; exact (div_lt_div_iff_of_pos_right hp).mpr (by exact_mod_cast cols j e)
  · intro i j; simp only [normalize, div_pow, ← add_div]
    exact congrArg (fun z : ℚ => z / (g 0 0 : ℚ)^3) (by exact_mod_cast add i j)

private theorem integral_scale {g h : Grid ℤ} (hg : g ∈ candidates)
    (hh : h ∈ candidates) (e : normalize g = normalize h) : g 0 0 ∣ h 0 0 := by
  let q : ℚ := (h 0 0 : ℚ)/(g 0 0 : ℚ)
  have gi (i j) : (g i j : ℚ) ≠ 0 := by exact_mod_cast (hg.1.2.1 i j).ne'
  have hi : (h 0 0 : ℚ) ≠ 0 := by exact_mod_cast (hh.1.2.1 0 0).ne'
  have dvd (i j) : (q.den : ℤ) ∣ g i j := by
    have eij := congrFun (congrFun e i) j
    have eq : q = (h i j : ℚ)/(g i j : ℚ) := by
      change (g i j : ℚ)/(g 0 0 : ℚ) = (h i j : ℚ)/(h 0 0 : ℚ) at eij
      apply (div_eq_div_iff (gi 0 0) (gi i j)).mpr
      linear_combination (div_eq_div_iff (gi 0 0) hi).mp eij
    rw [eq,← Rat.divInt_eq_div]
    exact Rat.den_dvd _ _
  have dq : q.den = 1 := by
    by_contra hn
    obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd hn
    exact hg.2 p hp (fun i j => (show (p : ℤ) ∣ q.den by exact_mod_cast pd).trans (dvd i j))
  refine ⟨q.num,?_⟩
  apply Int.cast_injective (α := ℚ)
  push_cast
  have mq := Rat.mul_den_eq_num q
  rw [dq] at mq
  simp only [Nat.cast_one,mul_one] at mq
  rw [← mq]
  dsimp [q]
  field_simp [gi 0 0]

theorem normalize_inj : Set.InjOn normalize candidates := by
  intro g hg h hh e
  have d1 := integral_scale hg hh e
  have d2 := integral_scale hh hg e.symm
  have root := le_antisymm (Int.le_of_dvd (hh.1.2.1 0 0) d1) (Int.le_of_dvd (hg.1.2.1 0 0) d2)
  have hn : (g 0 0 : ℚ) ≠ 0 := by exact_mod_cast (hg.1.2.1 0 0).ne'
  funext i j
  have eq := congrFun (congrFun e i) j
  simp only [normalize,← root] at eq
  exact_mod_cast (div_left_inj' hn).mp eq

theorem bounded_gap_iff_twists (pic : PicardFiniteness) (shiftFin : ShiftFiniteness) :
    (∃ B : ℤ, ∀ g ∈ candidates, ∃ H, Axial g H ∧ H ≤ B) ↔
      ∃ T : Set ℚ, T.Finite ∧ (∀ c ∈ T, c ≠ 0) ∧
        ∀ g ∈ candidates, rowMenu T (normalize g) ∨ rowMenu T (tr (normalize g)) := by
  rw [← finite_iff_bounded_gap]
  have em : (normalize '' candidates).Finite ↔ candidates.Finite :=
    ⟨fun h => Set.Finite.of_finite_image h normalize_inj, fun h => h.image _⟩
  rw [← em, finite_iff_menu_on pic shiftFin _ (Set.image_subset_iff.mpr fun _ hg => normalize_mem hg)]
  simp only [Set.forall_mem_image]

#print axioms normalize_mem
#print axioms normalize_inj
#print axioms bounded_gap_iff_twists


#print axioms triangle_free
#print axioms trivial_filled
#print axioms outer_ratios_escape
#print axioms meridian_span
#print axioms finite_filled
#print axioms quartic_partials
#print axioms pair_tag
#print axioms lift_iff
#print axioms finite_ratio_menu

end OMA.SemiMagicCubes.WholeSquareProjectiveUniform

