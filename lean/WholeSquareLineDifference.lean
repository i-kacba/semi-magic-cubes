import WholeSquareProjectiveUniform

/-! Arithmetic and group calculations for reconstruction from two
marked differences on each of two degree-three elliptic quotients. -/
namespace OMA.SemiMagicCubes.WholeSquareLineDifference

open ResearchClaims WholeSquarePrimitiveFiniteness WholeSquareProjectiveUniform

/-- After adjoining the real cube root of the gap, the elliptic
coordinates lie on a fixed Mordell model. -/
theorem fixed_mordell {F : Type*} [Field F] [CharZero F] {x y u : F}
    (gap : y^3-x^3=u^3) (neq : y ≠ x) :
    (36*(y+x)/(y-x))^2 = (12*u/(y-x))^3-432 := by
  field_simp [sub_ne_zero.mpr neq]
  linear_combination 1728*gap

/-- A rational order-three abscissa on the gap model makes the gap a cube. -/
theorem cube_of_three_abscissa {d X : ℚ} (dp : 0 < d)
    (hx : X^3=1728*d^2) : (12*d/X)^3=d := by
  have xn : X ≠ 0 := by
    intro e
    rw [e] at hx
    nlinarith only [hx,sq_pos_of_pos dp]
  rw [div_pow,hx]
  field_simp [dp.ne']
  ring

/-- The nonidentity rational order-two point, when present, sends a
positive ordinate to a negative ordinate. The variables are those in
the standard addition formula on a short Weierstrass model. -/
theorem two_torsion_reflects {F : Type*} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {X Y xi : F} (yp : 0 < Y) (xp : 0 < xi)
    (ne : X ≠ xi) (on_curve : Y^2=X^3-xi^3) :
    let m := Y/(X-xi)
    let X' := m^2-X-xi
    (-Y+m*(X-X') = -3*xi^2*Y/(X-xi)^2 ∧ -Y+m*(X-X') < 0) := by
  dsimp only
  have e : -Y+Y/(X-xi)*(X-( (Y/(X-xi))^2-X-xi)) = -3*xi^2*Y/(X-xi)^2 := by
    field_simp [sub_ne_zero.mpr ne]
    linear_combination -on_curve
  have hn : -3*xi^2*Y < 0 := by
    rw [show -3*xi^2*Y = -(3*xi^2*Y) by ring]
    exact neg_neg_of_pos (by positivity)
  exact ⟨e,by rw [e]; exact div_neg_of_neg_of_pos hn (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))⟩

/-- Two degree-two functions with different involutions separate points. The
premises are the group-law form of a fiber of a degree-two map. -/
theorem pair_injective {G U V : Type*} [AddCommGroup G]
    {f : G → U} {g : G → V} {s t : G} (st : s ≠ t)
    (hf : ∀ {P Q}, f P = f Q → P = Q ∨ P+Q=s)
    (hg : ∀ {P Q}, g P = g Q → P = Q ∨ P+Q=t) :
    Function.Injective (fun P => (f P,g P)) := by
  intro P Q e
  by_contra pq
  have fs := (hf (congrArg Prod.fst e)).resolve_left pq
  have gs := (hg (congrArg Prod.snd e)).resolve_left pq
  exact st (fs.symm.trans gs)

private theorem image_common {G : Type*} {f : G → G} {a b c u v : G} (uv : u ≠ v)
    (h₁ : f '' ({a,b} : Set G) = {a,u}) (h₂ : f '' ({a,c} : Set G) = {a,v}) :
    f a = a := by
  have one : f a ∈ ({a,u} : Set G) := h₁ ▸ ⟨a,by simp,rfl⟩
  have two : f a ∈ ({a,v} : Set G) := h₂ ▸ ⟨a,by simp,rfl⟩
  rcases (by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using one : f a = a ∨ f a = u) with equal | eu
  · exact equal
  rcases (by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using two : f a = a ∨ f a = v) with equal | ev
  · exact equal
  exact (uv (eu.symm.trans ev)).elim

/-- The common pole and common zero are intrinsic to an ordered pair of
degree-two functions. Coincident image curves therefore fix both marks
under the induced isomorphism of their normalizations. -/
theorem image_coincidence_fixes_marks {G : Type*} [AddCommGroup G]
    {phi : G → G} {A B d₁ d₂ e₁ e₂ : G} (e12 : e₁ ≠ e₂)
    (z₁ : phi '' ({B,A-d₁} : Set G) = {B,A-e₁})
    (z₂ : phi '' ({B,A-d₂} : Set G) = {B,A-e₂})
    (p₁ : phi '' ({A,B-d₁} : Set G) = {A,B-e₁})
    (p₂ : phi '' ({A,B-d₂} : Set G) = {A,B-e₂}) :
    phi A = A ∧ phi B = B := by
  have nz : A-e₁ ≠ A-e₂ := by simpa using e12
  have np : B-e₁ ≠ B-e₂ := by simpa using e12
  exact ⟨image_common np p₁ p₂,image_common nz z₁ z₂⟩

theorem positive_scale_is_not_unit {t : ℝ} (tp : 0 < t) (t1 : t < 1)
    {n : ℕ} (np : 0 < n) :
    t^n ≠ 1 := (pow_lt_one₀ tp.le t1 np.ne').ne


/-- The divisor comparison of a coincident image yields a root of unity
on the cubed abscissa. A positive unequal gap ratio rules it out. -/
theorem matched_image_impossible {G : Type*} [AddCommGroup G]
    {phi : G → G} {A B d₁ d₂ e₁ e₂ P : G} (e12 : e₁ ≠ e₂)
    (z₁ : phi '' ({B,A-d₁} : Set G) = {B,A-e₁})
    (z₂ : phi '' ({B,A-d₂} : Set G) = {B,A-e₂})
    (p₁ : phi '' ({A,B-d₁} : Set G) = {A,B-e₁})
    (p₂ : phi '' ({A,B-d₂} : Set G) = {A,B-e₂})
    {u : G → ℝ} (un : u P ≠ 0)
    (divisor : phi A = A → phi B = B →
      ∃ n : ℕ, 0 < n ∧ ∀ Q : G, (u (phi Q))^n=(u Q)^n)
    {t : ℝ} (tp : 0 < t) (t1 : t < 1) (match₀ : u (phi P)=t*u P) : False := by
  obtain ⟨ha,hb⟩ := image_coincidence_fixes_marks e12 z₁ z₂ p₁ p₂
  obtain ⟨n,np,h⟩ := divisor ha hb
  have eq := h P
  rw [match₀,mul_pow] at eq
  have z : (t^n-1)*(u P)^n=0 := by simpa only [sub_mul,one_mul,sub_eq_zero] using eq
  exact positive_scale_is_not_unit tp t1 np
    (sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right (pow_ne_zero _ un)))

/-- The three marked abscissae and the ratio of the two gaps determine
the full primitive grid. They are the coordinates furnished by the
fixed quotient after cubing the elliptic abscissa. -/
def startGap (g : Grid ℤ) (j : Fin 3) : ℚ :=
  (g 0 j : ℚ)^3-(g 0 0 : ℚ)^3

def code (g : Grid ℤ) : (Fin 3 → ℚ) × ℚ :=
  (fun i => (g i 0 : ℚ)^3/startGap g 1, startGap g 2/startGap g 1)

private theorem gap_pos {g : Grid ℤ} (hg : SortedRootGrid g) : 0 < startGap g 1 := by
  dsimp [startGap]
  apply sub_pos.mpr
  apply Odd.strictMono_pow (R := ℚ) (by decide : Odd 3)
  exact_mod_cast hg.2.2.1 0 (show (0:Fin 3)<1 by decide)

private theorem scaled_cell {g : Grid ℤ} (hg : SortedRootGrid g) (i j : Fin 3) :
    (g i j : ℚ)^3/startGap g 1 =
      (code g).1 i + (![0,1,(code g).2] : Fin 3 → ℚ) j := by
  have e := hg.2.2.2.2 i j
  have eq : (g i j : ℚ)^3 = (g i 0 : ℚ)^3+startGap g j := by
    dsimp [startGap]
    have eq' : (g i j : ℚ)^3+(g 0 0 : ℚ)^3=(g i 0 : ℚ)^3+(g 0 j : ℚ)^3 := by exact_mod_cast e
    linarith only [eq']
  rw [eq,add_div]
  unfold code
  fin_cases j
  · simp [startGap]
  · simp [div_self (gap_pos hg).ne']
  · rfl

theorem code_injective : Set.InjOn code candidates := by
  intro g hg h hh e
  have same (i j : Fin 3) : (g i j : ℚ)^3/startGap g 1 = (h i j : ℚ)^3/startGap h 1 := by
    rw [scaled_cell hg.1,scaled_cell hh.1,e]
  apply normalize_inj hg hh
  funext i j
  apply (Odd.strictMono_pow (R := ℚ) (by decide : Odd 3)).injective
  change ((g i j : ℚ)/(g 0 0 : ℚ))^3 = ((h i j : ℚ)/(h 0 0 : ℚ))^3
  have ratio (f : Grid ℤ) (hf : SortedRootGrid f) :
      ((f i j : ℚ)/(f 0 0 : ℚ))^3 =
        ((f i j : ℚ)^3/startGap f 1)/((f 0 0 : ℚ)^3/startGap f 1) := by
    have nz : (f 0 0 : ℚ) ≠ 0 := by exact_mod_cast (hf.2.1 0 0).ne'
    rw [div_pow,div_div_div_cancel_right₀ (gap_pos hf).ne']
  rw [ratio g hg.1,ratio h hh.1,same i j,same 0 0]

#print axioms fixed_mordell
#print axioms cube_of_three_abscissa
#print axioms two_torsion_reflects
#print axioms pair_injective
#print axioms image_coincidence_fixes_marks
#print axioms positive_scale_is_not_unit
#print axioms matched_image_impossible
#print axioms scaled_cell
#print axioms code_injective
end OMA.SemiMagicCubes.WholeSquareLineDifference
