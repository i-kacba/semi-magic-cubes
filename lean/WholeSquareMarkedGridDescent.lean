import WholeSquareMarkedGridDescentEisenstein
import WholeSquareMarkedGridDescentMaps
import WholeSquareNineRankSample

/-! The original marked sample has simultaneous local grids at every finite
set of primes and has no sorted rational cube grid. -/
namespace OMA.SemiMagicCubes.WholeSquareMarkedGridDescent

open RectangleQuotientRankDual
open WholeSquareQTwoDescent (cube₀ cube₁ primitive_rat smul3)

local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

private theorem descent_step {t v w : ℤ} (hp : Primitive t v w) (hh : Hesse t v w)
    (ht : t≠0) (hv : v≠0) (hw : w≠0) :
    ∃ T V W : ℤ, Primitive T V W ∧ Hesse T V W ∧ T≠0 ∧ V≠0 ∧ W≠0 ∧
      padicValInt 3 (T*V*W) < padicValInt 3 (t*v*w) := by
  obtain ⟨r,s,e,hrp,hH,_,hs0,he0,h37,hbound⟩ := rotate_to_line hp hh ht hv hw
  obtain ⟨γ,j,hγ⟩ := eisenstein_cube hrp hH he0 h37
  obtain ⟨hD,hDual⟩ := dual_map hH hγ
  obtain ⟨x,a,b,k,hTate,hx,heq⟩ := tate_of_dual hD (by exact_mod_cast he0)
  rw [hDual] at heq
  obtain ⟨a',b',c',hh',ha',hb',hc',htrip⟩ := lift_tate hTate hx
  obtain ⟨T,V,W,m,hp',hm,hw',hT,hV,hW⟩ := primitive_rat a' b' c' hc'
  have ht' : T≠0 := by
    rintro rfl
    exact mul_ne_zero hm ha' (by simpa using hT.symm)
  have hv' : V≠0 := by
    rintro rfl
    exact mul_ne_zero hm hb' (by simpa using hV.symm)
  have hH' := integral_of_scale hh' hT hV hW
  have etrip : trip (T : ℚ) (V : ℚ) (W : ℚ) = smul3 (m^9) (tatePhi x a b) := by
    rw [hT,hV,hW,trip_scale,htrip]
  have eV : (((trip T V W).2.1 : ℤ) : ℚ) = (trip (T : ℚ) (V : ℚ) (W : ℚ)).2.1 := by
    simp only [trip,phi,WholeSquareQTwoDescent.norm,cube₀]; push_cast; ring
  have eW : (((trip T V W).2.2 : ℤ) : ℚ) = (trip (T : ℚ) (V : ℚ) (W : ℚ)).2.2 := by
    simp only [trip,phi,WholeSquareQTwoDescent.norm]; push_cast; ring
  have hcross : (trip T V W).2.1*e = (trip T V W).2.2*s := by
    have z : (((trip T V W).2.1*e : ℤ) : ℚ) = (((trip T V W).2.2*s : ℤ) : ℚ) := by
      push_cast
      rw [eV,eW,etrip,heq]
      simp only [smul3]
      ring
    exact_mod_cast z
  obtain ⟨hu₀,hu,hy₀,hy⟩ := trip_gain hp' hH' (mul_ne_zero (mul_ne_zero ht' hv') hw')
  have z := congrArg (padicValInt 3) hcross
  rw [padicValInt.mul hu₀ he0,hu,padicValInt.mul hy₀ hs0,hy] at z
  exact ⟨T,V,W,hp',hH',ht',hv',hw',by omega⟩

theorem hesse_coordinate_zero {t v w : ℚ} (h : Hesse t v w) :
    t=0 ∨ v=0 ∨ w=0 := by
  by_contra! h0
  obtain ⟨T,V,W,k,hp,hk,hw,ht,hv,hW⟩ := primitive_rat t v w h0.2.2
  have ht' : T≠0 := by rintro rfl; exact mul_ne_zero hk h0.1 (by simpa using ht.symm)
  have hv' : V≠0 := by rintro rfl; exact mul_ne_zero hk h0.2.1 (by simpa using hv.symm)
  have hH := integral_of_scale h ht hv hW
  suffices no : ∀ n : ℕ, ∀ T V W : ℤ, Primitive T V W → Hesse T V W →
      T≠0 → V≠0 → W≠0 → padicValInt 3 (T*V*W) ≠ n by
    exact no _ T V W hp hH ht' hv' hw rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro T V W hp hH ht hv hw hval
    obtain ⟨T',V',W',hp',hH',ht',hv',hw',hlt⟩ := descent_step hp hH ht hv hw
    exact ih _ (by simpa [hval] using hlt) T' V' W' hp' hH' ht' hv' hw' rfl

theorem plus_only_zero (X Y : ℚ) (h : WholeSquareShapeQuotients.Plus (37/27) X Y) : X=0 := by
  by_contra hx
  obtain ⟨t,v,w,hH,ht,hv,hw,_⟩ := lift_tate (tate_of_plus h)
    (div_ne_zero (mul_ne_zero (by norm_num) hx) (by norm_num))
  rcases hesse_coordinate_zero hH with e | e | e
  · exact ht e
  · exact hv e
  · exact hw e

open WholeSquareProductShape WholeSquareProductShape.Local WholeSquareProductShape.Local.Sample

theorem no_grid :
    ¬ ∃ (g : ResearchClaims.Grid ℚ) (h : ℚ),
      ResearchClaims.SortedRootGrid g ∧ Coordinates g k v w h :=
  WholeSquareNineRankSample.no_grid_of_zero_abscissas (.inr plus_only_zero)

theorem local_global_failure :
    (∀ S : Finset Nat.Primes, ∃ h : ℚ, InRange v w h ∧ Passes S k v w h ∧
      (∀ i j, 0<value h i j) ∧ Function.Injective2 (value h) ∧
      ∀ p ∈ S, ∀ i j, @NonzeroCube p.val ⟨p.property⟩ (value h i j)) ∧
    (¬ ∃ (g : ResearchClaims.Grid ℚ) (h : ℚ),
      ResearchClaims.SortedRootGrid g ∧ Coordinates g k v w h) :=
  ⟨finite_grids,no_grid⟩

#print axioms descent_step
#print axioms hesse_coordinate_zero
#print axioms plus_only_zero
#print axioms no_grid
#print axioms local_global_failure

end OMA.SemiMagicCubes.WholeSquareMarkedGridDescent
