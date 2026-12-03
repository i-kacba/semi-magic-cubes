import WholeSquareScoreSexticLift
import WholeSquareCrossedTaxicab

/-! One product of four normalized axial cube gaps. -/
namespace OMA.SemiMagicCubes.WholeSquareCornerComplementProduct
open ResearchClaims WholeSquarePrimitiveFiniteness
open WholeSquareCanonicalFibres (ratio rectangle_fibre finite_two_ratios rectangle_det)
open WholeSquareShiftFinitenessBridge (points SmoothSexticFiniteness no_multiple_root)

def level (u v : ℚ) := (1-u^3)*(1-v^3)
def parameter (g : Grid ℤ) := level (ratio g 1) (ratio g 2)
def pairs (Q : ℚ) : Set (ℚ × ℚ) := {p | 0<p.1 ∧ 0<p.2 ∧ level p.1 p.2=Q}
def mark (p : ℚ × ℚ) : ℚ × ℚ :=
  let t := p.1/p.2
  (t,2*p.1^3-(t^3+1))

theorem marked {Q u v : ℚ} (hv : v≠0) (eq : level u v=Q) :
    mark (u,v)∈points (4*Q-2) 1 := by
  let t := u/v
  have h : t*v=u := div_mul_cancel₀ _ hv
  change (2*u^3-(t^3+1))^2=t^6+(4*Q-2)*t^3+1
  unfold level at eq
  rw [←h] at eq ⊢
  linear_combination 4*t^3*eq

theorem pairs_finite (F : SmoothSexticFiniteness) {Q : ℚ} (qp : 0<Q) (qs : Q<1) :
    (pairs Q).Finite := by
  have disc : (4*Q-2)^2≠4*(1:ℚ) := by
    have h := mul_pos qp (sub_pos.mpr qs)
    nlinarith
  have fs := F (4*Q-2) 1 (no_multiple_root (by norm_num) (by exact_mod_cast disc))
  apply Set.Finite.of_injOn (f:=mark) (ht:=fs)
  · intro p hp
    exact marked hp.2.1.ne' hp.2.2
  · rintro ⟨u,v⟩ hu ⟨a,b⟩ ha eq
    obtain ⟨t,s⟩ := Prod.mk.inj eq
    change u/v=a/b at t
    change 2*u^3-((u/v)^3+1)=2*a^3-((a/b)^3+1) at s
    rw [t] at s
    have ua : u=a := (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).injective
      (by linarith only [s])
    subst a
    have p : u≠0 := hu.1.ne'
    have a1 := (div_mul_cancel₀ u hu.2.1.ne')
    have b1 := (div_mul_cancel₀ u ha.2.1.ne')
    rw [←t] at b1
    have vb : v=b := mul_left_cancel₀ (div_ne_zero p hu.2.1.ne') (a1.trans b1.symm)
    rw [vb]

theorem physical_range {g : Grid ℤ} (hg : g∈candidates) :
    0<parameter g ∧ parameter g<1 := by
  obtain ⟨ap,al,_⟩ := rectangle_fibre hg (j:=1) (by decide)
  obtain ⟨bp,bl,_⟩ := rectangle_fibre hg (j:=2) (by decide)
  have mono := Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)
  have a : 0<1-(ratio g 1)^3 := sub_pos.mpr (by simpa using mono al)
  have b : 0<1-(ratio g 2)^3 := sub_pos.mpr (by simpa using mono bl)
  have small : 1-(ratio g 1)^3<1 := by linarith only [pow_pos ap 3]
  have small' : 1-(ratio g 2)^3<1 := by linarith only [pow_pos bp 3]
  exact ⟨mul_pos a b,(mul_lt_mul_of_pos_right small b).trans (by simpa using small')⟩

def axial (g : Grid ℤ) (i j : Fin 3) : ℚ :=
  ((g i j:ℚ)^3-(g 0 0:ℚ)^3)/(g i j:ℚ)^3

theorem rectangle_factor {g : Grid ℤ} (hg : g∈candidates) (j : Fin 3) :
    1-(ratio g j)^3=axial g 0 j*axial g j 0 := by
  have e : (g j j:ℚ)^3+(g 0 0:ℚ)^3=(g j 0:ℚ)^3+(g 0 j:ℚ)^3 := by
    exact_mod_cast hg.1.2.2.2.2 j j
  have id := rectangle_det e
  have nz (i k : Fin 3) : (g i k:ℚ)≠0 := by exact_mod_cast (hg.1.2.1 i k).ne'
  unfold ratio axial
  field_simp [nz]
  linear_combination id

theorem four_gaps {g : Grid ℤ} (hg : g∈candidates) :
    parameter g=axial g 0 1*axial g 1 0*(axial g 0 2*axial g 2 0) := by
  unfold parameter level
  rw [rectangle_factor hg,rectangle_factor hg]

def axes (g : Grid ℤ) := g 0 1*g 1 0*(g 0 2*g 2 0)
def gapNumerator (g : Grid ℤ) :=
  (g 0 1^3-g 0 0^3)*(g 1 0^3-g 0 0^3)*((g 0 2^3-g 0 0^3)*(g 2 0^3-g 0 0^3))

theorem reduced_denominator {g : Grid ℤ} (hg : g∈candidates) :
    (parameter g).den=((axes g)^3).natAbs / Int.gcd (gapNumerator g) ((axes g)^3) := by
  have nz (i j : Fin 3) : (g i j:ℤ)≠0 := (hg.1.2.1 i j).ne'
  have nz' (i j : Fin 3) : (g i j:ℚ)≠0 := by exact_mod_cast nz i j
  have an : axes g≠0 := mul_ne_zero (mul_ne_zero (nz 0 1) (nz 1 0))
    (mul_ne_zero (nz 0 2) (nz 2 0))
  have eq : parameter g = Rat.divInt (gapNumerator g) ((axes g)^3) := by
    rw [four_gaps hg,Rat.divInt_eq_div]
    unfold axial gapNumerator axes
    push_cast
    field_simp [nz'] <;> ring
  rw [eq,Rat.den_divInt,if_neg (pow_ne_zero 3 an),Int.gcd_comm]

theorem finite_menu (F : SmoothSexticFiniteness) {S : Set ℚ} (fs : S.Finite) :
    {g∈candidates | parameter g∈S}.Finite := by
  let valid := S ∩ Set.Ioo 0 1
  let all := ⋃ q∈valid, pairs q
  have fv : valid.Finite := fs.subset Set.inter_subset_left
  have fa : all.Finite := fv.biUnion fun q h => pairs_finite F h.2.1 h.2.2
  let T := Prod.fst '' all ∪ Prod.snd '' all
  have ft : T.Finite := (fa.image Prod.fst).union (fa.image Prod.snd)
  apply (finite_two_ratios (WholeSquareScoreSexticLift.rectangle_finite F) ft).subset
  rintro g ⟨hg,hs⟩
  obtain ⟨pos,small⟩ := physical_range hg
  let p := (ratio g 1,ratio g 2)
  have hp : p∈all := Set.mem_iUnion₂.mpr ⟨_,⟨hs,pos,small⟩,
    (rectangle_fibre hg (j:=1) (by decide)).1,(rectangle_fibre hg (j:=2) (by decide)).1,rfl⟩
  exact ⟨hg,Or.inl ⟨p,hp,rfl⟩,Or.inr ⟨p,hp,rfl⟩⟩

theorem finite_iff_uniform_denominator (F : SmoothSexticFiniteness) :
    candidates.Finite ↔ ∃ b : ℕ, ∀ g∈candidates, (parameter g).den≤b := by
  constructor
  · intro h
    obtain ⟨b,hb⟩ := (h.image (fun g => (parameter g).den)).bddAbove
    exact ⟨b,fun g hg => hb ⟨g,hg,rfl⟩⟩
  · rintro ⟨b,hb⟩
    apply (finite_menu F (WholeSquareCrossedTaxicab.smallRationals_finite b)).subset
    intro g hg
    exact ⟨hg,(physical_range hg).1,(physical_range hg).2,hb g hg⟩

#print axioms marked
#print axioms pairs_finite
#print axioms physical_range
#print axioms rectangle_factor
#print axioms four_gaps
#print axioms reduced_denominator
#print axioms finite_menu
#print axioms finite_iff_uniform_denominator
end OMA.SemiMagicCubes.WholeSquareCornerComplementProduct
