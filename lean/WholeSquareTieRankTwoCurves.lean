import WholeSquareTieGraphSections

/-! Boundary identities and the remaining genus budget for the full tied lift. -/
namespace OMA.SemiMagicCubes.WholeSquareTieRankTwoCurves

open WholeSquareTieAnomalous (ordValue centreValue)

section Boundary

variable {K : Type*} [Field K] [CharZero K]

theorem first_canonical {T v p q : K} (h₁ : T-1 ≠ 0)
    (hq : q=-2/(T-1)) (h : p+q+(T-1)/2*(p*q)=2+T*v) :
    (2+T*v)*(T-1) = -2 := by
  have hq' := (eq_div_iff h₁).mp hq
  linear_combination -(T-1)*h + (1+p*(T-1)/2)*hq'

theorem second_canonical {T v p q : K} (hne : 1+(T-1)/2*v ≠ 0)
    (hq : q=v) (h : p+q+(T-1)/2*(p*q)=2+T*v) : p=2 := by
  subst q
  apply mul_right_cancel₀ hne
  linear_combination h

theorem third_canonical {T v p q : K} (hne : 1+(T-1)/2*(2+T*v) ≠ 0)
    (hq : q=2+T*v) (h : p+q+(T-1)/2*(p*q)=2+T*v) : p=0 := by
  subst q
  apply mul_right_cancel₀ hne
  linear_combination h

theorem axial_radicals {T x : K} (hT : T ≠ 0) (h₁ : T-1 ≠ 0) :
    1-x = -(T-1)*(ordValue T x-2)/(2*T) ∧
      1-T*x = -(T-1)*ordValue T x/2 := by
  unfold ordValue
  constructor <;> field_simp [hT,h₁] <;> ring

theorem middle_radicals {T L x z : K} (hT : T ≠ 0) (h₁ : T-1 ≠ 0)
    (he : 1-T*L ≠ 0) (hxz : x*z=L) :
    (1-x)*(1-z)/(1-T*L) = -(T-1)*(centreValue T L x z-2)/(2*T) ∧
      (1-T*x)*(1-T*z)/(1-T*L) = -(T-1)*centreValue T L x z/2 := by
  have hd := mul_ne_zero h₁ he
  have hj : centreValue T L x z-2 = -2*T*(1-x)*(1-z)/((T-1)*(1-T*L)) := by
    unfold centreValue
    apply mul_right_cancel₀ hd
    rw [sub_mul, div_mul_cancel₀ _ hd, div_mul_cancel₀ _ hd]
    linear_combination -2*T*(T-1)*hxz
  constructor
  · rw [hj]
    field_simp [hT,h₁,he] <;> ring
  · unfold centreValue
    field_simp [h₁,he] <;> ring

end Boundary

section FlexOffsets

variable {G : Type*} [AddCommGroup G]

def selectedMark (S : G) (i j : Fin 3) : G :=
  ![![0,0,-S], ![-S,0,0], ![0,-S,0]] i j

def prescribedConstant (S : G) (i : Fin 3) : G := ![0,S,-S] i

def canonicalOffset (S : G) (j : Fin 3) : G := ![-S,0,S] j

theorem canonical_offset {S : G} (hS : 3 • S=0) {i j : Fin 3}
    (hij : i≠j) (c : G) (h : selectedMark S i j+c = prescribedConstant S i) :
    c=canonicalOffset S j := by
  have hh : S+S+S=0 := by linear_combination (norm := module) hS
  have tab : ∀ i j : Fin 3, i≠j →
      selectedMark S i j+canonicalOffset S j=prescribedConstant S i := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [selectedMark,prescribedConstant,canonicalOffset] <;>
      linear_combination (norm := module) -hh
  exact add_left_cancel (h.trans (tab i j hij).symm)

end FlexOffsets

/-- In the diagonal quotient the classes of the axis products and the middle
product are zero. The three interior cube classes then vanish separately. -/
theorem descended_profile_classes {D e F x z : ZMod 3}
    (hB : D+e=0) (hD : e+F=0) (hx : x=0) (hz : z=0) (hj : e+x+z=0) :
    D=0 ∧ e=0 ∧ F=0 := by
  have ee : e=0 := by simpa [hx,hz] using hj
  exact ⟨by simpa [ee] using hB, ee,by simpa [ee] using hD⟩

/-- The labels 0,1,2 correspond to ordinate values 0,2,infinity. -/
def atZero (e : ZMod 3) (i : Fin 3) : ZMod 3 := ![e,0,-e] i

def atTwo (e : ZMod 3) (i : Fin 3) : ZMod 3 := ![0,e,-e] i

theorem axial_ramification_label (i j : Fin 3) :
    ∀ e : ZMod 3, e≠0 →
      (atTwo e i-atZero e i+atTwo e j=0 ↔ j=i+1) := by
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem linear_label_residue (i j : Fin 3) :
    atTwo (1:ZMod 3) i-atZero 1 i+atTwo 1 j =
      (j.val:ZMod 3)-(i.val:ZMod 3)-1 := by
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem low_genus_lift_budget {g h e b : ℤ} (hg : 0≤g) (hg₁ : g≤1)
    (hh : h≤1) (he : 0<e) (hb : 0≤b)
    (rh : 3*(2*h-2)=e*(6*g-6+2*b)) :
    (g=1 ∧ b=0) ∨ (g=0 ∧ b≤3) := by
  have small : 6*g-6+2*b ≤ 0 := by
    by_contra hn
    have hp := mul_pos he (lt_of_not_ge hn)
    linarith
  omega

theorem surviving_graph_genera {g G b good bad : ℕ}
    (hg : g≤1) (hG : 2≤G) (rh : G+2=3*g+b)
    (phase : b%3=0) (sum : b=good+bad) (cap : good≤9)
    (lift : (g=1 ∧ bad=0) ∨ (g=0 ∧ bad≤3)) :
    G=4 ∨ G=7 ∨ G=10 := by omega

theorem one_good_node_budget {g G b good bad : ℕ}
    (hG : 2≤G) (rh : G+2=3*g+b) (phase : b%3=0)
    (sum : b=good+bad) (cap : good≤3)
    (lift : (g=1 ∧ bad=0) ∨ (g=0 ∧ bad≤3)) :
    G=4 ∧ ((g=1 ∧ bad=0) ∨ (g=0 ∧ bad=3)) := by omega

theorem two_independent_axes_budget {G b good bad : ℕ}
    (hG : 2≤G) (rh : G+2=b) (phase : b%3=0)
    (sum : b=good+bad) (cap : good≤3) (lift : bad≤3) :
    G=4 ∧ b=6 ∧ good=3 ∧ bad=3 := by omega

theorem two_bad_places_budget {G b good : ℕ} (hG : 2≤G)
    (rh : G+2=b) (phase : b%3=0) (sum : b=good+2) (cap : good≤9) :
    G=4 ∨ G=7 := by omega

theorem shared_branch_control {K : Type*} [Field K] {u X Y : K}
    (hn : u*(u-2) ≠ 0) (hx : X^3=u*(u-2)) (hy : Y^3=2*u*(2*u-2))
    (hu : u-2 ≠ 0) :
    (Y/X)^3=2*(2*u-2)/(u-2) := by
  rw [div_pow,hx,hy]
  apply (div_eq_div_iff hn hu).mpr
  ring

theorem family_reduction {profileDim : ℕ} (h : profileDim ≤ 2)
    (vert : 0 < profileDim) (noDom : profileDim ≠ 2) (noVertical : profileDim ≠ 1) :
    False := by omega

#print axioms first_canonical
#print axioms second_canonical
#print axioms third_canonical
#print axioms axial_radicals
#print axioms middle_radicals
#print axioms canonical_offset
#print axioms descended_profile_classes
#print axioms axial_ramification_label
#print axioms linear_label_residue
#print axioms low_genus_lift_budget
#print axioms surviving_graph_genera
#print axioms one_good_node_budget
#print axioms two_independent_axes_budget
#print axioms two_bad_places_budget
#print axioms shared_branch_control
#print axioms family_reduction

end OMA.SemiMagicCubes.WholeSquareTieRankTwoCurves
