import WholeSquareMatchedCommonStep
import WholeSquareAxialOrbifold

/-! Arithmetic of the discriminant term for the six physical elliptic
readings. All geometric height estimates are explicit hypotheses. -/
namespace OMA.SemiMagicCubes.WholeSquareMatchedDiscriminantHeight

open ResearchClaims WholeSquarePrimitiveFiniteness WholeSquareMatchedCommonSupport
open WholeSquareAxialOrbifold (ratio tag orders orders_one_branch tag_order)
open scoped BigOperators

/-- At the three branch values the nonnegative contact has the same
residue modulo three as the elliptic cube tag, including the pole. -/
theorem contact_residue {p : ℕ} [Fact p.Prime] {a b : ℚ}
    (ha : a≠0) (hb : b≠0) (hs : a+b≠0) :
    ∃ k : ℤ, 0≤k ∧
      (orders p a b=(k,0,0) ∨ orders p a b=(0,k,0) ∨ orders p a b=(0,0,k)) ∧
      padicValRat p (tag (ratio a b))%3=k%3 ∧
      padicValRat p (tag (ratio a b))%3≤k := by
  obtain ⟨k,kp,bk⟩ := orders_one_branch (p:=p) ha hb hs
  refine ⟨k,kp,bk,?_,?_⟩
  · rw [tag_order ha hb hs]
    rcases bk with h|h|h <;> rw [h] <;> dsimp <;> omega
  · rw [tag_order ha hb hs]
    rcases bk with h|h|h <;> rw [h] <;> dsimp <;> omega

/-- Installing this packet uses the three complete rows or columns,
and includes the physical center. -/
theorem physical_contact {g : Grid ℚ} (hg : g∈WholeSquareProjectiveUniform.normalized)
    (i : Fin 3) {p : ℕ} [Fact p.Prime] :
    let T := WholeSquareMatchedAxisOrbits.line g i
    ∃ k : ℤ, 0≤k ∧
      (orders p T (1-T)=(k,0,0) ∨ orders p T (1-T)=(0,k,0) ∨
        orders p T (1-T)=(0,0,k)) ∧
      padicValRat p (WholeSquareTwistCouplingProducts.prodGap g)%3=k%3 ∧
      padicValRat p (WholeSquareTwistCouplingProducts.prodGap g)%3≤k := by
  let T := WholeSquareMatchedAxisOrbits.line g i
  have data := WholeSquareMatchedAxisOrbits.line_data hg i
  have tn : T≠0 := data.1.ne'
  have sn : 1-T≠0 := sub_ne_zero.mpr data.2.1.ne'
  have sum : T+(1-T)=1 := by ring
  have dn : T+(1-T)≠0 := by simpa only [sum] using (one_ne_zero : (1:ℚ)≠0)
  have e : ratio T (1-T)=T := by unfold ratio; rw [sum,div_one]
  obtain ⟨k,kp,bk,res,low⟩ := contact_residue (p:=p) tn sn dn
  rw [e] at res low
  let d := WholeSquareTwistCouplingProducts.prodGap g
  obtain ⟨w,hw⟩ := WholeSquareMatchedAxisOrbits.elliptic_read hg i
    (d:=d) ⟨1,one_ne_zero,by ring⟩
  change T*(1-T)=d*w^3 at hw
  have nz := mul_ne_zero tn sn
  have wd : w≠0 := by intro x; exact nz (by simpa [x] using hw)
  have dd : d≠0 := by intro x; exact nz (by simpa [x] using hw)
  unfold tag at res low
  rw [hw,padicValRat.mul dd (pow_ne_zero 3 wd),padicValRat.pow] at res low
  push_cast at res low
  dsimp only [d] at res low
  exact ⟨k,kp,bk,by omega,by omega⟩

def axisMass (S : Finset ℕ) (d : ℕ → Fin 3) (w : ℕ → ℝ) : ℝ :=
  ∑ p∈S, (d p : ℕ)*w p

def covered (S : Finset ℕ) (d e : ℕ → Fin 3) (w : ℕ → ℝ) : ℝ :=
  ∑ p∈S, if d p=0 ∧ e p=0 then 0 else w p

def shared (S : Finset ℕ) (d e : ℕ → Fin 3) (w : ℕ → ℝ) : ℝ :=
  ∑ p∈S, if d p≠0 ∧ e p≠0 then w p else 0

def second (S : Finset ℕ) (d : ℕ → Fin 3) (w : ℕ → ℝ) : ℝ :=
  ∑ p∈S, if d p=2 then w p else 0

def diagonal (S : Finset ℕ) (d e : ℕ → Fin 3) (w : ℕ → ℝ) : ℝ :=
  ∑ p∈S, if d p≠0 ∧ d p=e p then w p else 0

theorem mass_identity (S : Finset ℕ) (d e : ℕ → Fin 3) (w : ℕ → ℝ) :
    axisMass S d w+axisMass S e w=covered S d e w+shared S d e w+second S d w+second S e w := by
  have local_eq (a b : Fin 3) (x : ℝ) :
      (a:ℕ)*x+(b:ℕ)*x=(if a=0 ∧ b=0 then 0 else x)+
        (if a≠0 ∧ b≠0 then x else 0)+(if a=2 then x else 0)+(if b=2 then x else 0) := by
    have da : a=0 ∨ a=1 ∨ a=2 := by omega
    have db : b=0 ∨ b=1 ∨ b=2 := by omega
    rcases da with rfl|rfl|rfl <;> rcases db with rfl|rfl|rfl <;>
      norm_num [show (0:Fin 3)≠2 by decide,show (2:Fin 3)≠0 by decide,
        show (1:Fin 3)≠2 by decide,show (2:Fin 3)≠1 by decide] <;> ring
  unfold axisMass covered shared second
  simp only [←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ => local_eq (d p) (e p) (w p)

theorem diagonal_le_shared {S : Finset ℕ} {d e : ℕ → Fin 3} {w : ℕ → ℝ}
    (wp : ∀ p∈S, 0≤w p) : diagonal S d e w≤ shared S d e w := by
  unfold diagonal shared
  apply Finset.sum_le_sum
  intro p ps
  by_cases a : d p≠0 ∧ d p=e p
  · have b : d p≠0 ∧ e p≠0 := ⟨a.1,a.2 ▸ a.1⟩
    simp [a,b]
  · rw [if_neg a]
    split_ifs with b
    · exact wp p ps
    · exact le_rfl

/-- The factor 2/3 is the gap between the two triple-center credits
and the single tame discriminant contribution. -/
theorem conditional_budget {S : Finset ℕ} {d e : ℕ → Fin 3} {w : ℕ → ℝ}
    {exc disc ample eps Clocal Cdisc Cvojta : ℝ}
    (contact : (2/3)*(axisMass S d w+axisMass S e w)≤exc+Clocal)
    (discriminant : disc≤(2/3)*covered S d e w+Cdisc)
    (vojta : exc≤disc+eps*ample+Cvojta) :
    (2/3)*(shared S d e w+second S d w+second S e w)≤
      eps*ample+(Clocal+Cdisc+Cvojta) := by
  rw [mass_identity] at contact
  linarith only [contact,discriminant,vojta]

/-- On the branch carrying at least Z^δ of common support, a subpower
gcd estimate bounds log Z. The constant and exceptional set are inputs. -/
theorem logarithmic_cutoff {S : Finset ℕ} {d e : ℕ → Fin 3} {w : ℕ → ℝ}
    (wp : ∀ p∈S, 0≤w p) {logZ δ eps C : ℝ}
    (saving : 0<(2/3)*δ-36*eps)
    (grow : δ*logZ≤diagonal S d e w)
    (bound : (2/3)*(shared S d e w+second S d w+second S e w)≤36*eps*logZ+C) :
    logZ≤C/((2/3)*δ-36*eps) := by
  have s (f : ℕ → Fin 3) : 0≤ second S f w := by
    unfold second
    exact Finset.sum_nonneg fun p ps => by split_ifs <;> first | exact wp p ps | positivity
  apply (le_div_iff₀ saving).2
  nlinarith only [diagonal_le_shared (d:=d) (e:=e) wp,grow,bound,s d,s e]

/-- Riemann--Hurwitz on a connected geometric Kummer component.
The two inputs are the genus of the descended curve and the branch count. -/
theorem curve_budget {base genus r b : ℕ} (rank : r=1 ∨ r=2)
    (RH : (2:ℤ)*genus-2=3^r*(2*(base:ℤ)-2)+2*3^(r-1)*b) :
    (base=0 → 4≤b → (r=1 → 2≤genus) ∧ (r=2 → 4≤genus)) ∧
      (base=1 → 2≤b → (r=1 → 3≤genus) ∧ (r=2 → 7≤genus)) := by
  rcases rank with rfl|rfl <;> norm_num at RH <;> omega

#print axioms contact_residue
#print axioms physical_contact
#print axioms mass_identity
#print axioms diagonal_le_shared
#print axioms conditional_budget
#print axioms logarithmic_cutoff
#print axioms curve_budget

end OMA.SemiMagicCubes.WholeSquareMatchedDiscriminantHeight
