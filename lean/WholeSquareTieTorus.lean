import WholeSquareFourMixedInvariant
import WholeSquareScoreDoubleBranch

/-! The two exact transversal ties on the elliptic twist specified by the
square class of the six physical gaps. -/
namespace OMA.SemiMagicCubes.WholeSquareTieTorus

open ResearchClaims WholeSquarePrimitiveFiniteness
open WholeSquareCyclicGrowth (a b c x y z comparisons cube_balance)
open WholeSquareMixedCubicBand (lo hi ratio rectangle_hit)
open WholeSquareCanonicalFibres (FibreFinite)
open WholeSquareProjectiveUniform (ShiftFiniteness)

abbrev Three := Fin 3 → ℚ

def locus (D : ℚ) : Set Three := {v | ∃ w : Three,
  (∀ i, 0<v i ∧ w i≠0 ∧ v i^3+D*(w i)^2=1) ∧
  w 0+w 1+w 2+D*w 0*w 1*w 2=0}

private def second (a b c : ℚ) := a*b+a*c+b*c

def disc (k u v p q r : ℚ) := second (k^3) (u^3) (v^3) - second (p^3) (q^3) (r^3)

private theorem shifted {k u p q r : ℚ} (sum : k^3+u^3+u^3=p^3+q^3+r^3) :
    second (p^3-u^3) (q^3-u^3) (r^3-u^3) = -disc k u u p q r := by
  dsimp [second,disc]
  linear_combination 2*u^3*sum

private theorem factor {k u p q r : ℚ} (prod : k*u*u=p*q*r)
    (sum : k^3+u^3+u^3=p^3+q^3+r^3) :
    r^3*disc k u u p q r=(r^3-k^3)*(r^3-u^3)^2 := by
  dsimp [disc,second]
  linear_combination r^6*sum+congrArg (fun t : ℚ => t^3) prod

/-- The signed ordinates are canonical once e is chosen. No search for
a compatible choice of signs in the three quadratic lifts is needed. -/
theorem signed_points {k u p q r D e : ℚ} (kp : 0<k)
    (pp : 0<p) (qp : 0<q) (rp : 0<r) (en : e≠0)
    (pn : p≠u) (qn : q≠u) (rn : r≠u)
    (prod : k*u*u=p*q*r) (sum : k^3+u^3+u^3=p^3+q^3+r^3)
    (cl : disc k u u p q r=D*e^2) : ![k/p,k/q,k/r] ∈ locus D := by
  let h (s : ℚ) := s^3-u^3
  have hn {s : ℚ} (sn : s≠u) : h s≠0 := sub_ne_zero.mpr
    (fun eq => sn ((Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).injective eq))
  have curve {s : ℚ} (sp : 0<s) (sn : s≠u)
      (hs : s^3*disc k u u p q r=(s^3-k^3)*(h s)^2) :
      0<k/s ∧ e/h s≠0 ∧ (k/s)^3+D*(e/h s)^2=1 := by
    refine ⟨div_pos kp sp,div_ne_zero en (hn sn),?_⟩
    rw [cl] at hs
    field_simp [sp.ne',hn sn]
    linear_combination hs
  have P := factor (k:=k) (u:=u) (p:=q) (q:=r) (r:=p) (by linear_combination prod)
    (by linear_combination sum)
  have Q := factor (k:=k) (u:=u) (p:=p) (q:=r) (r:=q) (by linear_combination prod)
    (by linear_combination sum)
  refine ⟨![e/h p,e/h q,e/h r],?_,?_⟩
  · intro i
    fin_cases i
    · apply curve pp pn
      simpa [h,disc,second,add_comm,add_left_comm,add_assoc,mul_comm] using P
    · apply curve qp qn
      simpa [h,disc,second,add_comm,add_left_comm,add_assoc,mul_comm] using Q
    · exact curve rp rn (factor prod sum)
  · change e/h p+e/h q+e/h r+D*(e/h p)*(e/h q)*(e/h r)=0
    have H := shifted sum
    rw [cl] at H
    change second (h p) (h q) (h r) = -(D*e^2) at H
    dsimp [second] at H
    field_simp [hn pn,hn qn,hn rn]
    linear_combination e*H

/-- Over the quadratic splitting field the ordinate equation is one
multiplicative relation for the three Cayley functions. -/
theorem cayley_product {K : Type*} [Field K] [CharZero K] {s a b c : K}
    (sa : 1-s*a≠0) (sb : 1-s*b≠0) (sc : 1-s*c≠0) (sn : s≠0) :
    (1+s*a)/(1-s*a)*((1+s*b)/(1-s*b))*((1+s*c)/(1-s*c))=1 ↔
      a+b+c+s^2*a*b*c=0 := by
  rw [div_mul_div_comm,div_mul_div_comm,div_eq_iff (mul_ne_zero (mul_ne_zero sa sb) sc)]
  constructor
  · intro h
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:K)≠0) sn)
    linear_combination h
  · intro h
    linear_combination 2*s*h

/-- On z²=1-x³ the two x-coordinates of translation by the flexes
(0,±1) are obtained by the chord law on (X,Y)=(-x,z). -/
theorem flex_abscissae {K : Type*} [Field K] {x z : K} (xn : x≠0)
    (onCurve : z^2=1-x^3) :
    -(((z-1)/x)^2+x) = -2*(1-z)/x^2 ∧
    -(((z+1)/x)^2+x) = -2*(1+z)/x^2 := by
  constructor <;> field_simp [xn] <;> linear_combination -onCurve

theorem flex_sum {K : Type*} [Field K] {x z : K} :
    -2*(1-z)/x^2 + -2*(1+z)/x^2 = -4/x^2 := by ring

/-- Valid even if the ordinate of the point in the split model is nonreal. -/
theorem positive_excludes_orbit {x p q : ℚ} (xp : 0<x) (pp : 0<p) (qp : 0<q) :
    p+q≠ -4/x^2 := by
  have n : -4/x^2<0 := div_neg_of_neg_of_pos (by norm_num) (pow_pos xp _)
  exact (n.trans (add_pos pp qp)).ne'

theorem grid_disc {g : Grid ℤ} (hg : g∈candidates) :
    disc (a g) (b g) (c g) (x g) (y g) (z g)=(SixGaps.gapProduct g:ℚ) := by
  have cell (i j : Fin 3) : (g i j)^3=(g i 0)^3+(g 0 j)^3-(g 0 0)^3 := by
    linarith only [hg.1.2.2.2.2 i j]
  unfold disc second
  norm_cast
  dsimp [a,b,c,x,y,z,WholeSquareCanonicalCyclic.cycle,WholeSquareCanonicalCyclic.trGrid]
  simp only [SixGaps.gapProduct,Fin.prod_univ_three,SixGaps.gap,SixGaps.transpose,mul_pow]
  dsimp [indexPair]
  rw [cell 1 1,cell 1 2,cell 2 1,cell 2 2]
  ring

theorem grid_prod (g : Grid ℤ) :
    (a g:ℚ)*b g*c g=(x g:ℚ)*y g*z g := by
  norm_cast
  dsimp [a,b,c,x,y,z,WholeSquareCanonicalCyclic.cycle,WholeSquareCanonicalCyclic.trGrid]
  ring

private theorem physical_ratios {g : Grid ℤ} (hg : g∈candidates) :
    ratio g 2 2=(a g:ℚ)/x g ∧ ratio g 0 0=(a g:ℚ)/y g ∧
    ratio g 0 2=(b g:ℚ)/z g ∧ ratio g 2 0=(c g:ℚ)/z g := by
  have nz (i j : Fin 3) : (g i j : ℚ)≠0 := by exact_mod_cast (hg.1.2.1 i j).ne'
  change (g 0 0:ℚ)*g 1 1/(g 0 1*g 1 0)=_ ∧
    (g 1 1:ℚ)*g 2 2/(g 1 2*g 2 1)=_ ∧
    (g 1 0:ℚ)*g 2 1/(g 1 1*g 2 0)=_ ∧
    (g 0 1:ℚ)*g 1 2/(g 0 2*g 1 1)=_
  dsimp [a,b,c,x,y,z,WholeSquareCanonicalCyclic.cycle,WholeSquareCanonicalCyclic.trGrid]
  push_cast
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp [nz]

def squareClass (g : Grid ℤ) (D : ℚ) : Prop :=
  ∃ e : ℚ, e≠0 ∧ (SixGaps.gapProduct g:ℚ)=D*e^2

/-- The odd tie interchanges the parities and uses the negative twist.
The ratios for both ties come from genuine distinct physical rectangles. -/
theorem grid_points {g : Grid ℤ} (hg : g∈candidates) {D : ℚ} (cl : squareClass g D) :
    (b g=c g → ![(a g:ℚ)/x g,(a g:ℚ)/y g,(a g:ℚ)/z g] ∈ locus D) ∧
    (x g=y g → ![(z g:ℚ)/b g,(z g:ℚ)/c g,(z g:ℚ)/a g] ∈ locus (-D)) := by
  obtain ⟨e,en,de⟩ := cl
  have d := (grid_disc hg).trans de
  have m := grid_prod g
  have s : (a g:ℚ)^3+(b g:ℚ)^3+(c g:ℚ)^3=(x g:ℚ)^3+(y g:ℚ)^3+(z g:ℚ)^3 := by
    exact_mod_cast cube_balance hg.1
  obtain ⟨ap,ax,ay,xb,yb,xc,_,bz,cz⟩ := comparisons hg.1
  constructor
  · intro eq
    rw [←eq] at m s d
    apply signed_points (u:=(b g:ℚ)) (e:=e) (by exact_mod_cast ap) (by exact_mod_cast ap.trans ax)
      (by exact_mod_cast ap.trans ay) (by exact_mod_cast ((ap.trans ax).trans xb).trans bz) en
      (by exact_mod_cast xb.ne) (by exact_mod_cast yb.ne) (by exact_mod_cast bz.ne') m s d
  · intro eq
    rw [←eq] at m s d
    apply signed_points (u:=(x g:ℚ)) (e:=e) (by exact_mod_cast ((ap.trans ax).trans xb).trans bz)
      (by exact_mod_cast (ap.trans ax).trans xb) (by exact_mod_cast (ap.trans ax).trans xc)
      (by exact_mod_cast ap) en (by exact_mod_cast xb.ne') (by exact_mod_cast xc.ne')
      (by exact_mod_cast ax.ne)
    · linear_combination -m
    · linear_combination -s
    · dsimp [disc,second] at d ⊢
      linear_combination -d

def Tied (g : Grid ℤ) := b g=c g ∨ x g=y g

/-- Only geometric finiteness of the explicit elliptic locus and the
existing two-rectangle fibre inputs are assumed. -/
theorem finite_tied (RF : FibreFinite) (SF : ShiftFiniteness) {S : Set ℚ} (fs : S.Finite)
    (geo : ∀ D ∈ S, (locus D).Finite ∧ (locus (-D)).Finite) :
    {g ∈ candidates | Tied g ∧ ∃ D∈S,squareClass g D}.Finite := by
  let L := ⋃ D∈S, (locus D ∪ locus (-D))
  have fL : L.Finite := fs.biUnion fun D h => (geo D h).1.union (geo D h).2
  let V := ⋃ v∈L, Set.range v
  have fv : V.Finite := fL.biUnion fun _ _ => Set.finite_range _
  let M := V ∪ (fun t : ℚ => t⁻¹) '' V
  have fm : M.Finite := fv.union (fv.image _)
  apply (WholeSquareTwoRectangleLines.finite_two_distinct RF SF fm).subset
  rintro g ⟨hg,tie,D,hd,cl⟩
  obtain ⟨p,q,r,s⟩ := physical_ratios hg
  have take (v : Three) (h : v∈locus D ∪ locus (-D)) (i : Fin 3) : v i∈V :=
    Set.mem_iUnion₂.mpr ⟨v,Set.mem_iUnion₂.mpr ⟨D,hd,h⟩,i,rfl⟩
  rcases tie with h|h
  · have H := (grid_points hg cl).1 h
    exact ⟨hg,(2,2),(0,0),by decide,rectangle_hit hg (p ▸ Or.inl (take _ (Or.inl H) 0)),
      rectangle_hit hg (q ▸ Or.inl (take _ (Or.inl H) 1))⟩
  · have H := (grid_points hg cl).2 h
    have rev (n : ℚ) : ((z g:ℚ)/n)⁻¹=n/z g := inv_div ..
    refine ⟨hg,(0,2),(2,0),by decide,rectangle_hit hg ?_,rectangle_hit hg ?_⟩
    · rw [r]
      exact Or.inr ⟨_,take _ (Or.inr H) 0,rev _⟩
    · rw [s]
      exact Or.inr ⟨_,take _ (Or.inr H) 1,rev _⟩

#print axioms signed_points
#print axioms cayley_product
#print axioms flex_abscissae
#print axioms flex_sum
#print axioms positive_excludes_orbit
#print axioms grid_disc
#print axioms physical_ratios
#print axioms grid_points
#print axioms finite_tied
end OMA.SemiMagicCubes.WholeSquareTieTorus

