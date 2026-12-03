import WholeSquareSpectralOneDirection

/-! Reconstruction of the six projective scores at fixed affine direction
when the common cubic class is allowed to vary. -/
namespace OMA.SemiMagicCubes.WholeSquareDirectionSurface
open WholeSquareSpectralOneDirection
open ResearchClaims WholeSquarePrimitiveFiniteness

def entry (β t : Triple) (i j : I) := t i-β j
def row (β t : Triple) (i : I) := cubic β (t i)
def col (β t : Triple) (j : I) := -cubic t (β j)
def delta (β t : Triple) := pair β-pair t
def shift (β t : Triple) := (prod t-prod β)/delta β t

theorem col_entries (β t : Triple) (j : I) :
    col β t j=entry β t 0 j*entry β t 1 j*entry β t 2 j := by
  dsimp [col,cubic,entry]; ring

theorem characteristic {β t : Triple} (sum : total β=total t) (u : ℚ) :
    cubic β u-cubic t u=delta β t*u+(prod t-prod β) := by
  dsimp [cubic,delta,pair,prod,total] at *
  linear_combination -u^2*sum

theorem common_affine {β t : Triple} (sum : total β=total t) (dn : delta β t≠0) :
    (∀ i,row β t i=delta β t*(shift β t+t i)) ∧
    (∀ j,col β t j=delta β t*(shift β t+β j)) := by
  have e (u : ℚ) : cubic β u-cubic t u=delta β t*(shift β t+u) := by
    rw [characteristic sum]
    unfold shift
    field_simp [dn]
    ring
  have z (v : Triple) (i : I) : cubic v (v i)=0 := by fin_cases i <;> simp [cubic]
  constructor
  · intro i; simpa [row,z] using e (t i)
  · intro j; simpa [col,z] using e (β j)

theorem product_relation (β t : Triple) : prod (row β t)=prod (col β t) := by
  dsimp [row,col,prod,cubic]; ring

theorem physical_table {g : Grid ℤ} (hg : g∈candidates) {e : Bool} {β : Triple}
    {m h : ℚ} (hn : h≠0) (branch : cubes (roots g e)=affine m h β) :
    let U := roots g e
    let V := roots g (!e)
    let t := normalized V m h
    (∀ i,row β t i=oriented g e*(V i/h)^3) ∧
    (∀ j,col β t j=oriented g e*(U j/h)^3) := by
  dsimp only
  let U := roots g e
  let V := roots g (!e)
  have br (j : I) : U j^3=m+h*β j := congrFun branch j
  obtain ⟨sum,prd,sec⟩ := physical_equations hg e
  have diff (u : ℚ) : cubic (cubes U) u-cubic (cubes V) u=oriented g e*u := by
    rw [characteristic sum]
    change (pair (cubes U)-pair (cubes V))*u+(prod (cubes V)-prod (cubes U))=_
    rw [sec,prd,sub_self,add_zero]
  have zero (v : Triple) (j : I) : cubic v (v j)=0 := by fin_cases j <;> simp [cubic]
  constructor
  · intro i
    have q := diff ((cubes V) i)
    rw [zero,sub_zero] at q
    change row β (normalized V m h) i=oriented g e*(V i/h)^3
    dsimp [row,cubic,normalized]
    field_simp [hn]
    simp only [cubic,cubes,br] at q
    linear_combination q
  · intro j
    have q := diff ((cubes U) j)
    rw [zero,zero_sub] at q
    change col β (normalized V m h) j=oriented g e*(U j/h)^3
    dsimp [col,cubic,normalized]
    field_simp [hn]
    simp only [cubic,cubes,br] at q
    rw [br j]
    linear_combination q

/-- All six projective score roots, with the same scale on both parities,
are recovered from Kummer data (four independent
radicands). Over the rationals the common product has a unique cube root. -/
theorem recover_scores {β t r a : Triple} (sum : total β=total t)
    (dn : delta β t≠0) (pivot : col β t 0≠0)
    (rr : ∀ i,row β t i=col β t 0*r i^3)
    (cc : ∀ j,col β t j=col β t 0*a j^3) :
    let d := delta β t
    let s := shift β t
    let h := d/col β t 0
    cubes r=affine (s*h) h t ∧ cubes a=affine (s*h) h β ∧
      prod r=prod a ∧ total (cubes r)=total (cubes a) := by
  obtain ⟨er,ec⟩ := common_affine sum dn
  have phys (v p : Triple) (eq : ∀ i,delta β t*(shift β t+v i)=col β t 0*p i^3) :
      cubes p=affine (shift β t*(delta β t/col β t 0)) (delta β t/col β t 0) v := by
    funext i
    dsimp [cubes,affine]
    field_simp [pivot]
    linear_combination -(eq i)
  have R := phys t r (fun i => (er i).symm.trans (rr i))
  have A := phys β a (fun i => (ec i).symm.trans (cc i))
  refine ⟨R,A,?_,?_⟩
  · apply (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).injective
    have factor (f u : Triple) (rel : ∀ i,f i=col β t 0*u i^3) :
        prod f=col β t 0^3*(prod u)^3 := by
      dsimp [prod]
      rw [rel 0,rel 1,rel 2]
      ring
    exact mul_left_cancel₀ (pow_ne_zero 3 pivot) ((factor _ r rr).symm.trans
      ((product_relation β t).trans (factor _ a cc)))
  · rw [R,A]
    dsimp [total,affine] at sum ⊢
    linear_combination -(delta β t/col β t 0)*sum

theorem class_on_surface {β t : Triple} (sum : total β=total t) (dn : delta β t≠0)
    (h : ℚ) (i : I) (r : ℚ) (rn : r≠0) (sc : r^3=h*(shift β t+t i)) :
    h^2*delta β t=row β t i*(h/r)^3 := by
  rw [(common_affine sum dn).1 i]
  field_simp [rn]
  linear_combination h^2*sc

/-- The nonzero reference differences determine a diagonal plane cubic
in the fixed-direction roots. Its tangent at (1,1,1) gives a rational
point varying with the direction. -/
theorem reference_cubic (p q m h : ℚ) :
    q*(m+h*0)-(p+q)*(m+h*p)+p*(m+h*(p+q))=0 := by ring

theorem tangent (p q u : ℚ) :
    p*(1+q*u)^3+q*(1-p*u)^3-(p+q)=p*q*(p+q)*u^2*(3+(q-p)*u) := by ring

/-- Euler characteristics for the degree-three cover of the smooth
Hesse cubic, the physical genus-82 cover, and the optional twist. -/
theorem fibre_genera :
    (3*(2*1-2)+9*2 : ℤ)=2*10-2 ∧
    (81*(-2)+6*(81/3)*2 : ℤ)=2*82-2 ∧
    (81*(9-6-3*(1/3)^2) : ℚ)=216 := by norm_num

#print axioms col_entries
#print axioms characteristic
#print axioms common_affine
#print axioms product_relation
#print axioms physical_table
#print axioms recover_scores
#print axioms class_on_surface
#print axioms reference_cubic
#print axioms tangent
#print axioms fibre_genera
end OMA.SemiMagicCubes.WholeSquareDirectionSurface
