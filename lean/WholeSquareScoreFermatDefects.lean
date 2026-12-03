import WholeSquareSpectralOneDirection
import CubeProgressions

/-! The nine integral Fermat defects of two transversal score triples. -/
namespace OMA.SemiMagicCubes.WholeSquareScoreFermatDefects

open ResearchClaims WholeSquarePrimitiveFiniteness
open WholeSquareCyclicGrowth (a b c x y z)

abbrev I := Fin 3
abbrev Scores := I → ℤ
def evenScores (g : Grid ℤ) : Scores := ![a g,b g,c g]
def oddScores (g : Grid ℤ) : Scores := ![x g,y g,z g]
def product (d : Scores) := d 0*d 1*d 2
def complement (d : Scores) (i : I) := d (i+1)*d (i+2)
def edges (d : Scores) (i : I) := d (i+1)^3-d (i+2)^3
def defect (d e : Scores) (i j : I) :=
  complement d i ^ 3 + complement e j ^ 3 - 2*(d i*e j)^3
def mixed (d e : Scores) (i j : I) := d i ^ 3 - e j ^ 3
def traceC (d : Scores) := d 0^3+d 1^3+d 2^3
def pairC (d : Scores) := d 0^3*d 1^3+d 0^3*d 2^3+d 1^3*d 2^3

theorem physical_data {g : Grid ℤ} (hg : g∈candidates) :
    let d := evenScores g; let e := oddScores g
    product d=product e ∧ traceC d=traceC e ∧
      pairC d-pairC e=SixGaps.gapProduct g := by
  have pair := WholeSquareTieTorus.grid_disc hg
  change (a g:ℚ)^3*(b g:ℚ)^3+(a g:ℚ)^3*(c g:ℚ)^3+(b g:ℚ)^3*(c g:ℚ)^3-
    ((x g:ℚ)^3*(y g:ℚ)^3+(x g:ℚ)^3*(z g:ℚ)^3+(y g:ℚ)^3*(z g:ℚ)^3)=_ at pair
  refine ⟨?_,WholeSquareCyclicGrowth.cube_balance hg.1,?_⟩
  · change a g*b g*c g=x g*y g*z g
    exact_mod_cast WholeSquareTieTorus.grid_prod g
  · dsimp [pairC,evenScores,oddScores]
    exact_mod_cast pair

theorem physical_order {g : Grid ℤ} (hg : g∈candidates) (i j : I) :
    0<evenScores g i ∧ 0<oddScores g j ∧ evenScores g i≠oddScores g j := by
  obtain ⟨ap,ax,ay,xb,yb,xc,yc,bz,cz⟩ := WholeSquareCyclicGrowth.comparisons hg.1
  fin_cases i <;> fin_cases j <;> dsimp [evenScores,oddScores] <;> omega

theorem complement_mul (d : Scores) (i : I) : complement d i*d i=product d := by
  fin_cases i <;> dsimp [complement,product] <;> ring

private theorem cyclic_trace (d : Scores) (i : I) :
    d i^3+d (i+1)^3+d (i+2)^3=traceC d := by
  fin_cases i <;> dsimp [traceC] <;> ring

private theorem cyclic_product (d : Scores) (i : I) :
    d i^3*d (i+1)^3*d (i+2)^3=(product d)^3 := by
  fin_cases i <;> dsimp [product] <;> ring

private theorem edge_incident (d : Scores) (i : I) :
    complement (edges d) i= -(d i^3-d (i+1)^3)*(d i^3-d (i+2)^3) := by
  fin_cases i <;> dsimp [complement,edges] <;> ring

theorem defect_ne_zero {g : Grid ℤ} (hg : g∈candidates) (i j : I) :
    defect (evenScores g) (oddScores g) i j≠0 := by
  let d := evenScores g
  let e := oddScores g
  obtain ⟨di,ej,ne⟩ := physical_order hg i j
  have cp : 0<complement d i :=
    mul_pos (physical_order hg (i+1) j).1 (physical_order hg (i+2) j).1
  have mid : 0<d i*e j := mul_pos di ej
  intro zero
  change complement d i ^3+complement e j ^3-2*(d i*e j)^3=0 at zero
  have eq : complement d i ^3+complement e j ^3=2*(d i*e j)^3 := by omega
  have q : (complement d i:ℚ)^3+(complement e j:ℚ)^3=2*((d i*e j:ℤ):ℚ)^3 := by
    exact_mod_cast eq
  rcases CubeProgressions.rational_cube_progression.mp q with ⟨left,right⟩ | ⟨zero,_⟩
  · have same : complement d i=complement e j := by exact_mod_cast left.trans right
    have p : complement d i*d i=complement e j*e j :=
      (complement_mul d i).trans ((physical_data hg).1.trans (complement_mul e j).symm)
    rw [←same] at p
    exact ne (mul_left_cancel₀ cp.ne' p)
  · have m : d i*e j=0 := by exact_mod_cast zero
    exact mid.ne' m

theorem mixed_defect_identity {d e : Scores} (hp : product d=product e)
    (hs : traceC d=traceC e) (i j : I) :
    mixed d e i j*defect d e i j =
      e j^3*complement (edges d) i-d i^3*complement (edges e) j := by
  have S := (cyclic_trace d i).trans (hs.trans (cyclic_trace e j).symm)
  have P := (cyclic_product d i).trans ((congrArg (fun t : ℤ => t^3) hp).trans
    (cyclic_product e j).symm)
  rw [edge_incident,edge_incident]
  unfold mixed defect complement
  linear_combination P - d i^3 * e j^3 * S

theorem incident_dvd {g : Grid ℤ} (hg : g∈candidates) (i j : I) :
    let d := evenScores g; let e := oddScores g
    (Int.gcd (complement (edges d) i) (complement (edges e) j):ℤ) ∣
      mixed d e i j * defect d e i j := by
  dsimp only
  rw [mixed_defect_identity (physical_data hg).1 (physical_data hg).2.1]
  exact dvd_sub (dvd_mul_of_dvd_right (Int.gcd_dvd_left _ _) _)
    (dvd_mul_of_dvd_right (Int.gcd_dvd_right _ _) _)

theorem mixed_row {d e : Scores} (hp : product d=product e) (hs : traceC d=traceC e)
    (i : I) : (∏ j, mixed d e i j) = -(pairC d-pairC e)*d i^3 := by
  have zero : (∏ k : I, (d i^3-d k^3))=0 := Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
  rw [Fin.prod_univ_three] at zero ⊢
  have P := congrArg (fun t : ℤ => t^3) hp
  dsimp [product] at P
  unfold traceC at hs
  unfold mixed pairC
  linear_combination zero + P + (d i)^6 * hs

theorem mixed_product {g : Grid ℤ} (hg : g∈candidates) :
    (∏ i, ∏ j, mixed (evenScores g) (oddScores g) i j) =
      -(SixGaps.gapProduct g)^3*(product (evenScores g))^3 := by
  obtain ⟨hp,hs,hd⟩ := physical_data hg
  simp_rw [mixed_row hp hs,hd]
  rw [Fin.prod_univ_three]
  unfold product
  ring

theorem defect_product_ne_zero {g : Grid ℤ} (hg : g∈candidates) :
    (∏ i, ∏ j, defect (evenScores g) (oddScores g) i j)≠0 := by
  exact Finset.prod_ne_zero_iff.mpr fun i _ =>
    Finset.prod_ne_zero_iff.mpr fun j _ => defect_ne_zero hg i j

#print axioms physical_data
#print axioms physical_order
#print axioms complement_mul
#print axioms defect_ne_zero
#print axioms mixed_defect_identity
#print axioms incident_dvd
#print axioms mixed_row
#print axioms mixed_product
#print axioms defect_product_ne_zero
end OMA.SemiMagicCubes.WholeSquareScoreFermatDefects
