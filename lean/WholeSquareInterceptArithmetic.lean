import WholeSquarePivotDenominatorEscape

/-! Reduced intercept denominators and the three integral product coordinates. -/
namespace OMA.SemiMagicCubes.WholeSquareInterceptArithmetic

open WholeSquarePivotDenominatorBalance (I Grid gaps prime_power_retained)
open WholeSquarePivotDenominatorEscape (ellipse)
open WholeSquareMovingUnits (rawRoot)

def rawNum (F : Grid) (i j k : I) := (F i j-F i k)^2 * gaps (fun r => F r j) i
def rawDen (F : Grid) (i j k : I) := (F i j)^2*(F (i+1) k * F (i+2) k)
def intercept (F : Grid) (i j k : I) := Rat.divInt (rawNum F i j k) (rawDen F i j k)

theorem intercept_formula {a b s t : ℚ} (a0 : a≠0)
    (bs : b+s≠0) (bt : b+t≠0) :
    (1-(a*(b+s)/(b*(a+s)))⁻¹)*(1-(a*(b+t)/(b*(a+t)))⁻¹) =
      (a-b)^2*(s*t)/(a^2*((b+s)*(b+t))) := by
  field_simp [a0,bs,bt]
  ring

theorem reverse_formula {u v : ℚ} (hu : u≠0) (hv : v≠0) :
    (1-u)*(1-v)=u*v*((1-u⁻¹)*(1-v⁻¹)) := by
  field_simp [hu,hv]
  ring

def site (w : Fin 5) : I × I := ![(0,0),(0,1),(0,2),(1,0),(2,0)] w
def rootIndex (w : Fin 5) : Fin 8 := ![0,3,4,2,6] w
def prime (w : Fin 5) : ℕ := ![17,11,53,5,71] w
def residue (w : Fin 5) : ℤ := ![1,6,4,4,27] w
def inverseDerivative (w : Fin 5) : ℤ := ![10,2,24,3,31] w
def localRoot (w : Fin 5) : ℤ := ![5,4,26,3,21] w

def readSite (vertical : Bool) (i j : I) : I × I :=
  if vertical then (j,i) else (i,j)

def oriented (vertical : Bool) (F : Grid) (i j : I) :=
  F (readSite vertical i j).1 (readSite vertical i j).2

theorem site_cover : ∀ (vertical : Bool) (i j k : I), ∃ w : Fin 5,
    site w=readSite vertical i j ∨ site w=readSite vertical (i+1) k ∨
      site w=readSite vertical (i+2) k := by
  decide +kernel

def diagonal (crossed : Bool) (i r j k : I) : (I × I) × (I × I) :=
  if crossed then ((i,k),(r,j)) else ((i,j),(r,k))

theorem rectangle_site : ∀ (crossed : Bool) (i r j k : I), i<r → j<k →
    (i,r,j,k)≠(1,2,1,2) →
    ∃ w : Fin 5, site w=(diagonal crossed i r j k).1 ∨
      site w=(diagonal crossed i r j k).2 := by
  decide +kernel

theorem denominator_contains_site (vertical : Bool) (F : Grid) (i j k : I) :
    ∃ w : Fin 5, F (site w).1 (site w).2 ∣ rawDen (oriented vertical F) i j k := by
  obtain ⟨w, h | h | h⟩ := site_cover vertical i j k
  · refine ⟨w,?_⟩
    rw [h]
    exact ⟨oriented vertical F i j*(oriented vertical F (i+1) k*oriented vertical F (i+2) k), by
      change _ = oriented vertical F i j * _
      unfold rawDen
      ring⟩
  · refine ⟨w,?_⟩
    rw [h]
    exact ⟨(oriented vertical F i j)^2*oriented vertical F (i+2) k, by
      change _ = oriented vertical F (i+1) k * _
      unfold rawDen
      ring⟩
  · refine ⟨w,?_⟩
    rw [h]
    exact ⟨(oriented vertical F i j)^2*oriented vertical F (i+1) k, by
      change _ = oriented vertical F (i+2) k * _
      unfold rawDen
      ring⟩

theorem samples : ∀ w : Fin 5,
    (prime w).Prime ∧
    (∀ i j : I, (prime w : ℤ)∣ellipse (residue w) i j ↔ (i,j)=site w) ∧
    (∀ (o : Bool) (i j k : I), j≠k →
      ¬ (prime w : ℤ)∣rawNum (oriented o (ellipse (residue w))) i j k) ∧
    ((localRoot w)^3 ≡ ellipse (residue w) 2 2 [ZMOD (prime w : ℤ)]) ∧
    (¬ (prime w : ℤ) ∣ 3*(localRoot w)^2) ∧
    (inverseDerivative w*
      ((rawRoot (residue w+(prime w : ℤ)) (rootIndex w) -
        rawRoot (residue w) (rootIndex w))/(prime w : ℤ)) ≡ 1 [ZMOD (prime w : ℤ)]) := by
  decide +kernel

theorem distinct_primes : Function.Injective prime ∧ ∀ w, prime w≠31 := by decide +kernel

private theorem raw_modEq {n r p : ℤ} (h : n ≡ r [ZMOD p]) (i : Fin 8) :
    rawRoot n i ≡ rawRoot r i [ZMOD p] := by
  fin_cases i <;> simp only [rawRoot] <;>
    exact (((h.pow 2).mul_left _).add (h.mul_left _)).add_right _

private theorem ellipse_modEq {n r p : ℤ} (h : n ≡ r [ZMOD p]) (i j : I) :
    ellipse n i j ≡ ellipse r i j [ZMOD p] := by
  fin_cases i <;> fin_cases j <;> simp only [ellipse] <;>
    first
      | exact (raw_modEq h _).pow 3
      | exact (((raw_modEq h _).pow 3).add ((raw_modEq h _).pow 3)).sub ((raw_modEq h _).pow 3)

private theorem numerator_modEq {n r p : ℤ} (h : n ≡ r [ZMOD p])
    (o : Bool) (i j k : I) :
    rawNum (oriented o (ellipse n)) i j k ≡
      rawNum (oriented o (ellipse r)) i j k [ZMOD p] := by
  unfold rawNum gaps oriented
  exact (((ellipse_modEq h _ _).sub (ellipse_modEq h _ _)).pow 2).mul
    (((ellipse_modEq h _ _).sub (ellipse_modEq h _ _)).mul
      ((ellipse_modEq h _ _).sub (ellipse_modEq h _ _)))

theorem local_ninth {n : ℤ} (w : Fin 5) (h : n ≡ residue w [ZMOD (prime w : ℤ)]) :
    let : Fact (prime w).Prime := ⟨(samples w).1⟩
    ∃ x : ℤ_[prime w], x^3 = (ellipse n 2 2 : ℤ_[prime w]) := by
  let : Fact (prime w).Prime := ⟨(samples w).1⟩
  obtain ⟨_,_,_,hc,hu,_⟩ := samples w
  exact SixGapSharpness.cube_of_mod_p hu ((hc.trans (ellipse_modEq h 2 2).symm).symm.dvd)

private theorem witness_cube (n : ℤ) (w : Fin 5) :
    ellipse n (site w).1 (site w).2 = rawRoot n (rootIndex w)^3 := by fin_cases w <;> rfl

theorem retained_at_every_pair {n : ℤ} (hn : 100≤n) {e : ℕ}
    (res : ∀ w : Fin 5, n ≡ residue w [ZMOD (prime w : ℤ)] ∧
      (prime w : ℤ)^e∣rawRoot n (rootIndex w))
    (o : Bool) (i j k : I) (jk : j≠k) :
    ∃ w : Fin 5, (prime w : ℤ)^(3*e) ∣ ((intercept (oriented o (ellipse n)) i j k).den : ℤ) := by
  obtain ⟨w,hd⟩ := denominator_contains_site o (ellipse n) i j k
  let : Fact (prime w).Prime := ⟨(samples w).1⟩
  have hnum : ¬ (prime w : ℤ) ∣ rawNum (oriented o (ellipse n)) i j k := by
    intro d
    exact (samples w).2.2.1 o i j k jk (Int.modEq_zero_iff_dvd.mp
      ((numerator_modEq (res w).1 o i j k).symm.trans d.modEq_zero_int))
  have p (a b : I) : 0 < oriented o (ellipse n) a b :=
    WholeSquarePivotDenominatorEscape.positive hn _ _
  have hden : rawDen (oriented o (ellipse n)) i j k≠0 :=
    (mul_pos (pow_pos (p i j) 2) (mul_pos (p _ _) (p _ _))).ne'
  have hpower := pow_dvd_pow_of_dvd (res w).2 3
  rw [←pow_mul,Nat.mul_comm,←witness_cube] at hpower
  exact ⟨w,prime_power_retained hnum hden (hpower.trans hd)⟩

section Products

theorem three_products {a b c d e f : ℚ} (ha : a≠0) (hb : b≠0) (hc : c≠0)
    (hd : d≠0) (he : e≠0) (hf : f≠0) :
    let A := a*e*f
    let B := b*d*f
    let C := c*d*e
    ((a/d)/(b/e))*((a/d)/(c/f)) = (a/d)^3/((a*b*c)/(d*e*f)) ∧
      (1-B/A)*(1-C/A)=(A-B)*(A-C)/A^2 := by
  dsimp
  constructor <;> field_simp [ha,hb,hc,hd,he,hf]

theorem column_product_cube (g : Grid) (j : I) :
    g 0 j ^3*g 1 j ^3*g 2 j ^3=(g 0 j*g 1 j*g 2 j)^3 := by ring

theorem pair_content {x y U V g h : ℤ} (hx : x≠0) (hy : y≠0)
    (hg : g≠0) (hh : h≠0) :
    ((Rat.divInt (((g*x)^3-(g*U)^3)*((h*y)^3-(h*V)^3))
      (((g*x)*(h*y))^3)).den : ℤ) ∣ (x*y)^3 := by
  have eq : Rat.divInt (((g*x)^3-(g*U)^3)*((h*y)^3-(h*V)^3)) (((g*x)*(h*y))^3) =
      Rat.divInt ((x^3-U^3)*(y^3-V^3)) ((x*y)^3) := by
    rw [Rat.divInt_eq_div,Rat.divInt_eq_div]
    push_cast
    have x0 : (x:ℚ)≠0 := by exact_mod_cast hx
    have y0 : (y:ℚ)≠0 := by exact_mod_cast hy
    have g0 : (g:ℚ)≠0 := by exact_mod_cast hg
    have h0 : (h:ℚ)≠0 := by exact_mod_cast hh
    field_simp [x0,y0,g0,h0]
  rw [eq]
  exact Rat.den_dvd _ _

theorem primitive_norm_factor (g x y : ℤ) :
    (g*x)^3-(g*y)^3=(g*x-g*y)*g^2*(x^2+x*y+y^2) := by ring

theorem pair_contents_dvd {a b c : ℕ} (h : (a.gcd b).Coprime c) :
    a.gcd b * a.gcd c ∣ a :=
  (h.coprime_dvd_right (Nat.gcd_dvd_right a c)).mul_dvd_of_dvd_of_dvd
    (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_left a c)

/-- In a primitive product triple the two pairwise contents at the
chosen product have product dividing that product. -/
theorem product_power_credit {a g D N : ℤ} (ha : a≠0) (hga : g∣a) :
    a^4∣((Rat.divInt (g^2*D*N) (a^6)).den : ℤ)*D*N := by
  let q := Rat.divInt (g^2*D*N) (a^6)
  have a0 : (a:ℚ)≠0 := by exact_mod_cast ha
  have f : q=(g:ℚ)^2*(D:ℚ)*(N:ℚ)/(a:ℚ)^6 := by
    rw [show q=Rat.divInt (g^2*D*N) (a^6) from rfl,Rat.divInt_eq_div]
    push_cast
    rfl
  have qa := (eq_div_iff (pow_ne_zero 6 a0)).mp f
  have hn := q.mul_den_eq_num
  have eqQ : (q.den:ℚ)*((g:ℚ)^2*(D:ℚ)*(N:ℚ))=(a:ℚ)^6*(q.num:ℚ) := by
    linear_combination (a:ℚ)^6*hn-(q.den:ℚ)*qa
  have eqI : (q.den:ℤ)*(g^2*D*N)=a^6*q.num := by exact_mod_cast eqQ
  obtain ⟨k,hk⟩ := hga
  have g0 : g≠0 := by intro z; exact ha (by simp [hk,z])
  have a2 : a^2=g^2*k^2 := by rw [hk,mul_pow]
  change a^4∣(q.den:ℤ)*D*N
  refine ⟨k^2*q.num,?_⟩
  apply mul_right_cancel₀ (pow_ne_zero 2 g0)
  calc
    ((q.den:ℤ)*D*N)*g^2=(q.den:ℤ)*(g^2*D*N) := by ring
    _=a^6*q.num := eqI
    _=a^4*(a^2*q.num) := by ring
    _=(a^4*(k^2*q.num))*g^2 := by rw [a2]; ring

theorem norm_phase {K : Type*} [Field K] {u v : K}
    (hv : v≠0) (h3 : (3:K)≠0) (h : u^2+u*v+v^2=0) :
    (u/v)^3=1 ∧ u/v≠1 := by
  constructor
  · rw [div_pow]
    apply (div_eq_iff (pow_ne_zero 3 hv)).mpr
    linear_combination (u-v)*h
  · intro e
    have ev := (div_eq_iff hv).mp e
    rw [one_mul] at ev
    subst u
    have zero : (3:K)*v^2=0 := by linear_combination h
    exact h3 ((mul_eq_zero.mp zero).resolve_right (pow_ne_zero 2 hv))

theorem missing_product {n : ℤ} (hn : 100≤n) (h31 : n ≡ -1 [ZMOD 31]) :
    ¬ ∃ x : ℚ, (ellipse n 0 2 : ℚ)*(ellipse n 1 2 : ℚ)*(ellipse n 2 2 : ℚ)=x^3 := by
  rintro ⟨x,hx⟩
  have a : (rawRoot n 4 : ℚ)≠0 := by
    have hp := WholeSquarePivotDenominatorEscape.positive hn 0 2
    change 0<rawRoot n 4^3 at hp
    exact_mod_cast (show rawRoot n 4≠0 from fun z => by simp [z] at hp)
  have b : (rawRoot n 5 : ℚ)≠0 := by
    have hp := WholeSquarePivotDenominatorEscape.positive hn 1 2
    change 0<rawRoot n 5^3 at hp
    exact_mod_cast (show rawRoot n 5≠0 from fun z => by simp [z] at hp)
  apply WholeSquarePivotDenominatorEscape.ninth_non_rational h31
  refine ⟨x/((rawRoot n 4 : ℚ)*(rawRoot n 5 : ℚ)),?_⟩
  change ((rawRoot n 4^3 : ℤ):ℚ)*((rawRoot n 5^3 : ℤ):ℚ)*(ellipse n 2 2 : ℚ)=x^3 at hx
  push_cast at hx
  field_simp [a,b]
  linear_combination hx

end Products

#print axioms intercept_formula
#print axioms reverse_formula
#print axioms site_cover
#print axioms rectangle_site
#print axioms denominator_contains_site
#print axioms samples
#print axioms distinct_primes
#print axioms local_ninth
#print axioms retained_at_every_pair
#print axioms three_products
#print axioms column_product_cube
#print axioms pair_content
#print axioms primitive_norm_factor
#print axioms pair_contents_dvd
#print axioms product_power_credit
#print axioms norm_phase
#print axioms missing_product

end OMA.SemiMagicCubes.WholeSquareInterceptArithmetic
