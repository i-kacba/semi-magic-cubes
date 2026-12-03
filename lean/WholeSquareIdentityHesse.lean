import WholeSquareTwistMenuDescentHesse

/-! Finiteness of the primitive grid from the reduced Hesse bad factor and
the denominator of the cyclic sum. The four applications of arithmetic curve theorems
are explicit hypotheses. -/
namespace OMA.SemiMagicCubes.WholeSquareIdentityHesse

open ResearchClaims WholeSquarePrimitiveFiniteness WholeSquareProjectiveUniform
open WholeSquareTwistMenuDescent (evenP oddP)
open WholeSquareTwistMenuDescentHesse (S T sc pr sums product_eq smooth_parameter)

abbrev Pair := ℚ × ℚ
abbrev Triple := ℚ × ℚ × ℚ
def evenKey (g : Grid ℤ) : Pair :=
  let e := evenP (normalize g)
  (e 1/e 0,e 2/e 0)
def oddKey (g : Grid ℤ) : Triple :=
  let e := evenP (normalize g)
  let o := oddP (normalize g)
  (o 0/e 0,o 1/e 0,o 2/e 0)
def parameter (x : Pair) : ℚ := (1+x.1^3+x.2^3)/(3*x.1*x.2)
def companions (x : Pair) : Set Triple := {t |
  t.1*t.2.1*t.2.2=x.1*x.2 ∧
  t.1^3+t.2.1^3+t.2.2^3=1+x.1^3+x.2^3}

theorem key_equations {g : Grid ℤ} (hg : g ∈ candidates) :
    0<(evenKey g).1 ∧ 0<(evenKey g).2 ∧ 1<parameter (evenKey g) ∧
    oddKey g ∈ companions (evenKey g) := by
  let e := evenP (normalize g)
  let o := oddP (normalize g)
  have hn := normalize_mem hg
  have ep (i : Fin 3) : 0<e i :=
    mul_pos (mul_pos (hn.1.2.1 _ _) (hn.1.2.1 _ _)) (hn.1.2.1 _ _)
  have hprod : o 0*o 1*o 2=e 0*e 1*e 2 := product_eq _
  have hsum : o 0^3+o 1^3+o 2^3=e 0^3+e 1^3+e 2^3 := sums hn
  have nz (i : Fin 3) := (ep i).ne'
  have p : 3*parameter (evenKey g)=S (normalize g)/T (normalize g) := by
    change 3*((1+(e 1/e 0)^3+(e 2/e 0)^3)/(3*(e 1/e 0)*(e 2/e 0)))=
      (e 0^3+e 1^3+e 2^3)/(e 0*e 1*e 2)
    field_simp [nz]
  refine ⟨div_pos (ep 1) (ep 0),div_pos (ep 2) (ep 0),
    by linarith only [p,smooth_parameter hn],?_,?_⟩
  · change o 0/e 0*(o 1/e 0)*(o 2/e 0)=e 1/e 0*(e 2/e 0)
    field_simp [nz]
    linear_combination hprod
  · change (o 0/e 0)^3+(o 1/e 0)^3+(o 2/e 0)^3=1+(e 1/e 0)^3+(e 2/e 0)^3
    field_simp [nz]
    linear_combination hsum

def supported (P : Finset ℕ) (n : ℤ) := ∀ p : ℕ, p.Prime → (p:ℤ) ∣ n → p∈P
def integralAt (P : Finset ℕ) (x : ℚ) := supported P x.den
def goodParameters (P : Finset ℕ) : Set ℚ :=
  {t | 1<t ∧ supported P (t.num^3-(t.den:ℤ)^3)}
def integralPairs (P : Finset ℕ) (t : ℚ) : Set Pair := {x |
  0<x.1 ∧ 0<x.2 ∧ parameter x=t ∧ integralAt P (x.1+x.2)}

def quartic (t w : ℚ) := 3*(w+t)*(-w^3+3*t*w^2-4)
def quarticPoints (P : Finset ℕ) (t : ℚ) : Set Pair := {z |
  integralAt P z.1 ∧ z.2^2=quartic t z.1}

theorem sum_quartic {u v t : ℚ} (h : 1+u^3+v^3=3*t*u*v) :
    (3*(u+v+t)*(u-v))^2=quartic t (u+v) := by
  unfold quartic
  linear_combination 12*(u+v+t)*h

theorem quartic_critical_values (t : ℚ) :
    let f := fun w : ℚ => -w^3+3*t*w^2-4
    f 0= -4 ∧ f (2*t)=4*(t^3-1) ∧ f (-t)=4*(t^3-1) := by
  dsimp
  constructor
  · ring
  · constructor <;> ring

theorem finite_integral_pairs {P : Finset ℕ} {t : ℚ} (tp : 1<t)
    (siegel : (quarticPoints P t).Finite) : (integralPairs P t).Finite := by
  let code := fun x : Pair => (x.1+x.2,3*(x.1+x.2+t)*(x.1-x.2))
  apply Set.Finite.of_injOn (f:=code) (ht:=siegel)
  · rintro x ⟨xp,yp,h,integ⟩
    refine ⟨integ,sum_quartic ?_⟩
    unfold parameter at h
    have eq := (div_eq_iff (show 3*x.1*x.2≠0 by positivity)).mp h
    linear_combination eq
  · rintro x ⟨xp,yp,_,_⟩ y _ eq
    have a : x.1+x.2=y.1+y.2 := congrArg Prod.fst eq
    have b : 3*(x.1+x.2+t)*(x.1-x.2)=3*(y.1+y.2+t)*(y.1-y.2) := congrArg Prod.snd eq
    rw [←a] at b
    have nz : 3*(x.1+x.2+t)≠0 := by
      have : 0<t := by linarith
      positivity
    have equal := mul_left_cancel₀ nz b
    exact Prod.ext (by linarith) (by linarith)

/-- In Q(zeta_3), three S-units with this relation give a two-term unit
equation after division by the last term. -/
theorem binary_relation {K : Type*} [Field K] (ζ m n : K) (h : ζ^2+ζ+1=0) :
    (m-n)+ζ*(m-ζ*n)+ζ^2*(m-ζ^2*n)=0 := by
  linear_combination (m-(ζ^2-ζ+1)*n)*h

/-- Two distinct linear factors recover the parameter projectively. -/
theorem binary_injective {K : Type*} [Field K] {ζ m n a b : K} (h : ζ≠1)
    (eq : (m-n)*(a-ζ*b)=(a-b)*(m-ζ*n)) : m*b=a*n := by
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (ζ-1)*(m*b-a*n)=0 by linear_combination -eq)).resolve_left
  exact sub_ne_zero.mpr h

theorem genus_companion {g : ℤ} (rh : 2*g-2=3*(2*1-2)+9*(3-1)) : g=10 := by omega

/-- With the identity score as denominator, every odd coordinate and
the larger cycle are strictly below three times the Hesse parameter. -/
theorem archimedean_cap {u v t r : ℚ} (up : 0<u) (uv : u≤v) (tp : 0<t)
    (cube : 1+u^3+v^3=3*t*u*v) (odd : r^3≤1+u^3+v^3) : v<3*t ∧ r<3*t := by
  have vp := up.trans_le uv
  have step : v*v^2<3*t*v^2 := by
    calc _ < 1+u^3+v^3 := by nlinarith only [pow_pos up 3]
         _ = 3*t*u*v := cube
         _ ≤ 3*t*v*v := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left uv (by positivity)) vp.le
         _ = _ := by ring
  have cap := (mul_lt_mul_iff_left₀ (sq_pos_of_pos vp)).mp step
  refine ⟨cap,(Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).lt_iff_lt.mp ?_⟩
  calc r^3 ≤ 1+u^3+v^3 := odd
       _ = 3*t*(u*v) := by rw [cube]; ring
       _ < 3*t*((3*t)*(3*t)) := mul_lt_mul_of_pos_left
            ((mul_lt_mul_of_pos_right (uv.trans_lt cap) vp).trans
              (mul_lt_mul_of_pos_left cap (by positivity))) (by positivity)
       _ = _ := by ring

/-- Quantitative approach to the Fermat cubic at infinity on the ordered
chart. The two small odd coordinates vanish relative to the smaller cycle. -/
theorem fermat_boundary {k u v p q r : ℤ}
    (kp : 0<k) (up : 0<u) (pk : k<p) (qk : k<q) (vr : v<r)
    (prod : k*u*v=p*q*r) (cube : k^3+u^3+v^3=p^3+q^3+r^3) (rp : 0<r) :
    p*q<k*u ∧ 0<u^3+v^3-r^3 ∧
    (u^3+v^3-r^3)*(min p q)^3<2*(k*u)^3 := by
  have pq : p*q<k*u := (mul_lt_mul_iff_left₀ rp).mp
    (prod ▸ mul_lt_mul_of_pos_left vr (mul_pos kp up))
  have pp := kp.trans pk
  have qp := kp.trans qk
  have mp : 0 < min p q := lt_min pp qp
  have mono := Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)
  have a := mono ((mul_le_mul_of_nonneg_left (min_le_right p q) pp.le).trans_lt pq)
  have b := mono ((mul_le_mul_of_nonneg_right (min_le_left p q) qp.le).trans_lt pq)
  change (p * min p q)^3 < (k*u)^3 at a
  change (min p q * q)^3 < (k*u)^3 at b
  refine ⟨pq,by linarith only [cube,mono pk,pow_pos qp 3],?_⟩
  have neg := mul_pos (pow_pos kp 3) (pow_pos mp 3)
  rw [show u^3+v^3-r^3=p^3+q^3-k^3 by linarith only [cube]]
  nlinarith only [a,b,neg]

/-- External inputs: the binary cubic S-unit theorem, Siegel for the
smooth affine Hesse cubic, and Faltings for two explicitly specified fibres. -/
def BinaryCubicFinite (P : Finset ℕ) := (goodParameters P).Finite
def HesseIntegralFinite (P : Finset ℕ) := ∀ t : ℚ, 1<t → (quarticPoints P t).Finite
def CompanionFinite := ∀ x : Pair, 0<x.1 → 0<x.2 → 1<parameter x → (companions x).Finite
def TransversalFinite := ∀ x : Pair, ∀ t : Triple,
    {g ∈ candidates | evenKey g=x ∧ oddKey g=t}.Finite

theorem uniform_support (P : Finset ℕ) (units : BinaryCubicFinite P)
    (siegel : HesseIntegralFinite P) (genus10 : CompanionFinite) (genus82 : TransversalFinite) :
    {g ∈ candidates | parameter (evenKey g) ∈ goodParameters P ∧
      integralAt P ((evenKey g).1+(evenKey g).2)}.Finite := by
  let groups (x : Pair) := ⋃ t ∈ companions x,
    {g ∈ candidates | evenKey g=x ∧ oddKey g=t}
  let pairs (s : ℚ) := ⋃ x ∈ integralPairs P s, groups x
  have fin : (⋃ s ∈ goodParameters P, pairs s).Finite := by
    apply units.biUnion
    intro s hs
    apply (finite_integral_pairs hs.1 (siegel s hs.1)).biUnion
    intro x hx
    apply (genus10 x hx.1 hx.2.1 (hx.2.2.1.symm ▸ hs.1)).biUnion
    intro t _
    exact genus82 x t
  apply fin.subset
  rintro g ⟨hg,param,integ⟩
  obtain ⟨p,q,_,odd⟩ := key_equations hg
  exact Set.mem_iUnion₂.mpr ⟨_,param,Set.mem_iUnion₂.mpr
    ⟨_,⟨p,q,rfl,integ⟩,Set.mem_iUnion₂.mpr ⟨_,odd,hg,rfl,rfl⟩⟩⟩

#print axioms key_equations
#print axioms binary_relation
#print axioms binary_injective
#print axioms sum_quartic
#print axioms quartic_critical_values
#print axioms finite_integral_pairs
#print axioms genus_companion
#print axioms archimedean_cap
#print axioms fermat_boundary
#print axioms uniform_support
end OMA.SemiMagicCubes.WholeSquareIdentityHesse
