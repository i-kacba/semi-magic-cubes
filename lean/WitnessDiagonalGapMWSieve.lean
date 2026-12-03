import WitnessFixedDiagonalGapRatioCertified
import Mathlib.NumberTheory.Padics.RingHoms

/-! The signed ninth polynomial and the exact local orbit / CRT computation. -/

namespace OMA.WitnessDiagonalGapMWSieve

open OMA.WitnessFixedDiagonalGapRatio (Lift)
open OMA.WitnessMovingWeight (cubeResidue cubeResidue_of_cube)

def quad {R : Type*} [CommRing R] (u w : R) : R :=
  3*u^2+3*u*w^2+w^4

def ninthPoly {R : Type*} [CommRing R] (h u v w : R) : R :=
  let m := u+w^2
  54*m^3*u^6+18*m*u^2*(2*m^3+u^3)^2*h^2-(u*v*w-quad u w*w^2)^3

theorem weighted {R : Type*} [CommRing R] (h u v w d : R) :
    ninthPoly h (d^2*u) (d^3*v) (d*w)=d^18*ninthPoly h u v w := by
  unfold ninthPoly quad
  ring

theorem atInfinity {R : Type*} [CommRing R] (h u v : R) :
    ninthPoly h u v 0=(54*(1+3*h^2))*u^9 := by
  unfold ninthPoly quad
  ring

theorem map_poly {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (h u v w : R) :
    f (ninthPoly h u v w)=ninthPoly (f h) (f u) (f v) (f w) := by
  simp [ninthPoly,quad,map_ofNat]

def signedLift (h u v : ℚ) : Lift :=
  let t := quad u 1/(u*v)
  ⟨1+1/u,t,h*t⟩

theorem ninth_eq (h u v : ℚ) (hu : u≠0) (hv : v≠0) (hq : quad u 1≠0) :
    (signedLift h u v).ninth = ninthPoly h u v 1/(2*u*v)^3 := by
  have hk : (signedLift h u v).k = quad u 1/u^3 := by
    unfold Lift.k signedLift quad
    field_simp
    ring
  unfold Lift.ninth Lift.scaled
  rw [hk]
  unfold signedLift ninthPoly
  dsimp only
  field_simp [hu,hv,hq]

theorem scaled_cube (h u v d z : ℚ) (hu : u≠0) (hv : v≠0) (hq : quad u 1≠0)
    (hz : z^3=(signedLift h u v).ninth) :
    (d^6*z*(2*u*v))^3 = ninthPoly h (d^2*u) (d^3*v) d := by
  rw [show ninthPoly h (d^2*u) (d^3*v) d=d^18*ninthPoly h u v 1 by
    simpa only [mul_one] using weighted h u v 1 d]
  rw [mul_pow,mul_pow,hz,ninth_eq h u v hu hv hq]
  have hn : (2*u*v)^3 ≠ 0 := by positivity
  rw [mul_assoc,div_mul_cancel₀ _ hn]
  ring

theorem good_factor {K : Type*} [Field K] (h : K) (hn : 1-h^2≠0) :
    quad (h^2/(1-h^2)) 1=(1+h^2+h^4)/(1-h^2)^2 := by
  unfold quad
  field_simp
  ring

theorem reduction_cube {p : ℕ} [Fact p.Prime] (h u v w : ℤ_[p]) (z : ℚ_[p])
    (hz : z^3=(ninthPoly h u v w : ℚ_[p])) :
    ∃ r : ZMod p, r^3=ninthPoly (PadicInt.toZMod h) (PadicInt.toZMod u)
      (PadicInt.toZMod v) (PadicInt.toZMod w) := by
  have hnorm : ‖z‖^3≤1 := by
    rw [← norm_pow,hz]
    exact PadicInt.norm_le_one (ninthPoly h u v w)
  have hz₀ : ‖z‖≤1 := by
    by_contra! h
    exact (not_lt_of_ge hnorm) (one_lt_pow₀ h (by decide : 3 ≠ 0))
  let r : ℤ_[p] := ⟨z,hz₀⟩
  have er : r^3=ninthPoly h u v w := Subtype.ext hz
  exact ⟨PadicInt.toZMod r, by rw [← map_pow,er,map_poly]⟩

abbrev RP := Option (ℤ × ℤ)

def inv (p : ℕ) (x : ℤ) : ℤ :=
  (ZMod.val ((x : ZMod p)⁻¹) : ℤ)

def redPoint (p : ℕ) (x y : ℤ) : RP := some (x%p,y%p)

def step (p : ℕ) (a b c : ℤ) (P Q : RP) : RP :=
  match P,Q with
  | none,Q => Q
  | P,none => P
  | some (x,y),some (u,v) =>
      if x=u ∧ (y+v)%p=0 then none else
      let m := (if x=u then (3*a*x^2+2*b*x+c)*inv p (2*y)
                        else (v-y)*inv p (u-x))%p
      let w := ((m^2-b)*inv p a-x-u)%p
      redPoint p w (m*(x-w)-y)

structure Place where
  p : ℕ
  order : ℕ
  h : ℤ
  mark : ℤ × ℤ
  offset : RP := none
  deriving Repr

def Place.advance (l : Place) : RP → RP → RP :=
  step l.p (9*(1-l.h^2)) (9*(1-2*l.h^2)) (3*(1-4*l.h^2))

def Place.orbit (l : Place) : ℕ → RP
  | 0 => none
  | n+1 => l.advance (l.orbit n) (some l.mark)

def Place.translate (l : Place) (tr : Bool) (R : RP) : RP :=
  let R := l.advance R l.offset
  if tr then l.advance R (redPoint l.p (l.h^2*inv l.p (1-l.h^2)) 0) else R

def Place.good (l : Place) : RP → Bool
  | none => cubeResidue l.p (ninthPoly l.h 1 0 0)
  | some (u,v) => cubeResidue l.p (ninthPoly l.h u v 1)

def Place.classes (l : Place) (tr : Bool) : List ℕ :=
  (List.range l.order).filter (fun n => l.good (l.translate tr (l.orbit n)))

theorem orbit_period (l : Place) (h : l.orbit l.order = none) (n : ℕ) :
    l.orbit (l.order+n) = l.orbit n := by
  induction n with
  | zero => simpa [Place.orbit] using h
  | succ n ih =>
    change l.advance (l.orbit (l.order+n)) (some l.mark) =
      l.advance (l.orbit n) (some l.mark)
    rw [ih]

theorem orbit_mod (l : Place) (h : l.orbit l.order = none) (n : ℕ) :
    l.orbit n=l.orbit (n%l.order) := by
  have go : ∀ i j, l.orbit (j+l.order*i)=l.orbit j := by
    intro i j
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.mul_succ,← Nat.add_assoc,Nat.add_comm _ l.order,orbit_period l h,ih]
  conv_lhs => rw [← Nat.mod_add_div n l.order]
  exact go _ _

theorem classes_exact (l : Place) (hn : 0<l.order) (h : l.orbit l.order = none)
    (tr : Bool) (n : ℕ) :
    n%l.order ∈ l.classes tr ↔ l.good (l.translate tr (l.orbit n))=true := by
  rw [orbit_mod l h n]
  simp [Place.classes,Nat.mod_lt _ hn]

def liftClasses (M d : ℕ) (A : List ℕ) : List ℕ :=
  A.flatMap fun a => (List.range d).map fun j => a+M*j

theorem lift_exact {M d n : ℕ} (hM : 0<M) (hd : 0<d) (A : List ℕ)
    (hA : ∀ a ∈ A, a<M) :
    n%(M*d) ∈ liftClasses M d A ↔ n%M ∈ A := by
  have hMd : 0<M*d := Nat.mul_pos hM hd
  have e : (n%(M*d))%M=n%M := Nat.mod_mod_of_dvd _ (dvd_mul_right M d)
  constructor
  · intro hn
    obtain ⟨a,ha,j,_,hj⟩ := by simpa [liftClasses] using hn
    have r : a=n%M := by rw [← e,← hj,Nat.add_mod]; simp [Nat.mod_eq_of_lt (hA a ha)]
    exact r ▸ ha
  · intro hn
    have hq : (n%(M*d))/M<d := (Nat.div_lt_iff_lt_mul hM).2 (by
      simpa [Nat.mul_comm] using Nat.mod_lt n hMd)
    have he := Nat.mod_add_div (n%(M*d)) M
    rw [e] at he
    simp only [liftClasses,List.mem_flatMap,List.mem_map,List.mem_range]
    exact ⟨n%M,hn,_,hq,he⟩

def keep (M d : ℕ) (A : List ℕ) (l : Place) (tr : Bool) : List ℕ :=
  let B := l.classes tr
  (liftClasses M d A).filter fun n => B.contains (n%l.order)

theorem keep_exact {M d n : ℕ} (hM : 0<M) (hd : 0<d) (A : List ℕ)
    (hA : ∀ a ∈ A, a<M) (l : Place) (hl : l.order ∣ M*d) (tr : Bool) :
    n%(M*d) ∈ keep M d A l tr ↔ n%M ∈ A ∧ n%l.order ∈ l.classes tr := by
  simp [keep,lift_exact hM hd A hA,Nat.mod_mod_of_dvd _ hl]

theorem keep_reduced {M d n : ℕ} {A : List ℕ} (hA : ∀ a ∈ A, a<M)
    (l : Place) (tr : Bool) (hn : n ∈ keep M d A l tr) : n<M*d := by
  have hl : n ∈ liftClasses M d A := (List.mem_filter.mp hn).1
  obtain ⟨a,ha,j,hj,rfl⟩ := by simpa [liftClasses] using hl
  have e := Nat.mul_le_mul_left M (show j+1≤d by omega)
  rw [Nat.mul_succ] at e
  have ha' := hA a ha
  omega

def plan (M : ℕ) (A : List ℕ) (tr : Bool) : List (Place × ℕ) → ℕ × List ℕ
  | [] => (M,A)
  | (l,d)::tail => plan (M*d) (keep M d A l tr) tr tail

def valid (M : ℕ) : List (Place × ℕ) → Prop
  | [] => True
  | (l,d)::tail => 0<d ∧ l.order ∣ M*d ∧ valid (M*d) tail

instance (M : ℕ) (ls : List (Place × ℕ)) : Decidable (valid M ls) := by
  induction ls generalizing M with
  | nil => exact isTrue trivial
  | cons pair ls ih => obtain ⟨l,d⟩ := pair; unfold valid; letI := ih (M*d); infer_instance

theorem plan_exact {M n : ℕ} {A : List ℕ} (hM : 0<M) (hA : ∀ a ∈ A, a<M)
    (tr : Bool) (ls : List (Place × ℕ)) (hl : valid M ls) :
    n%(plan M A tr ls).1 ∈ (plan M A tr ls).2 ↔
      n%M ∈ A ∧ ∀ l ∈ ls, n%l.1.order ∈ l.1.classes tr := by
  induction ls generalizing M A with
  | nil => simp [plan]
  | cons x ls ih =>
    obtain ⟨l,d⟩ := x
    obtain ⟨hd,hdiv,ht⟩ := hl
    change (n%(plan (M*d) (keep M d A l tr) tr ls).1 ∈
        (plan (M*d) (keep M d A l tr) tr ls).2) ↔ _
    rw [ih (Nat.mul_pos hM hd) (fun _ => keep_reduced hA l tr) ht,
      keep_exact hM hd A hA l hdiv tr]
    simp [and_assoc]

theorem sieve_exact (tr : Bool) (ls : List (Place × ℕ)) (hl : valid 1 ls) (n : ℕ) :
    n%(plan 1 [0] tr ls).1 ∈ (plan 1 [0] tr ls).2 ↔
      ∀ l ∈ ls, n%l.1.order ∈ l.1.classes tr := by
  simpa [Nat.mod_one] using plan_exact (n:=n) (M:=1) (A:=[0]) (by decide)
    (by simp) tr ls hl

end OMA.WitnessDiagonalGapMWSieve

#print axioms OMA.WitnessDiagonalGapMWSieve.weighted
#print axioms OMA.WitnessDiagonalGapMWSieve.atInfinity
#print axioms OMA.WitnessDiagonalGapMWSieve.map_poly
#print axioms OMA.WitnessDiagonalGapMWSieve.ninth_eq
#print axioms OMA.WitnessDiagonalGapMWSieve.scaled_cube
#print axioms OMA.WitnessDiagonalGapMWSieve.good_factor
#print axioms OMA.WitnessDiagonalGapMWSieve.reduction_cube
#print axioms OMA.WitnessDiagonalGapMWSieve.orbit_mod
#print axioms OMA.WitnessDiagonalGapMWSieve.classes_exact
#print axioms OMA.WitnessDiagonalGapMWSieve.sieve_exact

