import WholeSquarePolarNumerators
import RowPrimePatternControl
import SingleSplitPhase

/-! Lift arbitrary cubic phases, then specialize to both polar controls. -/
namespace OMA.SemiMagicCubes.WholeSquarePolarNumeratorLift

open ResearchClaims WholeSquarePolarNumerators WholeSquareReverseRowConjugate

local notation "red" => PadicInt.toZMod

private theorem unit_at_residue {p : ℕ} [Fact p.Prime] {a : ℤ_[p]}
    (h : red a≠0) : IsUnit a := by
  by_contra hn
  apply h
  have dv := (PadicInt.norm_lt_one_iff_dvd a).mp (PadicInt.not_isUnit_iff.mp hn)
  obtain ⟨b,e⟩ := dv
  rw [e,map_mul,map_natCast,ZMod.natCast_self,zero_mul]

private theorem split_data {p : ℕ} [hp : Fact p.Prime] (split : p%3=1) :
    (3 : ZMod p)≠0 ∧ ∃ w : ZMod p, w^3=1 ∧ w≠1 := by
  have p3 : p≠3 := by omega
  have c : (3:ZMod p)≠0 := by
    intro e
    have d : p∣3 := (ZMod.natCast_eq_zero_iff 3 p).mp e
    exact p3 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three).mp d)
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have d : 3 ∣ Fintype.card (ZMod p)ˣ := by
    rw [ZMod.card_units,show p-1=3*(p/3) by omega]
    exact dvd_mul_right 3 _
  obtain ⟨t,ht⟩ := exists_prime_orderOf_dvd_card 3 d
  have t3 : t^3=1 := by rw [←ht,pow_orderOf_eq_one]
  refine ⟨c,(t:ZMod p),?_,?_⟩
  · rw [←Units.val_pow_eq_pow_val,t3,Units.val_one]
  · intro e
    rw [Units.val_eq_one.mp e,orderOf_one] at ht
    omega

private theorem phase_root {p : ℕ} [Fact p.Prime] (c : (3:ZMod p)≠0) {w : ZMod p}
    (h : w^3=1) : ∃ a : ℤ_[p], a^3=1 ∧ red a=w := by
  have nw : w≠0 := by rintro rfl; norm_num at h
  have wv : ((w.val : ℤ) : ZMod p)=w := by simp
  obtain ⟨a,a3,ar⟩ := RowPrimePatternControl.root_near (p:=p) (u:=1) (A:=(w.val:ℤ))
    (by push_cast; rw [ZMod.natCast_zmod_val]; exact mul_ne_zero c (pow_ne_zero 2 nw))
    (by push_cast; rw [ZMod.natCast_zmod_val,h,sub_self])
  exact ⟨a,by simpa using a3,ar.trans wv⟩

private theorem phase_unique {p : ℕ} [Fact p.Prime] (c : (3:ZMod p)≠0) {a b : ℤ_[p]}
    (a3 : a^3=1) (b3 : b^3=1) (eq : red a=red b) : a=b := by
  have aunit : red a≠0 := by
    have h := congrArg red a3
    rw [map_pow,map_one] at h
    intro z
    rw [z,zero_pow (by decide : (3:ℕ)≠0)] at h
    exact zero_ne_one h
  have e : red (a^2+a*b+b^2) = 3*(red a)^2 := by
    simp only [map_add,map_mul,map_pow,←eq]
    ring
  have co := unit_at_residue (e ▸ mul_ne_zero c (pow_ne_zero 2 aunit))
  have pr : (a-b)*(a^2+a*b+b^2)=0 := by linear_combination a3-b3
  exact sub_eq_zero.mp ((mul_eq_zero.mp pr).resolve_right co.ne_zero)

/-- For every positive depth choose the branch of the cube root reducing to 1.
The difference from 1 is divisible to the entire prescribed depth. -/
theorem near_one {p : ℕ} [Fact p.Prime] (c : (3:ZMod p)≠0) (n : ℕ) (m : ℤ) :
    ∃ a : ℤ_[p], a^3=((1+(p:ℤ)^(n+1)*m:ℤ):ℤ_[p]) ∧ red a=1 ∧
      (p:ℤ_[p])^(n+1) ∣ a-1 := by
  obtain ⟨a,h,ar⟩ := RowPrimePatternControl.root_near (p:=p)
    (u:=1+(p:ℤ)^(n+1)*m) (A:=1)
    (by simpa using c)
    (by push_cast; simp)
  have rr : red a=1 := by simpa using ar
  have u : IsUnit (a^2+a+1) := by
    apply unit_at_residue
    have v : red (a^2+a+1)=3 := by
      simp only [map_add,map_pow,map_one,rr,one_pow]
      norm_num
    rwa [v]
  have e : a^3-1=(a-1)*(a^2+a+1) := by ring
  have d : (p:ℤ_[p])^(n+1) ∣ a^3-1 := by
    rw [h]
    push_cast
    refine ⟨(m:ℤ_[p]),?_⟩
    ring
  exact ⟨a,h,rr,u.dvd_mul_right.mp (e ▸ d)⟩

def values (p n : ℕ) (i j : Fin 3) : ℤ :=
  1+(p:ℤ)^(n+1)*(3*(i.val:ℤ)+(j.val:ℤ))

theorem value_properties {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (∀ i j, 0<values p n i j) ∧
    (∀ i j, values p n i j + values p n 0 0 = values p n i 0 + values p n 0 j) ∧
    Function.Injective (fun w : Fin 3 × Fin 3 => values p n w.1 w.2) := by
  have pp : (0:ℤ)<p := by exact_mod_cast hp.pos
  refine ⟨?_,?_,?_⟩
  · intro i j
    unfold values
    positivity
  · intro i j
    simp [values]
    ring
  · rintro ⟨i,j⟩ ⟨k,l⟩ h
    change values p n i j = values p n k l at h
    unfold values at h
    have e : 3*(i.val:ℤ)+(j.val:ℤ)=3*(k.val:ℤ)+(l.val:ℤ) :=
      mul_left_cancel₀ (pow_ne_zero _ pp.ne') (add_left_cancel h)
    apply Prod.ext
    · apply Fin.ext
      change i.val=k.val
      omega
    · apply Fin.ext
      change j.val=l.val
      omega

abbrev RIndex := Fin 3 × Fin 3

private theorem phase_polar_dvd {p : ℕ} [Fact p.Prime] (c : (3:ZMod p)≠0)
    {d x y z a b e : ℤ_[p]} (ac : a^3=1) (bc : b^3=1) (ec : e^3=1)
    (dx : d∣x-a) (dy : d∣y-b) (dz : d∣z-e)
    (h : polar (red a) (red b) (red e)=0) : d∣polar x y z := by
  have a2 : (a^2)^3=1 := by rw [←pow_mul,show 2*3=3*2 by decide,pow_mul,ac,one_pow]
  have be : (b*e)^3=1 := by simp [mul_pow,bc,ec]
  have same : red (a^2)=red (b*e) := by
    simpa only [polar,map_pow,map_mul,sub_eq_zero] using h
  have same' := phase_unique c a2 be same
  have f : polar x y z = (x-a)*(x+a)-(y-b)*z-b*(z-e) := by
    unfold polar
    linear_combination same'
  rw [f]
  exact dvd_sub (dvd_sub (dvd_mul_of_dvd_left dx _) (dvd_mul_of_dvd_left dy _)) (dvd_mul_of_dvd_right dz _)

structure Lift {p : ℕ} [Fact p.Prime] (n : ℕ) (G : Grid (ZMod p)) (g : Grid ℤ_[p]) : Prop where
  cubes : ∀ i j, (g i j)^3=(values p n i j : ℤ_[p])
  residue : ∀ i j, red (g i j)=G i j
  polarDvd : ∀ a b c : RIndex,
    polar (G a.1 a.2) (G b.1 b.2) (G c.1 c.2)=0 →
    (p:ℤ_[p])^(n+1) ∣ polar (g a.1 a.2) (g b.1 b.2) (g c.1 c.2)

/-- Any nine cube-root-of-unity phases lift to the same nine distinct
positive additive values, preserving all polar matches to the given depth. -/
theorem lift_phases {p : ℕ} [Fact p.Prime] (c : (3:ZMod p)≠0) (n : ℕ)
    (G : Grid (ZMod p)) (phase : ∀ i j, (G i j)^3=1) :
    ∃ g : Grid ℤ_[p], Lift n G g := by
  have a (i j : Fin 3) := phase_root c (phase i j)
  choose q q3 qr using a
  have b (i j : Fin 3) := near_one c n (3*(i.val:ℤ)+(j.val:ℤ))
  choose u u3 ur ud using b
  let g : Grid ℤ_[p] := fun i j => q i j*u i j
  have near (i j : Fin 3) : (p:ℤ_[p])^(n+1) ∣ g i j-q i j := by
    rw [show g i j-q i j = q i j*(u i j-1) by unfold g; ring]
    exact dvd_mul_of_dvd_right (ud i j) _
  refine ⟨g,⟨?_,?_,?_⟩⟩
  · intro i j
    dsimp [g]
    rw [mul_pow,q3,one_mul,u3,values]
  · intro i j
    simp [g,qr,ur]
  · intro a b c' h
    apply phase_polar_dvd c (q3 a.1 a.2) (q3 b.1 b.2) (q3 c'.1 c'.2)
      (near a.1 a.2) (near b.1 b.2) (near c'.1 c'.2)
    simpa only [qr] using h

def RowMatch {R : Type} [Ring R] (d : R) (g : Grid R) : Prop :=
  ∀ i, d ∣ polar (g i 0) (g i 1) (g i 2) ∧ d ∣ polar (g i 1) (g i 2) (g i 0) ∧
    d ∣ polar (g i 2) (g i 0) (g i 1)

private theorem row_match {p : ℕ} [Fact p.Prime] {n} {G : Grid (ZMod p)} {g : Grid ℤ_[p]}
    (h : Lift n G g) (zero : RowMatch 0 G) : RowMatch ((p:ℤ_[p])^(n+1)) g := by
  intro i
  obtain ⟨a,b,c⟩ := zero i
  exact ⟨h.polarDvd (i,0) (i,1) (i,2) (zero_dvd_iff.mp a),
    h.polarDvd (i,1) (i,2) (i,0) (zero_dvd_iff.mp b),
    h.polarDvd (i,2) (i,0) (i,1) (zero_dvd_iff.mp c)⟩

private theorem transpose_lift {p : ℕ} [Fact p.Prime] {n} {G : Grid (ZMod p)} {g : Grid ℤ_[p]}
    (h : Lift n G g) (zero : RowMatch 0 (fun i j => G j i)) :
    RowMatch ((p:ℤ_[p])^(n+1)) (fun i j => g j i) := by
  intro i
  obtain ⟨a,b,c⟩ := zero i
  exact ⟨h.polarDvd (0,i) (1,i) (2,i) (zero_dvd_iff.mp a),
    h.polarDvd (1,i) (2,i) (0,i) (zero_dvd_iff.mp b),
    h.polarDvd (2,i) (0,i) (1,i) (zero_dvd_iff.mp c)⟩

/-- Both phase matrices lift at every split prime, on exactly the same
integer value table. In the first lift the determinant is a unit.
In the second lift each column has a unit polar coordinate. -/
theorem both_phase_lifts {p : ℕ} [Fact p.Prime] (split : p%3=1) (n : ℕ) :
    ∃ G H : Grid (ZMod p), ∃ g h : Grid ℤ_[p],
      Lift n G g ∧ Lift n H h ∧ RowMatch ((p:ℤ_[p])^(n+1)) g ∧
      RowMatch ((p:ℤ_[p])^(n+1)) (fun i j => g j i) ∧
      IsUnit (Matrix.of g).det ∧ RowMatch ((p:ℤ_[p])^(n+1)) h ∧
      ∀ j, IsUnit (polar (h 1 j) (h 2 j) (h 0 j)) := by
  obtain ⟨c,w,w3,wn⟩ := split_data split
  obtain ⟨G,fixG,rows,cols,det⟩ := split_phase_matrix w3 wn c
  obtain ⟨H,fixH,rowsH,colsH⟩ := one_axis_phase w3 wn
  obtain ⟨g,hg⟩ := lift_phases c n G fixG
  obtain ⟨h,hh⟩ := lift_phases c n H fixH
  have row0 {U : Grid (ZMod p)} (e : ∀ i, polar (U i 0) (U i 1) (U i 2)=0 ∧
      polar (U i 1) (U i 2) (U i 0)=0 ∧ polar (U i 2) (U i 0) (U i 1)=0) :
      RowMatch 0 U := by simpa only [RowMatch,zero_dvd_iff] using e
  refine ⟨G,H,g,h,hg,hh,row_match hg (row0 rows),transpose_lift hg (row0 cols),
    ?_,row_match hh (row0 rowsH),?_⟩
  · apply unit_at_residue
    let f : ℤ_[p] →+* ZMod p := PadicInt.toZMod
    change f (Matrix.of g).det ≠ 0
    rw [f.map_det]
    have eq : f.mapMatrix (Matrix.of g)=G := by
      ext i j
      exact hg.residue i j
    rwa [eq]
  · intro j
    apply unit_at_residue
    simpa only [polar,map_sub,map_pow,map_mul,hh.residue] using colsH j

/-- The first row can have a nontrivial physical p-power scale while
its primitive polar content has an independently chosen depth. -/
def overlapValues (p s n : ℕ) (i j : Fin 3) : ℤ :=
  if i=0 then (p:ℤ)^(3*s)+(p:ℤ)^(3*s+n+1)*(j.val:ℤ)
  else values p (3*s+n) i j

theorem same_axis_overlap {p : ℕ} [Fact p.Prime] (split : p%3=1) (s n : ℕ) :
    ∃ (g : Grid ℤ_[p]) (a : Fin 3 → ℤ_[p]),
      (∀ i j, (g i j)^3=(overlapValues p s n i j : ℤ_[p])) ∧
      (∀ i j, overlapValues p s n i j + overlapValues p s n 0 0 =
        overlapValues p s n i 0 + overlapValues p s n 0 j) ∧
      (∀ j, g 0 j=(p:ℤ_[p])^s*a j ∧ IsUnit (a j)) ∧ (∀ j, IsUnit (g 1 j)) ∧
      IsUnit (a 1-a 0) ∧
      RowMatch ((p:ℤ_[p])^(n+1)) (fun _ j => a j) := by
  obtain ⟨c,w,w3,wn⟩ := split_data split
  have w6 : w^6=1 := by rw [show 6=3*2 by decide,pow_mul,w3,one_pow]
  have w4 : w^4=w := by rw [pow_succ,w3,one_mul]
  have w12 : w*w^2=1 := by rw [mul_comm,←pow_succ,w3]
  let G : Grid (ZMod p) := fun _ j => ![1,w,w^2] j
  have phase (i j : Fin 3) : (G i j)^3=1 := by
    fin_cases j <;> simp [G,←pow_mul,w3,w6]
  have rz : RowMatch 0 G := by
    intro i
    simp [G,polar,w12,←pow_mul,w4]
  obtain ⟨u,hu⟩ := lift_phases c n G phase
  obtain ⟨v,hv⟩ := lift_phases c (3*s+n) (fun _ _ => 1) (by simp)
  let a := u 0
  let g : Grid ℤ_[p] := fun i j => if i=0 then (p:ℤ_[p])^s*a j else v i j
  have un (j : Fin 3) : IsUnit (a j) := by
    apply unit_at_residue
    change PadicInt.toZMod (u 0 j) ≠ 0
    rw [hu.residue]
    intro e
    have e3 := phase 0 j
    rw [e,zero_pow (by decide : (3:ℕ)≠0)] at e3
    exact zero_ne_one e3
  refine ⟨g,a,?_,?_,?_,?_,?_,fun _ => row_match hu rz 0⟩
  · intro i j
    by_cases h : i=0
    · subst i
      have e : (g 0 j)^3=(p:ℤ_[p])^(3*s)*(u 0 j)^3 := by
        simp [g,a,mul_pow,←pow_mul,Nat.mul_comm s 3]
      rw [e,hu.cubes,overlapValues,if_pos rfl,values]
      simp only [Fin.val_zero,Int.natCast_zero,mul_zero,zero_add]
      push_cast
      rw [mul_add,mul_one,←mul_assoc,←pow_add,Nat.add_assoc]
    · simpa only [g,overlapValues,if_neg h] using hv.cubes i j
  · intro i j
    by_cases h : i=0
    · subst i
      exact add_comm _ _
    · simp [overlapValues,h,values]
      ring
  · intro j
    exact ⟨by simp [g],un j⟩
  · intro j
    apply unit_at_residue
    simp [g,hv.residue]
  · apply unit_at_residue
    simpa [a,map_sub,hu.residue,G,sub_ne_zero] using wn

#print axioms near_one
#print axioms value_properties
#print axioms lift_phases
#print axioms both_phase_lifts
#print axioms same_axis_overlap

end OMA.SemiMagicCubes.WholeSquarePolarNumeratorLift
