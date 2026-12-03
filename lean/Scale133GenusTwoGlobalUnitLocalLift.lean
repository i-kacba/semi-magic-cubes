import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic

/-! A simultaneous square-root lift in the three integral cubic coordinates. -/
namespace OMA.SemiMagicCubes.Scale133Global.UnitLocal
noncomputable section

abbrev Vec (R : Type*) := Fin 3 → R

def sqv {R : Type*} [CommRing R] (x : Vec R) : Vec R :=
  ![x 0*x 0+2631218*(x 1*x 1)+150541456*(x 1*x 2)+37635364*(x 2*x 2),
    2*(x 0*x 1)-1147*(x 1*x 1)+16406*(x 2*x 2),
    2*(x 0*x 2)+4588*(x 1*x 1)+2294*(x 1*x 2)]

theorem sq_zero {R : Type*} [CommRing R] (x : Vec R) : sqv x 0=
    x 0*x 0+2631218*(x 1*x 1)+150541456*(x 1*x 2)+37635364*(x 2*x 2) := rfl
theorem sq_one {R : Type*} [CommRing R] (x : Vec R) : sqv x 1=
    2*(x 0*x 1)-1147*(x 1*x 1)+16406*(x 2*x 2) := rfl
theorem sq_two {R : Type*} [CommRing R] (x : Vec R) : sqv x 2=
    2*(x 0*x 2)+4588*(x 1*x 1)+2294*(x 1*x 2) := rfl

def val3 {R A : Type*} [CommRing R] [CommRing A] (h : R →+* A) (b g : A) (v : Vec R) : A :=
  h (v 0)+h (v 1)*b+h (v 2)*g

def Table {A : Type*} [CommRing A] (b g : A) : Prop :=
  b^2=2631218-1147*b+4588*g ∧ b*g=75270728+1147*g ∧ g^2=37635364+16406*b

theorem val_square {R A : Type*} [CommRing R] [CommRing A] (h : R →+* A) (b g : A)
    (ht : Table b g) (v : Vec R) : val3 h b g (sqv v)=(val3 h b g v)^2 := by
  simp only [val3,sq_zero,sq_one,sq_two,map_add,map_sub,map_mul,map_ofNat]
  linear_combination -(h (v 1))^2*ht.1-2*h (v 1)*h (v 2)*ht.2.1-(h (v 2))^2*ht.2.2

variable {p : ℕ} [Fact (Nat.Prime p)]
abbrev O (p : ℕ) [Fact (Nat.Prime p)] := ℤ_[p]

theorem add_bound {a b c d : O p} {r : ℝ} (h : ‖a-c‖≤r) (k : ‖b-d‖≤r) :
    ‖(a+b)-(c+d)‖≤r := by
  rw [show (a+b)-(c+d)=(a-c)+(b-d) by ring]
  exact (PadicInt.nonarchimedean _ _).trans (max_le h k)

theorem sub_bound {a b c d : O p} {r : ℝ} (h : ‖a-c‖≤r) (k : ‖b-d‖≤r) :
    ‖(a-b)-(c-d)‖≤r := by
  rw [show (a-b)-(c-d)=(a-c)+ -(b-d) by ring]
  exact (PadicInt.nonarchimedean _ _).trans (max_le h ((norm_neg _).le.trans k))

theorem mul_bound {a b c d : O p} {r : ℝ} (h : ‖a-c‖≤r) (k : ‖b-d‖≤r) :
    ‖a*b-c*d‖≤r := by
  rw [show a*b-c*d=(a-c)*b+c*(b-d) by ring]
  apply (PadicInt.nonarchimedean _ _).trans
  rw [norm_mul,norm_mul]
  exact max_le ((mul_le_mul_of_nonneg_left (PadicInt.norm_le_one _) (norm_nonneg _)).trans (by simpa using h))
    ((mul_le_mul_of_nonneg_right (PadicInt.norm_le_one _) (norm_nonneg _)).trans (by simpa using k))

theorem sq_bound (x y : Vec (O p)) (i : Fin 3) : ‖sqv x i-sqv y i‖≤dist x y := by
  have coord (j : Fin 3) : ‖x j-y j‖≤dist x y := by
    rw [←dist_eq_norm]
    exact (dist_pi_le_iff dist_nonneg).mp le_rfl j
  have same (a : O p) : ‖a-a‖≤dist x y := by simp
  have prod (i j : Fin 3) := mul_bound (coord i) (coord j)
  have term (a : O p) (i j : Fin 3) := mul_bound (same a) (prod i j)
  fin_cases i
  · exact add_bound (add_bound (add_bound (prod 0 0) (term _ 1 1)) (term _ 1 2)) (term _ 2 2)
  · exact add_bound (sub_bound (term _ 0 1) (term _ 1 1)) (term _ 2 2)
  · exact add_bound (add_bound (term _ 0 2) (term _ 1 1)) (term _ 1 2)

theorem small_of_dvd (P : ℕ) (hp : p∣P) : ‖(P:O p)‖<1 := by
  obtain ⟨n,rfl⟩ := hp
  rw [Nat.cast_mul,norm_mul]
  have h := mul_le_mul_of_nonneg_left (PadicInt.norm_le_one (n:O p)) (norm_nonneg (p:O p))
  rw [mul_one] at h
  rw [PadicInt.norm_p] at h ⊢
  exact h.trans_lt (inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : Nat.Prime p).one_lt))

theorem correction (P : ℕ) (hp : p∣P) (b : Vec (O p)) :
    ∃ z : Vec (O p), ∀ i, z i+(P:O p)*sqv z i=b i := by
  let f (z : Vec (O p)) : Vec (O p) := fun i => b i-(P:O p)*sqv z i
  have hf : ContractingWith ‖(P:O p)‖₊ f := by
    refine ⟨small_of_dvd P hp,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    apply (dist_pi_le_iff (mul_nonneg (norm_nonneg _) dist_nonneg)).mpr
    intro i
    rw [dist_eq_norm]
    change ‖(b i-(P:O p)*sqv x i)-(b i-(P:O p)*sqv y i)‖≤_
    rw [show (b i-(P:O p)*sqv x i)-(b i-(P:O p)*sqv y i) = -((P:O p)*(sqv x i-sqv y i)) by ring,
      norm_neg,norm_mul]
    exact mul_le_mul_of_nonneg_left (sq_bound ..) (norm_nonneg _)
  let z := hf.fixedPoint f
  refine ⟨z,fun i => ?_⟩
  have e := congrFun hf.fixedPoint_isFixedPt.eq i
  change b i-(P:O p)*sqv z i=z i at e
  linear_combination -e

theorem simultaneous_root (P : ℕ) (hp : p∣P) (d : Vec (O p)) :
    ∃ z : Vec (O p), ∀ {A : Type} [CommRing A] (h : O p →+* A) (b g : A), Table b g →
      (1+2*P*val3 h b g z)^2=1+4*P*val3 h b g d := by
  obtain ⟨z,hz⟩ := correction P hp d
  refine ⟨z,?_⟩
  intro A _ h b g ht
  have e : val3 h b g z+P*val3 h b g (sqv z)=val3 h b g d := by
    simp only [val3,←hz 0,←hz 1,←hz 2,map_add,map_mul,map_natCast]
    ring
  rw [val_square _ _ _ ht] at e
  linear_combination 4*(P:A)*e

#print axioms sq_zero
#print axioms sq_one
#print axioms sq_two
#print axioms Vec
#print axioms sqv
#print axioms val3
#print axioms Table
#print axioms val_square
#print axioms O
#print axioms add_bound
#print axioms sub_bound
#print axioms mul_bound
#print axioms sq_bound
#print axioms small_of_dvd
#print axioms correction
#print axioms simultaneous_root

end
end OMA.SemiMagicCubes.Scale133Global.UnitLocal
