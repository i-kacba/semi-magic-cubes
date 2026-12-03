import WholeSquareCornerDescentProduct
import WholeSquareIntegralTwistLocal

/-! Eight-root gluing and simultaneous finite-place controls for residual height. -/

namespace OMA.SemiMagicCubes.WholeSquareCornerDescent

open WholeSquareIntegralTwistLocal

/-- All four residuals on the opposite face have four known neighbors each. -/
private def eight (x : ℕ) (v : Cell) :=
  (![![798,7980,4424],![7182,9576,7700],![10431,11799,x]] : Fin 3 → Fin 3 → ℕ) v.1 v.2

theorem eight_face (x : ℕ) : reduce (eight x) (0,0)=1 ∧ reduce (eight x) (0,1)=5 ∧
    reduce (eight x) (1,0)=3 ∧ reduce (eight x) (1,1)=2 := by
  have same {w : Cell} (ok : w≠(2,2)) : eight x w=eight 1 w := by
    obtain ⟨i,j⟩ := w
    fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim (ok rfl)
  have face (w : Cell) (nw : w≠(2,2)) (nn : ∀ k, neighbors w k≠(2,2)) :
      reduce (eight x) w=reduce (eight 1) w := by
    unfold reduce content
    simp only [same nw, same (nn _)]
  rw [face (0,0) (by decide) (by decide),face (0,1) (by decide) (by decide),
    face (1,0) (by decide) (by decide),face (1,1) (by decide) (by decide)]
  decide +kernel

/-- The disagreement already occurs on a face independent of the ninth root. -/
theorem eight_face_disagrees (x : ℕ) : reduce (eight x) (0,0)^3+reduce (eight x) (1,1)^3 ≠
    reduce (eight x) (0,1)^3+reduce (eight x) (1,0)^3 := by
  obtain ⟨a,b,c,d⟩ := eight_face x
  rw [a,b,c,d]; decide

def offset (w : Cell) := u w.1+v w.2
def value (n : ℕ) (w : Cell) := 1+scale n*(30+offset w)

theorem local_shape (n : ℕ) :
    (∀ i k j l, value n (i,j)+value n (k,l)=value n (k,j)+value n (i,l)) ∧
    (∀ r j, value n ((indexPair r).2,j)=value n ((indexPair r).1,j)+twist n (.inl r) ∧
      value n (j,(indexPair r).2)=value n (j,(indexPair r).1)+twist n (.inr r)) ∧
    (∀ s, ThreeRationalTranslates.CubeFree (twist n s)) := by
  have shift (w : Cell) : value n w=30*scale n+val n w.1 w.2 := by
    unfold value val offset; ring
  refine ⟨?_,?_,twists_free n⟩
  · intro i k j l; unfold value offset; ring
  · intro r j
    have e := shared_gaps n r j
    simp only [shift,add_assoc]
    exact ⟨congrArg (30*scale n+·) e.1, congrArg (30*scale n+·) e.2⟩

theorem local_coprime {n : ℕ} (hn : 30≤n) {a b : Cell} (ne : a≠b) :
    (value n a).Coprime (value n b) := by
  by_contra no
  obtain ⟨p,hp,pa,pb⟩ := Nat.Prime.not_coprime_iff_dvd.mp no
  have noScale : ¬ p ∣ scale n := by
    intro ps
    have hit := dvd_mul_of_dvd_left ps (30+offset a)
    have one : (p:ℤ) ∣ 1 := by
      have eq : (1:ℤ)=(value n a:ℤ)-((scale n*(30+offset a):ℕ):ℤ) := by
        unfold value; push_cast; ring
      rw [eq]
      exact dvd_sub (by exact_mod_cast pa) (by exact_mod_cast hit)
    exact hp.not_dvd_one (by exact_mod_cast one)
  have diff : (p:ℤ) ∣ (scale n:ℤ)*((offset a:ℤ)-(offset b:ℤ)) := by
    have eq : (scale n:ℤ)*((offset a:ℤ)-(offset b:ℤ))=(value n a:ℤ)-(value n b:ℤ) := by
      unfold value; push_cast; ring
    rw [eq]
    exact dvd_sub (by exact_mod_cast pa) (by exact_mod_cast pb)
  have od := ((Nat.prime_iff_prime_int.mp hp).dvd_mul.mp diff).resolve_left (by exact_mod_cast noScale)
  have od' : p ∣ ((offset a:ℤ)-(offset b:ℤ)).natAbs := Int.ofNat_dvd_left.mp od
  have bound : ∀ i j : Cell, i≠j → 0<((offset i:ℤ)-(offset j:ℤ)).natAbs ∧
      ((offset i:ℤ)-(offset j:ℤ)).natAbs≤30 := by decide
  obtain ⟨dp,sm⟩ := bound a b ne
  exact noScale (dvd_mul_of_dvd_right (hp.dvd_primorial_iff.mpr ((Nat.le_of_dvd dp od').trans (sm.trans hn))) 3)

/-- Applying the content calculation to the integer values in the local
relaxation puts their entire product in the largest layer. -/
theorem local_value_layers {n : ℕ} (hn : 30≤n) :
    reduce (value n)=value n ∧ triple (value n)=1 ∧ second (value n)=1 ∧
      largest (value n)=∏ w, value n w := by
  have pos (w : Cell) : 0<value n w := by unfold value; omega
  have fixed := (unchanged_iff pos).mpr (fun _ _ h => local_coprime hn h.1)
  have cp {i k : Fin 3} (ne : i≠k) : (rowProd (value n) i).Coprime (rowProd (value n) k) := by
    unfold rowProd
    rw [fixed]
    apply Nat.coprime_prod_left_iff.mpr
    intro j _
    apply Nat.coprime_prod_right_iff.mpr
    intro l _
    exact local_coprime hn (fun e => ne (congrArg Prod.fst e))
  have a : Nat.gcd (rowProd (value n) 0) (rowProd (value n) 1)=1 := cp (by decide)
  have b : Nat.gcd (rowProd (value n) 0) (rowProd (value n) 2)=1 := cp (by decide)
  have c : Nat.gcd (rowProd (value n) 1) (rowProd (value n) 2)=1 := cp (by decide)
  have B : triple (value n)=1 := by simp [triple,c]
  have M : second (value n)=1 := by simp [second,a,b,c]
  refine ⟨fixed,B,M,?_⟩
  have U := product_layers pos
  rw [B,M,mul_one,mul_one] at U
  rw [←U,Fintype.prod_prod_type]
  simp only [mass,rowProd,fixed,Fin.prod_univ_three,mul_assoc]

theorem comparable (n : ℕ) (w : Cell) :
    value n w ≤ value n (2,2) ∧ value n (2,2) ≤ 2*value n w := by
  have h : ∀ i : Cell, offset i≤30 := by decide
  have top : offset (2,2)=30 := by decide
  unfold value
  rw [top]
  have low := Nat.mul_le_mul_left (scale n) (show 30+offset w≤30+30 by have := h w; omega)
  constructor
  · omega
  · nlinarith only [Nat.zero_le (scale n*offset w)]

/-- The full degree-nine value product survives this local relaxation. -/
theorem comparable_product (n : ℕ) :
    value n (2,2)^9 ≤ 2^9*∏ w : Cell, value n w := by
  have h := Finset.prod_le_prod' (s:=Finset.univ) (fun w (_ : w∈Finset.univ) => (comparable n w).2)
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Finset.prod_mul_distrib] using h

/-- Nine integral p-adic roots on the same nine values, for each chosen place. -/
theorem local_cubes {p n : ℕ} [pr : Fact p.Prime] (pn : p≤n) :
    ∃ roots : Cell → ℤ_[p], ∀ w, (roots w)^3=(value n w : ℤ_[p]) := by
  suffices all : ∀ w, ∃ a : ℤ_[p], a^3=(value n w : ℤ_[p]) by
    choose g h using all; exact ⟨g,h⟩
  intro w
  by_cases e : p=3
  · subst p
    obtain ⟨b,hb⟩ := Nat.prime_three.dvd_primorial_iff.mpr pn
    let t : ℤ := (b:ℤ)*(30+(offset w:ℤ))
    have y : ((value n w : ℕ):ℤ)=1+9*t := by unfold value scale; rw [hb]; push_cast; dsimp [t]; ring
    obtain ⟨a,ha⟩ := SixGapSharpness.cube_of_mod_27 (u:=(value n w : ℤ)) (a:=1+3*t)
      (by omega) (by rw [y]; exact ⟨t^2+t^3,by ring⟩)
    exact ⟨a,by simpa using ha⟩
  · have no : ¬(p:ℤ) ∣ 3 := by
      intro pd; exact e ((Nat.prime_dvd_prime_iff_eq pr.out Nat.prime_three).mp (by exact_mod_cast pd))
    have dv : p ∣ scale n*(30+offset w) :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pr.out.dvd_primorial_iff.mpr pn) 3) _
    obtain ⟨a,ha⟩ := SixGapSharpness.cube_of_mod_p (p:=p) (u:=(value n w : ℤ)) (a:=1)
      (by simpa using no) (by
        unfold value
        push_cast
        simpa using dvd_neg.mpr (by exact_mod_cast dv : (p:ℤ) ∣ (scale n:ℤ)*(30+(offset w:ℤ))))
    exact ⟨a,by simpa using ha⟩

theorem varying_height (B : ℕ) : ∃ n, B<n ∧ 30≤n ∧ B<scale n ∧ B<value n (2,2) := by
  obtain ⟨p,bp,hp⟩ := Nat.exists_infinite_primes (max (B+1) 30)
  have hit : p ∣ scale p := dvd_mul_of_dvd_right (hp.dvd_primorial_iff.mpr (le_refl p)) 3
  have sp : p ≤ scale p := Nat.le_of_dvd (Nat.mul_pos (by decide : 0<3) (primorial_pos p)) hit
  refine ⟨p,by omega,by omega,by omega,?_⟩
  unfold value
  rw [show offset (2,2)=30 by decide]
  omega

#print axioms eight_face
#print axioms eight_face_disagrees
#print axioms local_shape
#print axioms local_coprime
#print axioms local_value_layers
#print axioms comparable
#print axioms comparable_product
#print axioms local_cubes
#print axioms varying_height

end OMA.SemiMagicCubes.WholeSquareCornerDescent
