import WholeSquareCornerDescentGrid

/-! The exact three layers of the nine-root product and the common sum of cubes. -/

namespace OMA.SemiMagicCubes.WholeSquareCornerDescent

def commonSum (z : Roots) := z (0,0)^3+z (1,1)^3+z (2,2)^3

theorem common_sum {z : Roots} (h : Rect z) (f : Fin 3 → Fin 3) (inj : Function.Injective f) :
    z (0,f 0)^3+z (1,f 1)^3+z (2,f 2)^3=commonSum z := by
  let σ := Equiv.ofBijective f inj.bijective_of_finite
  have shuffle (F : Fin 3 → ℕ) :
      F (f 0)+F (f 1)+F (f 2)=F 0+F 1+F 2 := by
    simpa only [Fin.sum_univ_three,add_assoc,σ,Equiv.coe_ofBijective] using σ.sum_comp F
  unfold commonSum
  have s := shuffle (fun j => z (0,j)^3)
  have a := h 1 0 (f 1) 0
  have b := h 2 0 (f 2) 0
  have c := h 1 0 1 0
  have d := h 2 0 2 0
  omega

def rowProd (z : Roots) (i : Fin 3) := ∏ j : Fin 3, reduce z (i,j)
def triple (z : Roots) := Nat.gcd (rowProd z 0) (Nat.gcd (rowProd z 1) (rowProd z 2))
def second (z : Roots) := Nat.lcm (Nat.gcd (rowProd z 0) (rowProd z 1))
  (Nat.lcm (Nat.gcd (rowProd z 0) (rowProd z 2)) (Nat.gcd (rowProd z 1) (rowProd z 2)))
def largest (z : Roots) := Nat.lcm (rowProd z 0) (Nat.lcm (rowProd z 1) (rowProd z 2))
def mass (z : Roots) := rowProd z 0 * rowProd z 1 * rowProd z 2

private theorem row_pos {z : Roots} (pos : ∀ v, 0<z v) (i) : 0<rowProd z i :=
  Finset.prod_pos fun _ _ => reduced_pos pos _

/-- The three row-product layers are exact. At every prime they have respectively
the largest, median and smallest of the three row-product exponents. -/
theorem product_layers {z : Roots} (pos : ∀ v, 0<z v) :
    mass z=largest z*second z*triple z := by
  have pos' (i) := (row_pos pos i).ne'
  have gn (i j) := Nat.gcd_ne_zero_left (n:=rowProd z j) (pos' i)
  have ln (i j) := Nat.lcm_ne_zero (pos' i) (pos' j)
  have three := Nat.gcd_ne_zero_left (n:=Nat.gcd (rowProd z 1) (rowProd z 2)) (pos' 0)
  have two := Nat.lcm_ne_zero (gn 0 1) (Nat.lcm_ne_zero (gn 0 2) (gn 1 2))
  have one := Nat.lcm_ne_zero (pos' 0) (ln 1 2)
  apply Nat.factorization_inj (mul_ne_zero (mul_ne_zero (pos' 0) (pos' 1)) (pos' 2))
    (mul_ne_zero (mul_ne_zero one two) three)
  ext p
  rw [Nat.factorization_mul (mul_ne_zero (pos' 0) (pos' 1)) (pos' 2),
    Nat.factorization_mul (pos' 0) (pos' 1), Nat.factorization_mul (mul_ne_zero one two) three,
    Nat.factorization_mul one two,Nat.factorization_lcm (pos' 0) (ln 1 2),
    Nat.factorization_lcm (pos' 1) (pos' 2),
    Nat.factorization_lcm (gn 0 1) (Nat.lcm_ne_zero (gn 0 2) (gn 1 2)),
    Nat.factorization_lcm (gn 0 2) (gn 1 2),
    Nat.factorization_gcd (pos' 0) (gn 1 2),Nat.factorization_gcd (pos' 0) (pos' 1),
    Nat.factorization_gcd (pos' 0) (pos' 2),Nat.factorization_gcd (pos' 1) (pos' 2)]
  let a := (rowProd z 0).factorization p
  let b := (rowProd z 1).factorization p
  let c := (rowProd z 2).factorization p
  change a+b+c = max a (max b c)+max (min a b) (max (min a c) (min b c))+min a (min b c)
  omega

/-- A nontrivial prime power in one row product is carried by a single cell. -/
theorem row_carrier {z : Roots} (pos : ∀ v, 0<z v) {p e : ℕ} (hp : p.Prime) (he : 0<e)
    (i : Fin 3) (div : p^e ∣ rowProd z i) : ∃ j, p^e ∣ reduce z (i,j) := by
  have pd := (dvd_pow_self p (Nat.ne_of_gt he)).trans div
  obtain ⟨j,_,hj⟩ := (Nat.prime_iff.mp hp).dvd_finsetProd_iff (S:=Finset.univ)
    (fun j : Fin 3 => reduce z (i,j)) |>.mp pd
  refine ⟨j,(hp.pow_dvd_iff_le_factorization (reduced_pos pos _).ne').mpr ?_⟩
  have le := (hp.pow_dvd_iff_le_factorization (row_pos pos i).ne').mp div
  unfold rowProd at le
  rw [Nat.factorization_prod_apply (fun x _ => (reduced_pos pos (i,x)).ne'),
    Finset.sum_eq_single j] at le
  · exact le
  · intro k _ hkj
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hk
    have cp := adjacent_coprime pos (v:=(i,k)) (w:=(i,j)) (show Adj (i,k) (i,j) from
      ⟨fun eq => hkj (congrArg Prod.snd eq),Or.inl rfl⟩)
    exact hp.not_dvd_one ((show Nat.gcd (reduce z (i,k)) (reduce z (i,j))=1 from cp) ▸ Nat.dvd_gcd hk hj)
  · simp

theorem triple_cube_dvd {z : Roots} (pos : ∀ v, 0<z v) (h : Rect z) :
    triple z^3 ∣ commonSum z := by
  have b0 : triple z≠0 := Nat.gcd_ne_zero_left (row_pos pos 0).ne'
  have s0 : commonSum z≠0 := Nat.ne_of_gt (by unfold commonSum; have := pow_pos (pos (0,0)) 3; omega)
  apply (Nat.factorization_prime_le_iff_dvd (pow_ne_zero 3 b0) s0).mp
  intro p hp
  let e := (triple z).factorization p
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  change 3*e≤_
  by_cases he : e=0
  · simp [he]
  have dvd (i : Fin 3) : triple z ∣ rowProd z i := by
    fin_cases i
    · exact Nat.gcd_dvd_left _ _
    · exact (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
    · exact (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)
  have all (i : Fin 3) := row_carrier pos hp (Nat.pos_of_ne_zero he) i
    (((hp.pow_dvd_iff_le_factorization b0).mpr (le_refl e)).trans (dvd i))
  choose f hf using all
  have inj : Function.Injective f := by
    intro i k eq
    by_contra ik
    have cp := adjacent_coprime pos (v:=(i,f i)) (w:=(k,f k))
      (show Adj (i,f i) (k,f k) from ⟨fun q => ik (congrArg Prod.fst q),Or.inr eq⟩)
    have pd (j) := (dvd_pow_self p he).trans (hf j)
    exact hp.not_dvd_one ((show Nat.gcd (reduce z (i,f i)) (reduce z (k,f k))=1 from cp) ▸
      Nat.dvd_gcd (pd i) (pd k))
  apply (hp.pow_dvd_iff_le_factorization s0).mp
  rw [mul_comm, pow_mul,←common_sum h f inj]
  have cube (i) := pow_dvd_pow_of_dvd ((hf i).trans (reduced_dvd z _)) 3
  exact dvd_add (dvd_add (cube 0) (cube 1)) (cube 2)

theorem triple_height {z : Roots} (pos : ∀ v, 0<z v) (h : Rect z) {Z : ℕ}
    (cap : ∀ v, z v≤Z) : triple z^3≤3*Z^3 := by
  have s0 : 0<commonSum z := by unfold commonSum; have := pow_pos (pos (0,0)) 3; omega
  have le := Nat.le_of_dvd s0 (triple_cube_dvd pos h)
  have cube (v : Cell) := Nat.pow_le_pow_left (cap v) 3
  unfold commonSum at le
  have := cube (0,0); have := cube (1,1); have := cube (2,2)
  omega

theorem product_bound {z : Roots} (pos : ∀ v, 0<z v) (h : Rect z) {Z : ℕ}
    (cap : ∀ v, z v≤Z) : mass z^3 ≤ (largest z*second z)^3 * (3*Z^3) := by
  rw [product_layers pos,mul_pow]
  exact Nat.mul_le_mul_left _ (triple_height pos h cap)

#print axioms common_sum
#print axioms product_layers
#print axioms row_carrier
#print axioms triple_cube_dvd
#print axioms triple_height
#print axioms product_bound

end OMA.SemiMagicCubes.WholeSquareCornerDescent
