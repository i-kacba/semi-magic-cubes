import WholeSquareCornerDescentProduct

/-! The two opposite-pair residuals sharing each omitted cell. -/
namespace OMA.SemiMagicCubes.WholeSquareCornerDescent

def pairs (z : Roots) (w : Cell) :=
  Nat.gcd (reduce z (w.1+1,w.2+1)) (reduce z (w.1+2,w.2+2)) *
  Nat.gcd (reduce z (w.1+1,w.2+2)) (reduce z (w.1+2,w.2+1))

private theorem complements {z : Roots} (h : Rect z) (i j : Fin 3) :
    commonSum z-z (i,j)^3=z (i+1,j+1)^3+z (i+2,j+2)^3 ∧
    commonSum z-z (i,j)^3=z (i+1,j+2)^3+z (i+2,j+1)^3 := by
  let f (k : Fin 3) := k-i+j
  have shift : ∀ i j : Fin 3, Function.Injective (fun k : Fin 3 => k-i+j) ∧
      i-i+j=j ∧ (i+1)-i+j=j+1 ∧ (i+2)-i+j=j+2 := by unfold Function.Injective; decide
  obtain ⟨inj,a,b,c⟩ := shift i j
  have rot (F : Fin 3 → ℕ) (k : Fin 3) : F k+F (k+1)+F (k+2)=F 0+F 1+F 2 := by
    fin_cases k
    · change F 0+F 1+F 2=F 0+F 1+F 2; rfl
    · change F 1+F 2+F 0=F 0+F 1+F 2; omega
    · change F 2+F 0+F 1=F 0+F 1+F 2; omega
  have e := (rot (fun k => z (k,f k)^3) i).trans (common_sum h f inj)
  dsimp only [f] at e
  rw [a,b,c] at e
  have box := h (i+1) (i+2) (j+1) (j+2)
  omega

/-- Each complementary sum simultaneously receives two coprime gcd cubes. -/
theorem corner_pairs_dvd {z : Roots} (pos : ∀ v, 0<z v) (h : Rect z) (w : Cell) :
    pairs z w^3 ∣ commonSum z-z w^3 := by
  obtain ⟨i,j⟩ := w
  have div (a b : Cell) : (Nat.gcd (reduce z a) (reduce z b))^3 ∣ z a^3+z b^3 := dvd_add
    (pow_dvd_pow_of_dvd ((Nat.gcd_dvd_left _ _).trans (reduced_dvd z a)) 3)
    (pow_dvd_pow_of_dvd ((Nat.gcd_dvd_right _ _).trans (reduced_dvd z b)) 3)
  have diff : ∀ j : Fin 3, j+1≠j+2 := by decide
  have ax : Adj (i+1,j+1) (i+1,j+2) := ⟨fun q => diff j (congrArg Prod.snd q),Or.inl rfl⟩
  have cp := ((adjacent_coprime pos ax).coprime_dvd_left
    (Nat.gcd_dvd_left _ (reduce z (i+2,j+2)))).coprime_dvd_right
    (Nat.gcd_dvd_left _ (reduce z (i+2,j+1)))
  obtain ⟨a,b⟩ := complements h i j
  unfold pairs; rw [mul_pow]
  exact (cp.pow 3 3).mul_dvd_of_dvd_of_dvd (a ▸ div _ _) (b ▸ div _ _)

/-- The eighteen opposite-pair gcds, jointly, for the single nine-root grid. -/
theorem all_pairs_dvd {z : Roots} (pos : ∀ v, 0<z v) (h : Rect z) :
    (∏ w, pairs z w)^3 ∣ ∏ w, (commonSum z-z w^3) := by
  rw [←Finset.prod_pow]
  exact Finset.prod_dvd_prod_of_dvd _ _ fun w _ => corner_pairs_dvd pos h w

private theorem row_gcd_dvd {z : Roots} (pos : ∀ v, 0<z v) (i : Fin 3) :
    Nat.gcd (rowProd z (i+1)) (rowProd z (i+2)) ∣ ∏ j : Fin 3, pairs z (i,j) := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p k hp pk
  rcases Nat.eq_zero_or_pos k with rfl|k0
  · simp
  obtain ⟨a,ha⟩ := row_carrier pos hp k0 (i+1) (pk.trans (Nat.gcd_dvd_left _ _))
  obtain ⟨b,hb⟩ := row_carrier pos hp k0 (i+2) (pk.trans (Nat.gcd_dvd_right _ _))
  have ne : a≠b := by
    rintro rfl
    have rows : ∀ i : Fin 3, i+1≠i+2 := by decide
    have adj : Adj (i+1,a) (i+2,a) := ⟨fun e => rows i (congrArg Prod.fst e),Or.inr rfl⟩
    have cp := adjacent_coprime pos adj
    have d := dvd_pow_self p k0.ne'
    exact hp.not_dvd_one ((show Nat.gcd (reduce z (i+1,a)) (reduce z (i+2,a))=1 from cp) ▸
      Nat.dvd_gcd (d.trans ha) (d.trans hb))
  have cover : ∀ a b : Fin 3, a≠b → ∃ j : Fin 3, (a=j+1 ∧ b=j+2) ∨ (a=j+2 ∧ b=j+1) := by decide
  obtain ⟨j,h⟩ := cover a b ne
  apply Dvd.dvd.trans _ (Finset.dvd_prod_of_mem (fun j => pairs z (i,j)) (Finset.mem_univ j))
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact dvd_mul_of_dvd_left (Nat.dvd_gcd ha hb) _
  · exact dvd_mul_of_dvd_right (Nat.dvd_gcd ha hb) _

/-- All three row-pair gcds together equal the middle layer times the square
of the three-row overlap. -/
theorem row_pair_layers {z : Roots} (pos : ∀ v, 0<z v) :
    (∏ i : Fin 3, Nat.gcd (rowProd z (i+1)) (rowProd z (i+2)))=second z*triple z^2 := by
  let r := rowProd z
  have pn (i) : r i≠0 := (Finset.prod_pos fun _ _ => reduced_pos pos _).ne'
  have gn (i j) := Nat.gcd_ne_zero_left (n:=r j) (pn i)
  have bn := Nat.gcd_ne_zero_left (n:=Nat.gcd (r 1) (r 2)) (pn 0)
  have mn := Nat.lcm_ne_zero (gn 0 1) (Nat.lcm_ne_zero (gn 0 2) (gn 1 2))
  rw [Fin.prod_univ_three,mul_assoc]
  change Nat.gcd (r 1) (r 2)*(Nat.gcd (r 2) (r 0)*Nat.gcd (r 0) (r 1))=_
  rw [Nat.gcd_comm (r 2) (r 0)]
  apply Nat.factorization_inj (mul_ne_zero (gn 1 2) (mul_ne_zero (gn 0 2) (gn 0 1)))
    (mul_ne_zero mn (pow_ne_zero 2 bn))
  ext p
  rw [Nat.factorization_mul (gn 1 2) (mul_ne_zero (gn 0 2) (gn 0 1)),
    Nat.factorization_mul (gn 0 2) (gn 0 1),Nat.factorization_mul mn (pow_ne_zero 2 bn),
    Nat.factorization_pow,Nat.factorization_lcm (gn 0 1) (Nat.lcm_ne_zero (gn 0 2) (gn 1 2)),
    Nat.factorization_lcm (gn 0 2) (gn 1 2),Nat.factorization_gcd (pn 0) (gn 1 2),
    Nat.factorization_gcd (pn 0) (pn 1),Nat.factorization_gcd (pn 0) (pn 2),
    Nat.factorization_gcd (pn 1) (pn 2)]
  let a := (r 0).factorization p
  let b := (r 1).factorization p
  let c := (r 2).factorization p
  change min b c+(min a c+min a b)=max (min a b) (max (min a c) (min b c))+2*min a (min b c)
  omega

theorem overlap_cube_dvd {z : Roots} (pos : ∀ v, 0<z v) (h : Rect z) :
    (second z*triple z^2)^3 ∣ ∏ w, (commonSum z-z w^3) := by
  have all : second z*triple z^2 ∣ ∏ w, pairs z w := by
    rw [←row_pair_layers pos,Fintype.prod_prod_type]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ => row_gcd_dvd pos i
  exact (pow_dvd_pow_of_dvd all 3).trans (all_pairs_dvd pos h)

#print axioms row_pair_layers
#print axioms overlap_cube_dvd
#print axioms corner_pairs_dvd
#print axioms all_pairs_dvd

end OMA.SemiMagicCubes.WholeSquareCornerDescent
