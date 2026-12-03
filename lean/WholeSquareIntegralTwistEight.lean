import WholeSquareIntegralTwistContent
import WholeSquareEightGapContentPell

/-! The requested exponent eleven already fails with exactly one cube
condition omitted, even using every available affine coordinate. -/
namespace OMA.SemiMagicCubes.WholeSquareIntegralTwistEight

open ResearchClaims WholeSquareBiaxialDescent WholeSquareEightGapContent WholeSquareIntegralTwistContent
open ThreeRationalTranslates

/-- Zero stands for the unmarked coordinate and contributes denominator one. -/
def roots (y : Fin 8 → ℤ) : Grid ℤ :=
  ![![y 0,y 1,y 6],![y 2,y 3,y 7],![y 4,y 5,0]]

def data {y : Fin 8 → ℤ} (hc : Compatible y) (hp : Primitive y) : Data (values y) (roots y) where
  rect i k j l := by simp only [values]; ring
  corner := (2,2)
  marked i j ne := by rw [values_eq hc]; fin_cases i <;> fin_cases j <;> first | rfl | simp at ne
  last := .inl rfl
  primitive p pr dv := by
    apply hp p pr
    intro i
    fin_cases i
    · exact dv 0 0
    · exact dv 0 1
    · exact dv 1 0
    · exact dv 1 1
    · exact dv 2 0
    · exact dv 2 1
    · exact dv 0 2
    · exact dv 1 2

def gapIndex : Axis → Fin 6 := Sum.elim ![3,4,5] ![0,1,2]

theorem signed_abs (y : Fin 8 → ℤ) (s : Axis) :
    (signed (values y) s).natAbs=(gaps y (gapIndex s)).natAbs := by
  cases s with
  | inl r =>
    fin_cases r
    · change ((y 2^3+y 0^3-y 0^3)-(y 0^3+y 0^3-y 0^3)).natAbs=(y 2^3-y 0^3).natAbs
      rw [show ((y 2^3+y 0^3-y 0^3)-(y 0^3+y 0^3-y 0^3))=(y 2^3-y 0^3) by ring]
    · change ((y 4^3+y 0^3-y 0^3)-(y 0^3+y 0^3-y 0^3)).natAbs=(y 0^3-y 4^3).natAbs
      rw [show ((y 4^3+y 0^3-y 0^3)-(y 0^3+y 0^3-y 0^3))=-(y 0^3-y 4^3) by ring]; exact Int.natAbs_neg _
    · change ((y 4^3+y 0^3-y 0^3)-(y 2^3+y 0^3-y 0^3)).natAbs=(y 2^3-y 4^3).natAbs
      rw [show ((y 4^3+y 0^3-y 0^3)-(y 2^3+y 0^3-y 0^3))=-(y 2^3-y 4^3) by ring]; exact Int.natAbs_neg _
  | inr r =>
    fin_cases r
    · change ((y 0^3+y 1^3-y 0^3)-(y 0^3+y 0^3-y 0^3)).natAbs=(y 1^3-y 0^3).natAbs
      rw [show ((y 0^3+y 1^3-y 0^3)-(y 0^3+y 0^3-y 0^3))=(y 1^3-y 0^3) by ring]
    · change ((y 0^3+y 6^3-y 0^3)-(y 0^3+y 0^3-y 0^3)).natAbs=(y 6^3-y 0^3).natAbs
      rw [show ((y 0^3+y 6^3-y 0^3)-(y 0^3+y 0^3-y 0^3))=(y 6^3-y 0^3) by ring]
    · change ((y 0^3+y 6^3-y 0^3)-(y 0^3+y 1^3-y 0^3)).natAbs=(y 6^3-y 1^3).natAbs
      rw [show ((y 0^3+y 6^3-y 0^3)-(y 0^3+y 1^3-y 0^3))=(y 6^3-y 1^3) by ring]

private theorem decompose (n : ℕ) (np : 0<n) :
    ∃ d m : ℕ, 0<d ∧ 0 < m ∧ CubeFree d ∧ n=d*m^3 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases free : CubeFree n
    · exact ⟨n,1,np,by decide,free,by simp⟩
    unfold CubeFree at free
    push Not at free
    obtain ⟨e,he,k,eq⟩ := free
    have kp : 0<k := Nat.pos_of_mul_pos_left (eq ▸ np)
    have lt : k<n := by rw [eq]; simpa using Nat.mul_lt_mul_of_pos_right (one_lt_pow₀ he (by decide : 3≠0)) kp
    obtain ⟨d,m,dp,mp,df,dm⟩ := ih k lt kp
    exact ⟨d,e*m,dp,Nat.mul_pos (by omega) mp,df,by rw [eq,dm]; ring⟩

theorem models_exist {V : Grid ℤ} (nz : ∀ s, signed V s≠0) : Nonempty (Model V) := by
  choose d m dp mp df e using fun s => decompose (signed V s).natAbs (Int.natAbs_pos.mpr (nz s))
  exact ⟨⟨d,m,mp,dp,df,e⟩⟩

/-- Explicit comparison with the largest of the eight roots in the periodic
Pell family, uniformly over all six cube-free representatives. -/
theorem no_eight_cell_cap (K : ℕ) : ∃ y : Fin 8 → ℤ,
    Compatible y ∧ Primitive y ∧ (∀ i, 0<y i) ∧ (∀ i j, 0<values y i j) ∧
    (values y).Injective2 ∧ gapGcd y=1 ∧ (∀ i, y i≤y 7) ∧
    Nonempty (Model (values y)) ∧ ∀ M : Model (values y),
      K*(y 7).natAbs^11 < (∏ s, M.d s)*(∏ s, jointDen (roots y) s (M.m s))^4 := by
  let L : ℕ := 64^6*K
  obtain ⟨y,hc,hp,pos,vals,dist,big,one,least,quad,_⟩ := periodic_family ((L:ℤ)^3)
  have gs (j) := (big j).2
  obtain ⟨rect,eq1,eq2⟩ := hc
  have g0 := gs 0
  have g1 := gs 1
  have g2 := gs 2
  have g3 := gs 3
  have g4 := gs 4
  change 0<y 1^3-y 0^3 at g0
  change 0<y 6^3-y 0^3 at g1
  change 0<y 6^3-y 1^3 at g2
  change 0<y 2^3-y 0^3 at g3
  change 0<y 0^3-y 4^3 at g4
  have maxroot (i) : y i≤y 7 := by
    apply (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).le_iff_le.mp
    fin_cases i
    · change y 0^3 ≤ y 7^3; linarith only [rect,eq1,eq2,g0,g1,g2,g3,g4]
    · change y 1^3 ≤ y 7^3; linarith only [rect,eq1,eq2,g0,g1,g2,g3,g4]
    · change y 2^3 ≤ y 7^3; linarith only [rect,eq1,eq2,g0,g1,g2,g3,g4]
    · change y 3^3 ≤ y 7^3; linarith only [rect,eq1,eq2,g0,g1,g2,g3,g4]
    · change y 4^3 ≤ y 7^3; linarith only [rect,eq1,eq2,g0,g1,g2,g3,g4]
    · change y 5^3 ≤ y 7^3; linarith only [rect,eq1,eq2,g0,g1,g2,g3,g4]
    · change y 6^3 ≤ y 7^3; linarith only [rect,eq1,eq2,g0,g1,g2,g3,g4]
    · change y 7^3 ≤ y 7^3; exact le_rfl
  have zbig : (L:ℤ)<y 7 := by
    apply (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).lt_iff_lt.mp
    have h := (big 3).1
    change (L:ℤ)^3<y 2^3-y 0^3 at h
    linarith only [eq2,h,pow_pos (pos 6) 3]
  let Z := (y 7).natAbs
  have zval : (Z:ℤ)=y 7 := Int.natAbs_of_nonneg (pos 7).le
  have zpos : 0<Z := by exact_mod_cast zval.symm ▸ pos 7
  have lz : L<Z := by exact_mod_cast zval.symm ▸ zbig
  have each (s) : Z^2 ≤ 64*(signed (values y) s).natAbs := by
    rw [signed_abs]
    have bigs := least (gapIndex s)
    exact_mod_cast (show (Z:ℤ)^2 ≤ 64*((gaps y (gapIndex s)).natAbs:ℤ) by
      rw [zval,Int.natAbs_of_nonneg (gs _).le]; nlinarith only [quad,bigs,sq_nonneg (y 7)])
  have tot := Finset.prod_le_prod' (s:=Finset.univ) (f:=fun _ : Axis => Z^2) (fun s _ => each s)
  have card : Fintype.card Axis=6 := by decide
  have prod : Z^12 ≤ 64^6*∏ s, (signed (values y) s).natAbs := by
    simpa [Finset.prod_mul_distrib,card,←pow_mul] using tot
  have nz (s) : signed (values y) s≠0 := by
    apply Int.natAbs_ne_zero.mp
    rw [signed_abs]; exact Int.natAbs_ne_zero.mpr (gs _).ne'
  refine ⟨y,⟨rect,eq1,eq2⟩,hp,pos,vals,dist,one,maxroot,models_exist nz,?_⟩
  intro M
  obtain ⟨k,hk,eq⟩ := exact_product (data ⟨rect,eq1,eq2⟩ hp) M
  have kp (s) : 0<k s := Nat.pos_of_mul_pos_left
    (hk s ▸ Nat.pos_of_dvd_of_pos (jointDen_dvd _ _ _) (M.mp s))
  have raw : K*Z^11 < ∏ s, (signed (values y) s).natAbs := by
    apply Nat.lt_of_mul_lt_mul_left (a:=64^6)
    calc 64^6*(K*Z^11) = L*Z^11 := by dsimp [L]; ring
         _ < Z*Z^11 := Nat.mul_lt_mul_of_pos_right lz (pow_pos zpos _)
         _ = Z^12 := by ring
         _ ≤ _ := prod
  rw [eq]
  exact raw.trans_le (Nat.le_mul_of_pos_right _ (Finset.prod_pos fun i _ => kp i))

#print axioms data
#print axioms signed_abs
#print axioms models_exist
#print axioms no_eight_cell_cap

end OMA.SemiMagicCubes.WholeSquareIntegralTwistEight
