import WholeSquareCanonicalPrimitive

/-! Effective recovery of the primitive grid from four bounded rational
axial roots. No effectiveness conjecture is used in this implication. -/
namespace OMA.SemiMagicCubes.WholeSquareCanonicalAxialCutoff

open ResearchClaims WholeSquarePrimitiveFiniteness WholeSquareCanonicalPrimitive

def axes (g : Grid ℤ) : Fin 4 → ℤ := ![g 0 1,g 0 2,g 1 0,g 2 0]

theorem clear_axes {g : Grid ℤ} (hg : g ∈ candidates) {D : ℤ}
    (rows : ∀ j, g 0 0∣D*g 0 j) (cols : ∀ i, g 0 0∣D*g i 0) : g 0 0∣D := by
  apply primitive_cancel hg.2 hg.1.2.1 (hg.1.2.1 0 0)
  intro i j
  apply (Int.pow_dvd_pow_iff (show (3:ℕ)≠0 by decide)).mp
  have eq : (D*g i j)^3=(D*g i 0)^3+(D*g 0 j)^3-(D*g 0 0)^3 := by
    linear_combination D^3*(hg.1.2.2.2.2 i j)
  rw [eq]
  exact dvd_sub (dvd_add (pow_dvd_pow_of_dvd (cols i) _) (pow_dvd_pow_of_dvd (rows j) _))
    (pow_dvd_pow_of_dvd (rows 0) _)

theorem effective_four_axes {g : Grid ℤ} (hg : g ∈ candidates) {B : ℤ}
    (n d : Fin 4 → ℤ) (num : ∀ k, 0<n k ∧ n k≤B) (den : ∀ k, 0<d k ∧ d k≤B)
    (frac : ∀ k, d k*(axes g k)=n k*g 0 0) : (g 2 2)^3<2*B^12 := by
  let D := ∏ k, d k
  let rem (k : Fin 4) := ∏ i ∈ Finset.univ.erase k, d i
  have parts (k) : rem k*d k=D := Finset.prod_erase_mul _ _ (Finset.mem_univ k)
  have dp : 0<D := Finset.prod_pos fun k _ => (den k).1
  have bp := (num 0).1.trans_le (num 0).2
  have rp (k) : 0<rem k := Finset.prod_pos fun i _ => (den i).1
  have budget (k) : rem k≤B^3 := by
    calc rem k ≤ ∏ _i ∈ (Finset.univ.erase k), B :=
           Finset.prod_le_prod (fun i _ => (den i).1.le) (fun i _ => (den i).2)
         _ = _ := by simp
  have mult (k) : D*axes g k=(rem k*n k)*g 0 0 := by
    rw [←parts k,mul_assoc,frac,←mul_assoc]
  have dvd (k) : g 0 0∣D*axes g k := by
    exact ⟨rem k*n k,(mult k).trans (mul_comm _ _)⟩
  have aa : g 0 0∣D*g 0 0 := dvd_mul_left _ _
  have bound : g 0 0≤D := Int.le_of_dvd dp (clear_axes hg
    (by intro j; fin_cases j; exact aa; exact dvd 0; exact dvd 1)
    (by intro i; fin_cases i; exact aa; exact dvd 2; exact dvd 3))
  have small (k) (axp : 0<axes g k) : axes g k≤B^4 := by
    have ns : rem k*n k≤B^3*B := mul_le_mul (budget k) (num k).2 (num k).1.le (pow_nonneg bp.le _)
    have bound' := (mul_le_mul_of_nonneg_right bound axp.le).trans (mult k).le
    have mid : axes g k≤rem k*n k := (mul_le_mul_iff_right₀ (hg.1.2.1 0 0)).mp (by
      simpa only [mul_comm (rem k*n k) (g 0 0)] using bound')
    exact mid.trans (by simpa only [pow_succ B 3] using ns)
  have mono := Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)
  have h := mono.monotone (small 1 (hg.1.2.1 0 2))
  have v := mono.monotone (small 3 (hg.1.2.1 2 0))
  change (g 0 2)^3≤(B^4)^3 at h
  change (g 2 0)^3≤(B^4)^3 at v
  nlinarith only [h,v,hg.1.2.2.2.2 2 2,pow_pos (hg.1.2.1 0 0) 3]

#print axioms clear_axes
#print axioms effective_four_axes
end OMA.SemiMagicCubes.WholeSquareCanonicalAxialCutoff
