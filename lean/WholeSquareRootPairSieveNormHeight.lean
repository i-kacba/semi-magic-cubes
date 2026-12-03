import WholeSquareRootPairSieveSmooth
import WholeSquareArchimedeanCap

/-! Three common norm divisors on one axis constrain the primitive height. -/
namespace OMA.SemiMagicCubes.WholeSquareRootPairSieve

open ResearchClaims PrimitiveRoots WholeSquareSplitPhase WholeSquareArchimedeanCap
open MixedGapObstruction (quad)

private theorem norm_factor {g : Grid ℤ} (hg : SortedRootGrid g) (r j : Fin 3) :
    SixGaps.gap g r = verticalStep g r j * rowNorm g r j := by
  unfold SixGaps.gap verticalStep rowNorm quad
  linear_combination -(AxialSearch.rectangle hg (indexPair r).1 (indexPair r).2 0 j)

private theorem step_pos {g : Grid ℤ} (hg : SortedRootGrid g) (r j : Fin 3) :
    0 < verticalStep g r j :=
  sub_pos.mpr (hg.2.2.2.1 j (by fin_cases r <;> decide))

private theorem normalize {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    {a b : Fin 3 → ℤ} (steps : Steps (SixGaps.transpose g) 1 a b)
    {Q : ℤ} (qp : 0 < Q) (ha : ∀ j, a 0+b 0 ∣ Q*a j)
    (hb : ∀ j, a 0+b 0 ∣ Q*b j) : 16*g 2 2 < Q^5 := by
  let T := a 0+b 0
  have tp : 0<T := by
    have h := hg.2.2.2.1 0 (show (0:Fin 3)<2 by decide)
    have h₀ := (steps 0).1
    have h₁ := (steps 0).2
    change g 1 0 = g 0 0+1*a 0 at h₀
    change g 2 0 = g 1 0+1*b 0 at h₁
    dsimp [T]
    linarith only [h,h₀,h₁]
  let e : ℤ := Int.gcd T Q
  have et : e∣T := Int.gcd_dvd_left T Q
  have eq : e∣Q := Int.gcd_dvd_right T Q
  have ep : 0<e := by
    change (0 : ℤ)<(Int.gcd T Q : ℤ)
    exact_mod_cast Int.gcd_pos_of_ne_zero_left Q tp.ne'
  obtain ⟨d,hd⟩ := et
  have dp : 0<d := pos_of_mul_pos_right (hd ▸ tp) ep.le
  have cancel {x : ℤ} (hx : T∣Q*x) : d∣x := by
    have h : T∣e*x := by
      change T∣(Int.gcd T Q : ℤ)*x
      rw [Int.gcd_eq_gcd_ab,add_mul,mul_assoc,mul_assoc]
      exact dvd_add (dvd_mul_right _ _) (by simpa only [mul_left_comm Q] using hx.mul_left (T.gcdB Q))
    obtain ⟨u,hu⟩ := h
    rw [hd,mul_assoc] at hu
    exact ⟨u,mul_left_cancel₀ ep.ne' hu⟩
  let u (j : Fin 3) := a j / d
  let v (j : Fin 3) := b j / d
  have ua (j : Fin 3) : d*u j=a j := by
    simpa only [u,mul_comm] using Int.ediv_mul_cancel (cancel (ha j))
  have vb (j : Fin 3) : d*v j=b j := by
    simpa only [v,mul_comm] using Int.ediv_mul_cancel (cancel (hb j))
  have S : Steps (SixGaps.transpose g) d u v := fun j => by simpa [ua,vb] using steps j
  have uv : u 0+v 0=e := by
    apply mul_left_cancel₀ dp.ne'
    rw [mul_add,ua,vb,mul_comm d e]
    exact hd
  have primT : Primitive (SixGaps.transpose g) := fun p hp h => prim p hp (fun i j => h j i)
  have bound := WholeSquareArchimedeanCap.height (AxialSearch.transpose_grid hg) primT dp S
  rw [uv] at bound
  exact bound.trans_le (pow_le_pow_left₀ ep.le (Int.le_of_dvd qp eq) 5)

/-- The two small adjacent norm tables and the outer table admit a common
step normalization. The outer step sum controls the primitive height. -/
theorem norm_quotient_height {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    {B M : Fin 3 → ℤ} (Bp : ∀ r, 0<B r)
    (dv : ∀ r j, ∃ n : ℤ, 0<n ∧ n≤M r ∧ rowNorm g r j = B r*n) :
    16*g 2 2 < ((M 0)^2*(M 2)^2*M 1)^5 := by
  choose n hn using dv
  have np (r j : Fin 3) : 0<n r j := (hn r j).1
  have nb (r j : Fin 3) : n r j≤M r := (hn r j).2.1
  have mp (r : Fin 3) : 0<M r := (np r 0).trans_le (nb r 0)
  let a := verticalStep g 0
  let b := verticalStep g 2
  let c := verticalStep g 1
  let x := n 0
  let y := n 2
  let z := n 1
  let T := c 0
  have sum (j : Fin 3) : c j=a j+b j := by
    change g 2 j-g 0 j = (g 1 j-g 0 j)+(g 2 j-g 1 j)
    ring
  have steps : Steps (SixGaps.transpose g) 1 a b := fun j => by
    change g 1 j=g 0 j+1*(g 1 j-g 0 j) ∧ g 2 j=g 1 j+1*(g 2 j-g 1 j)
    constructor <;> ring
  have same (r j : Fin 3) : verticalStep g r j*n r j=verticalStep g r 0*n r 0 := by
    have eq (k : Fin 3) : B r*(verticalStep g r k*n r k) = SixGaps.gap g r := by
      rw [norm_factor hg r k,(hn r k).2.2]
      ring
    exact mul_left_cancel₀ (Bp r).ne' ((eq j).trans (eq 0).symm)
  have ax (j : Fin 3) : a j*x j=a 0*x 0 := same 0 j
  have by' (j : Fin 3) : b j*y j=b 0*y 0 := same 2 j
  have cz : (a 1+b 1)*z 1=T*z 0 := (sum 1) ▸ same 1 1
  let L := y 0*x 1-x 0*y 1
  let E := y 0*z 1-z 0*y 1
  let F := z 0*x 1-x 0*z 1
  have positiveCross := cross_pos (AxialSearch.transpose_grid hg) steps (show (0:Fin 3)<1 by decide)
  have lp : 0<L := by
    apply pos_of_mul_pos_left (b := a 0*b 0) _ (mul_pos (step_pos hg 0 0) (step_pos hg 2 0)).le
    have h : L*(a 0*b 0) = cross a b 0 1*(x 1*y 1) := by
      dsimp [L,cross]
      linear_combination (-a 0*x 1)*by' 1 + (b 0*y 1)*ax 1
    rw [h]
    exact mul_pos positiveCross (mul_pos (np 0 1) (np 2 1))
  let S := L*z 1
  have r₀ : S*a 0=E*x 1*T := by
    have t : T=a 0+b 0 := sum 0
    dsimp [S,L,E]
    rw [t] at cz ⊢
    linear_combination -(x 1*y 1)*cz + (y 1*z 1)*ax 1 + (x 1*z 1)*by' 1
  have s₀ : S*b 0=F*y 1*T := by
    have t : T=a 0+b 0 := sum 0
    dsimp [S,L,F]
    rw [t] at cz ⊢
    linear_combination (x 1*y 1)*cz - (y 1*z 1)*ax 1 - (x 1*z 1)*by' 1
  have r₁ : S*a 1=E*x 0*T := by
    apply mul_left_cancel₀ (np 0 1).ne'
    change x 1*(S*a 1)=x 1*(E*x 0*T)
    linear_combination S*ax 1+x 0*r₀
  have s₁ : S*b 1=F*y 0*T := by
    apply mul_left_cancel₀ (np 2 1).ne'
    change y 1*(S*b 1)=y 1*(F*y 0*T)
    linear_combination S*by' 1+y 0*s₀
  let Q := S*x 2*y 2
  have qp : 0<Q := mul_pos (mul_pos (mul_pos lp (np 1 1)) (np 0 2)) (np 2 2)
  have t : T=a 0+b 0 := sum 0
  have qA (j : Fin 3) : a 0+b 0∣Q*a j := by
    rw [← t]
    fin_cases j
    · refine ⟨E*x 1*x 2*y 2,?_⟩
      dsimp [Q]
      linear_combination (x 2*y 2)*r₀
    · refine ⟨E*x 0*x 2*y 2,?_⟩
      dsimp [Q]
      linear_combination (x 2*y 2)*r₁
    · refine ⟨E*x 1*x 0*y 2,?_⟩
      dsimp [Q]
      linear_combination (S*y 2)*ax 2 + (x 0*y 2)*r₀
  have qB (j : Fin 3) : a 0+b 0∣Q*b j := by
    rw [← t]
    fin_cases j
    · refine ⟨F*y 1*x 2*y 2,?_⟩
      dsimp [Q]
      linear_combination (x 2*y 2)*s₀
    · refine ⟨F*y 0*x 2*y 2,?_⟩
      dsimp [Q]
      linear_combination (x 2*y 2)*s₁
    · refine ⟨F*y 1*y 0*x 2,?_⟩
      dsimp [Q]
      linear_combination (S*x 2)*by' 2 + (y 0*x 2)*s₀
  have lcap : L≤M 2*M 0 := by
    have upper := mul_le_mul (nb 2 0) (nb 0 1) (np 0 1).le (mp 2).le
    have lower := mul_pos (np 0 0) (np 2 1)
    change y 0*x 1≤M 2*M 0 at upper
    change 0<x 0*y 1 at lower
    dsimp [L]
    linarith only [upper,lower]
  have cap : Q≤(M 0)^2*(M 2)^2*M 1 := calc
    Q ≤ ((M 2*M 0)*M 1)*M 0*M 2 := by
      change ((L*z 1)*x 2)*y 2 ≤ _
      have e₁ := mul_le_mul lcap (nb 1 1) (np 1 1).le (mul_pos (mp 2) (mp 0)).le
      have e₂ := mul_le_mul e₁ (nb 0 2) (np 0 2).le (mul_pos (mul_pos (mp 2) (mp 0)) (mp 1)).le
      exact mul_le_mul e₂ (nb 2 2) (np 2 2).le (mul_pos (mul_pos (mul_pos (mp 2) (mp 0)) (mp 1)) (mp 0)).le
    _ = _ := by ring
  exact (normalize hg prim steps qp qA qB).trans_le (pow_le_pow_left₀ qp.le cap 5)

#print axioms norm_quotient_height

end OMA.SemiMagicCubes.WholeSquareRootPairSieve
