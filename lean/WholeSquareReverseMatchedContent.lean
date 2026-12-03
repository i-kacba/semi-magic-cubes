import WholeSquareReverseRowHeight

/-! Common factors of the quadratic for a primitive cube line. -/
namespace OMA.SemiMagicCubes.WholeSquareReverseMatchedContent
open WholeSquareReverseRowHeight

def matched (K L m n : ℤ) : ℤ :=
  (Int.gcd K n : ℤ)*(Int.gcd L m : ℤ)*(Int.gcd (K-L) (n-m) : ℤ)

private theorem dvd_zgcd {d u v : ℤ} (hu : d ∣ u) (hv : d ∣ v) : d ∣ (Int.gcd u v : ℤ) := by
  rw [Int.gcd_eq_gcd_ab]
  exact dvd_add (hu.mul_right _) (hv.mul_right _)

private theorem pairwise_product {m n x y z v : ℤ} (cop : IsCoprime m n)
    (xn : x ∣ n) (ym : y ∣ m) (zl : z ∣ n-m)
    (hx : x ∣ v) (hy : y ∣ v) (hz : z ∣ v) : x*y*z ∣ v := by
  obtain ⟨a,b,e⟩ := (show IsCoprime m n from cop)
  have nL : IsCoprime n (n-m) := ⟨a+b,-a,by linear_combination e⟩
  have mL : IsCoprime m (n-m) := ⟨a+b,b,by linear_combination e⟩
  have xy := (cop.symm.of_isCoprime_of_dvd_left xn).of_isCoprime_of_dvd_right ym
  have xz := (nL.of_isCoprime_of_dvd_left xn).of_isCoprime_of_dvd_right zl
  have yz := (mL.of_isCoprime_of_dvd_left ym).of_isCoprime_of_dvd_right zl
  exact (xz.mul_left yz).mul_dvd (xy.mul_dvd hx hy) hz

private theorem controls {K L m n d : ℤ} (cKL : IsCoprime K L) (cmn : IsCoprime m n)
    (ha : d ∣ K*m-L*n) (hd : d ∣ K*m*(n-m)) : d ∣ matched K L m n := by
  let a := K*m-L*n
  let l := n-m
  have qK : (Int.gcd a K : ℤ) ∣ (Int.gcd K n : ℤ) := by
    have dk := Int.gcd_dvd_right a K
    have da := Int.gcd_dvd_left a K
    have dl : (Int.gcd a K : ℤ) ∣ L*n := by
      rw [show L*n=K*m-a by dsimp [a]; ring]
      exact dvd_sub (dk.mul_right m) da
    exact dvd_zgcd dk ((cKL.of_isCoprime_of_dvd_left dk).dvd_of_dvd_mul_left dl)
  have qm : (Int.gcd a m : ℤ) ∣ (Int.gcd L m : ℤ) := by
    have dm := Int.gcd_dvd_right a m
    have da := Int.gcd_dvd_left a m
    have dl : (Int.gcd a m : ℤ) ∣ L*n := by
      rw [show L*n=K*m-a by dsimp [a]; ring]
      exact dvd_sub (dm.mul_left K) da
    exact dvd_zgcd ((cmn.of_isCoprime_of_dvd_left dm).dvd_of_dvd_mul_right dl) dm
  have ql : (Int.gcd a l : ℤ) ∣ (Int.gcd (K-L) l : ℤ) := by
    have dl := Int.gcd_dvd_right a l
    have da := Int.gcd_dvd_left a l
    have dv : (Int.gcd a l : ℤ) ∣ (K-L)*n := by
      rw [show (K-L)*n=a+K*l by dsimp [a,l]; ring]
      exact dvd_add da (dl.mul_left K)
    obtain ⟨u,v,e⟩ := cmn
    have cn : IsCoprime l n := ⟨-u,v+u,by dsimp [l]; linear_combination e⟩
    exact dvd_zgcd ((cn.of_isCoprime_of_dvd_left dl).dvd_of_dvd_mul_right dv) dl
  have split (p q : ℤ) : (Int.gcd a (p*q) : ℤ) ∣ (Int.gcd a p : ℤ)*(Int.gcd a q : ℤ) :=
    gcd_mul_dvd_mul_gcd a p q
  exact (dvd_zgcd ha hd).trans ((split (K*m) l).trans
    ((mul_dvd_mul (split K m) (dvd_refl _)).trans (mul_dvd_mul (mul_dvd_mul qK qm) ql)))

/-- The coefficient content is a multiple of the product of the three
matched gcds and divides three times that product. -/
theorem matched_content {K L m n : ℤ} (ck : IsCoprime K L) (cm : IsCoprime m n) :
    matched K L m n ∣ coefficientContent K L m n ∧
    coefficientContent K L m n ∣ 3*matched K L m n := by
  let a := K*m-L*n
  let l := n-m
  let b := (K-L)*n^2-K*l^2
  let E := endpointFactor K L m n
  let P := matched K L m n
  have pa : P ∣ a := by
    apply pairwise_product cm (Int.gcd_dvd_right K n) (Int.gcd_dvd_right L m)
      (Int.gcd_dvd_right (K-L) (n-m))
    · exact dvd_sub ((Int.gcd_dvd_left K n).mul_right m) ((Int.gcd_dvd_right K n).mul_left L)
    · exact dvd_sub ((Int.gcd_dvd_right L m).mul_left K) ((Int.gcd_dvd_left L m).mul_right n)
    · rw [show a=(K-L)*n-K*(n-m) by dsimp [a]; ring]
      exact dvd_sub ((Int.gcd_dvd_left (K-L) (n-m)).mul_right n)
        ((Int.gcd_dvd_right (K-L) (n-m)).mul_left K)
  have pk : P ∣ K*m*l := mul_dvd_mul (mul_dvd_mul (Int.gcd_dvd_left K n) (Int.gcd_dvd_right L m))
    (Int.gcd_dvd_right (K-L) (n-m))
  have pb : P ∣ b := by
    rw [show b=a*n+K*m*l by dsimp [a,b,l]; ring]
    exact dvd_add (pa.mul_right n) pk
  have pe : P ∣ E := by
    rw [show E=b*n+K*m*l*l by dsimp [b,l,E,endpointFactor]; ring]
    exact dvd_add (pb.mul_right n) (pk.mul_right l)
  refine ⟨dvd_zgcd (dvd_zgcd (pa.mul_left 3) (pb.mul_left 3)) pe,?_⟩
  let D : ℤ := Int.gcd a b
  have da := Int.gcd_dvd_left a b
  have db := Int.gcd_dvd_right a b
  have dg : D ∣ K*m*l := by
    rw [show K*m*l=b-a*n by dsimp [a,b,l]; ring]
    exact dvd_sub db (da.mul_right n)
  have dp := controls ck cm da dg
  have bound : coefficientContent K L m n ∣ (Int.gcd (3*a) (3*b) : ℤ) := Int.gcd_dvd_left _ _
  have actual : (Int.gcd (3*a) (3*b) : ℤ) = 3*D := by
    simp [Int.gcd, Int.natAbs_mul, Nat.gcd_mul_left, D]
  rw [actual] at bound
  exact bound.trans (mul_dvd_mul (dvd_refl 3) dp)

/-- The factor removed from a genuine primitive line can grow quadratically
in its ordinary denominator, with both input ratios in lowest terms. -/
theorem growing_line (u : ℕ) :
    let n : ℤ := 7*(u:ℤ)+2
    let K := (n+1)^3-1
    IsCoprime K 7 ∧ IsCoprime (1:ℤ) n ∧
      K*((2:ℤ)^3-1)=7*((n+1)^3-1) ∧
      coefficientContent K 7 1 n=3*n*(n-1) := by
  let n : ℤ := 7*(u:ℤ)+2
  let K := (n+1)^3-1
  have n2 : 2 ≤ n := by dsimp [n]; omega
  have ck : IsCoprime K 7 := ⟨3,-(147*(u:ℤ)^3+189*(u:ℤ)^2+81*(u:ℤ)+11),
    by dsimp [K,n]; ring⟩
  have cm : IsCoprime (1:ℤ) n := ⟨1,0,by ring⟩
  refine ⟨ck,cm,by dsimp [K]; ring,?_⟩
  have full : 3*n*(n-1) ∣ coefficientContent K 7 1 n := by
    apply dvd_zgcd
    · apply dvd_zgcd
      · exact ⟨n+4,by dsimp [leading,K]; ring⟩
      · exact ⟨2*n^2+7*n+3,by dsimp [middle,K]; ring⟩
    · exact ⟨(n+1)*(n^2+2*n-1),by dsimp [endpointFactor,K]; ring⟩
  have g : matched K 7 1 n ∣ n*(n-1) := by
    simpa [matched] using mul_dvd_mul (Int.gcd_dvd_right K n)
      (Int.gcd_dvd_right (K-7) (n-1))
  have top := (matched_content ck cm).2.trans (mul_dvd_mul (dvd_refl 3) g)
  rw [←mul_assoc] at top
  have bpos : 0 < 3*n*(n-1) := mul_pos (by omega) (by omega)
  have ep : 0 < endpointFactor K 7 1 n := by
    have e : endpointFactor K 7 1 n=3*n*(n-1)*(n+1)*(n^2+2*n-1) := by dsimp [endpointFactor,K]; ring
    rw [e]; exact mul_pos (mul_pos bpos (by omega)) (by nlinarith only [n2,sq_nonneg n])
  have gp : 0 < coefficientContent K 7 1 n := by
    unfold coefficientContent
    exact_mod_cast Nat.gcd_pos_of_pos_right _ (Int.natAbs_pos.mpr ep.ne')
  exact le_antisymm (Int.le_of_dvd bpos top) (Int.le_of_dvd gp full)

#print axioms growing_line
#print axioms matched_content
end OMA.SemiMagicCubes.WholeSquareReverseMatchedContent
