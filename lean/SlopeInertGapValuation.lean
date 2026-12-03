import SlopeQuarticLocalClasses
import EdgeProductGluing

/-! Exact inert-prime valuations for root-step ratios and cube-gap ratios.
The gap numerator, denominator and their difference may all have bad reduction. -/

namespace OMA.SemiMagicCubes.SlopeInertGapValuation

open RowSlopeSquare SlopeQuarticLocalClasses

variable {p : ℕ} [hp : Fact p.Prime]

def normStep (t : ℚ) := 3*t^2+3*t+1
def gap (x d : ℚ) := (x+d)^3-x^3

private theorem normStep_ne (t : ℚ) : normStep t≠0 := by
  dsimp [normStep]
  nlinarith only [sq_nonneg (2*t+1)]

/-- The order of 3t²+3t+1 is determined exactly by the reduced denominator of t. -/
theorem normStep_val (hi : p%3=2) (t : ℚ) :
    padicValRat p (normStep t)=2*min (padicValRat p t) 0 := by
  let A := t.num
  let B : ℤ := t.den
  let S := 3*A^2+3*A*B+B^2
  have bn : (B:ℚ)≠0 := by dsimp [B]; exact_mod_cast t.den_ne_zero
  have nd : ¬(p:ℤ) ∣ S := by
    intro hd
    have z := (ZMod.intCast_zmod_eq_zero_iff_dvd S p).mpr hd
    push_cast [S] at z
    have e : ((A:ZMod p)+B)^2+((A:ZMod p)+B)*A+(A:ZMod p)^2=0 := by
      linear_combination z
    obtain ⟨sum,az⟩ := EdgeGluing.inert_quadratic_residue hi e
    rw [az,zero_add] at sum
    exact (rat_primitive p t).elim (fun h => h az) (fun h => h sum)
  have sn : S≠0 := fun h => nd (h ▸ dvd_zero _)
  have rat : (A:ℚ)/(B:ℚ)=t := by simpa [A,B] using t.num_div_den
  have idn : normStep t=(S:ℚ)/(B:ℚ)^2 := by
    rw [←rat]
    unfold normStep
    push_cast [S]
    field_simp [bn]
  rw [idn,padicValRat.div (by exact_mod_cast sn) (pow_ne_zero _ bn),padicValRat.of_int,
    padicValInt.eq_zero_of_not_dvd nd,Nat.cast_zero,padicValRat.pow,padicValRat.of_int]
  change 0-(2:ℕ)*(padicValInt p B:ℤ)=2*min ((padicValInt p A:ℤ)-padicValInt p B) 0
  rcases rat_primitive p t with hu|hu
  · have az := padicValInt.eq_zero_of_not_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd A p).not.mp hu)
    rw [az]
    omega
  · have bz := padicValInt.eq_zero_of_not_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd B p).not.mp hu)
    rw [bz]
    omega

/-- For nonzero x,d, cubing changes the order of the step d by twice the smaller
of the orders of the base and of d. Both signs of the step are allowed. -/
theorem gap_val (hi : p%3=2) {x d : ℚ} (xn : x≠0) (dn : d≠0) :
    padicValRat p (gap x d)=padicValRat p d+2*min (padicValRat p x) (padicValRat p d) := by
  have eq : gap x d=d^3*normStep (x/d) := by unfold gap normStep; field_simp [dn]; ring
  rw [eq,padicValRat.mul (pow_ne_zero _ dn) (normStep_ne _),padicValRat.pow,normStep_val hi,
    padicValRat.div xn dn]
  omega

private theorem gap_ne {x d : ℚ} (hn : d≠0) : gap x d≠0 := by
  intro z
  have same := (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).injective (sub_eq_zero.mp z)
  exact hn (by linarith only [same])

/-- For an oriented pair of steps, the same base valuation controls both gaps. -/
theorem gap_ratio (hi : p%3=2) {x s t : ℚ} (xn : x≠0) (sn : s≠0) (tn : t≠0) :
    let a := padicValRat p (s/t)
    let b := padicValRat p (x/t)
    padicValRat p (gap x s/gap x t)=a+2*(min b a-min b 0) := by
  dsimp only
  rw [padicValRat.div (gap_ne sn) (gap_ne tn),gap_val hi xn sn,gap_val hi xn tn,
    padicValRat.div sn tn,padicValRat.div xn tn]
  omega

/-- For the normalized root slope q and gap ratio H/K, the order keeps its sign, has
the same parity and grows in magnitude by a factor between one and three. -/
def CompatibleOrders (a b : ℤ) : Prop :=
  (0≤a → a≤b ∧ b≤3*a) ∧ (a≤0 → 3*a≤b ∧ b≤a) ∧ Even (b-a)

private theorem spec (a b : ℤ) : CompatibleOrders a (a+2*(min b a-min b 0)) := by
  refine ⟨fun _ => ⟨by omega,by omega⟩,fun _ => ⟨by omega,by omega⟩,?_⟩
  exact ⟨min b a-min b 0,by ring⟩

theorem row_orders (hi : p%3=2) {H K q : ℚ} (qp : 0 < q) (q1 : q < 1)
    (row : HasRow H K q 1) :
    CompatibleOrders (padicValRat p q) (padicValRat p (H/K)) ∧
    CompatibleOrders (padicValRat p (1-q)) (padicValRat p ((K-H)/K)) := by
  obtain ⟨x,d,hx,hd,hs,ht⟩ := row
  rw [one_mul] at ht
  have rg {z s t : ℚ} (hz : z≠0) (hs : s≠0) (ht : t≠0) :
      CompatibleOrders (padicValRat p (s/t)) (padicValRat p (gap z s/gap z t)) := by
    rw [gap_ratio hi hz hs ht]
    exact spec _ _
  have g : gap x (q*d)=H := by unfold gap; linarith only [hs]
  have k : gap x d=K := by unfold gap; linarith only [ht]
  have a := rg hx.ne' (mul_ne_zero qp.ne' hd.ne') hd.ne'
  rw [g,k,mul_div_cancel_right₀ _ hd.ne'] at a
  refine ⟨a,?_⟩
  have pos := sub_pos.mpr q1
  have b := rg (add_pos hx hd).ne' (neg_ne_zero.mpr (mul_ne_zero pos.ne' hd.ne')) (neg_ne_zero.mpr hd.ne')
  have e : gap (x+d) (-((1-q)*d))=H-K := by
    unfold gap
    rw [show x+d+-((1-q)*d)=x+q*d by ring]
    linarith only [hs,ht]
  have f : gap (x+d) (-d)=-K := by unfold gap; rw [add_neg_cancel_right]; linarith only [ht]
  rw [e,f,neg_div_neg_eq,mul_div_cancel_right₀ _ hd.ne',show (H-K)/(-K)=(K-H)/K by ring] at b
  exact b

#print axioms normStep_val
#print axioms gap_val
#print axioms gap_ratio
#print axioms row_orders

end OMA.SemiMagicCubes.SlopeInertGapValuation
