import WholeSquareSingleLineHeight
import LocalCubeBases
import RationalGapDenominator

/-! Reconstruction from two shifts and the exact part lost in their difference. -/
namespace OMA.SemiMagicCubes.WholeSquareTwoShiftEffectivity

open ResearchClaims PrimitiveRoots WholeSquareRunge WholeSquareSingleLineHeight

private theorem lcm_pairs (s t : ℚ) :
    s.den.lcm t.den = s.den.lcm (t-s).den ∧
    s.den.lcm t.den = t.den.lcm (t-s).den := by
  have delta : (t-s).den ∣ s.den.lcm t.den := by
    rw [Nat.lcm_comm]
    exact Rat.sub_den_dvd_lcm _ _
  have td : t.den ∣ s.den.lcm (t-s).den := by
    have h := Rat.add_den_dvd_lcm s (t-s)
    rwa [show s+(t-s)=t by ring] at h
  have sd : s.den ∣ t.den.lcm (t-s).den := by
    have h := Rat.sub_den_dvd_lcm t (t-s)
    rwa [show t-(t-s)=s by ring] at h
  exact ⟨Nat.dvd_antisymm (Nat.lcm_dvd (Nat.dvd_lcm_left ..) td)
      (Nat.lcm_dvd (Nat.dvd_lcm_left ..) delta),
    Nat.dvd_antisymm (Nat.lcm_dvd sd (Nat.dvd_lcm_left ..))
      (Nat.lcm_dvd (Nat.dvd_lcm_right ..) delta)⟩

/-- Only powers at equal depth in the two denominators can disappear from
the denominator of the difference. Their gcd restores the exact lcm. -/
theorem den_lcm_overlap (s t : ℚ) :
    s.den.lcm t.den = (s.den.gcd t.den).lcm (t-s).den := by
  let A := s.den
  let B := t.den
  let C := (t-s).den
  change A.lcm B = (A.gcd B).lcm C
  have ap : A ≠ 0 := s.den_ne_zero
  have bp : B ≠ 0 := t.den_ne_zero
  have cp : C ≠ 0 := (t-s).den_ne_zero
  have gp : A.gcd B ≠ 0 := (Nat.gcd_pos_of_pos_left B s.den_pos).ne'
  apply Nat.eq_of_factorization_eq (Nat.lcm_ne_zero ap bp) (Nat.lcm_ne_zero gp cp)
  intro p
  have fac (u v : ℕ) (un : u≠0) (vn : v≠0) :
      (u.lcm v).factorization p = max (u.factorization p) (v.factorization p) := by
    rw [Nat.factorization_lcm un vn,Finsupp.sup_apply]
  obtain ⟨h,k⟩ := lcm_pairs s t
  change A.lcm B=A.lcm C at h
  change A.lcm B=B.lcm C at k
  have e := congrArg (fun n : ℕ => n.factorization p) h
  have f := congrArg (fun n : ℕ => n.factorization p) k
  rw [fac A B ap bp,fac A C ap cp] at e
  rw [fac A B ap bp,fac B C bp cp] at f
  rw [fac A B ap bp,fac (A.gcd B) C gp cp,Nat.factorization_gcd ap bp,Finsupp.inf_apply]
  omega

def start (g : Grid ℤ) (d : ℤ) (i : I) := (root g d i 0)^3

/-- The extra shift equation is automatic once the two shifts are lifted. -/
theorem difference_of_shifts {F : Type*} [CommRing F] {a u v : I → F} {s t : F}
    (hu : ∀ j, (u j)^3=(a j)^3+s) (hv : ∀ j, (v j)^3=(a j)^3+t) :
    ∀ j, (v j)^3-(u j)^3=t-s := by
  intro j
  rw [hu,hv]
  ring

theorem grid_difference {g : Grid ℤ} (hg : SortedRootGrid g) (L : Line g) (i k j : I) :
    (root g L.d k j)^3-(root g L.d i j)^3 =
      start g L.d k-start g L.d i := by
  unfold start
  linear_combination cubed_gap hg L k j-cubed_gap hg L i j

private theorem start_den (g : Grid ℤ) (d : ℤ) (i : I) :
    (start g d i).den = (width g d i)^3 :=
  Rat.den_pow ..

theorem scale_cube {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g) (L : Line g) :
    let s := start g L.d (leftCol L.r)
    let t := start g L.d (rightCol L.r)
    L.d^3 = (s.den.lcm t.den : ℤ) ∧
    L.d^3 = ((s.den.gcd t.den).lcm (t-s).den : ℤ) := by
  dsimp only
  have e : L.d^3 = (((start g L.d (leftCol L.r)).den).lcm
      ((start g L.d (rightCol L.r)).den) : ℤ) := by
    rw [start_den,start_den,Nat.pow_lcm_pow,Int.natCast_pow,←scale_eq_lcm hg L prim]
  exact ⟨e,e.trans (congrArg (fun n : ℕ => (n:ℤ))
    (den_lcm_overlap (start g L.d (leftCol L.r)) (start g L.d (rightCol L.r))))⟩

private theorem bound_by_scale_cube {g : Grid ℤ} (hg : SortedRootGrid g) (L : Line g) :
    (g 2 2)^2 < (L.a 2)^3*L.d^3 := by
  have w : (width g L.d 2 : ℤ) ≤ L.d := by
    have d : (width g L.d 2 : ℤ) ∣ L.d := by
      unfold width root
      rw [←Rat.divInt_eq_div]
      exact Rat.den_dvd _ _
    exact Int.le_of_dvd L.pos d
  have pos (j : I) : 0 < L.a j := by
    have h := hg.2.1 L.r j
    rw [L.eq] at h
    exact pos_of_mul_pos_right h L.pos.le
  let K := L.a 2^3-L.a 0^3
  have K_le : K ≤ L.a 2^3 := sub_le_self _ (pow_nonneg (pos 0).le 3)
  have w_le : L.d^2*(width g L.d 2:ℤ) ≤ L.d^3 := by
    simpa only [pow_succ L.d 2] using mul_le_mul_of_nonneg_left w (sq_nonneg L.d)
  have h := height_from_widths hg L
  change _ < K*L.d^2*(width g L.d 2:ℤ) at h
  rw [mul_assoc] at h
  exact h.trans_le (mul_le_mul K_le w_le (by positivity) (pow_nonneg (pos 2).le 3))

theorem height_of_overlap_and_difference {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : Primitive g) (L : Line g) :
    let s := start g L.d (leftCol L.r)
    let t := start g L.d (rightCol L.r)
    (g 2 2)^2 < (L.a 2)^3*((s.den.gcd t.den).lcm (t-s).den : ℤ) := by
  dsimp only
  rw [←(scale_cube hg prim L).2]
  exact bound_by_scale_cube hg L

/-- Uniform in the position of the marked row. The same statement applies
to a column by transposition. -/
theorem height_of_two_start_denominators {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : Primitive g) (L : Line g) {X B : ℕ}
    (xcap : L.a 2 ≤ X)
    (s : (start g L.d (leftCol L.r)).den ≤ B)
    (t : (start g L.d (rightCol L.r)).den ≤ B) :
    g 2 2 < (X:ℤ)^2*B := by
  have ap : 0 < L.a 2 := by
    have h := hg.2.1 L.r 2
    rw [L.eq] at h
    exact pos_of_mul_pos_right h L.pos.le
  have Xp : (1:ℤ)≤X := by omega
  have Bp : 0<B := (start g L.d (leftCol L.r)).den_pos.trans_le s
  have dl : L.d^3 ≤ (B:ℤ)^2 := by
    rw [(scale_cube hg prim L).1]
    have a := (start g L.d (leftCol L.r)).den_pos
    have b := (start g L.d (rightCol L.r)).den_pos
    exact_mod_cast (Nat.le_of_dvd (Nat.mul_pos a b) (Nat.lcm_dvd_mul _ _)).trans
      (show _ ≤ B^2 by simpa [pow_two] using Nat.mul_le_mul s t)
  have small := mul_le_mul (pow_le_pow_left₀ ap.le xcap 3) dl (pow_nonneg L.pos.le 3)
    (pow_nonneg (show (0:ℤ)≤X by positivity) 3)
  have z := (bound_by_scale_cube hg L).trans_le small
  have square : (g 2 2)^2 < ((X:ℤ)^2*B)^2 := by
    have p : (X:ℤ)^3 ≤ (X:ℤ)^4 := pow_le_pow_right₀ Xp (by decide)
    have h := z.trans_le (mul_le_mul_of_nonneg_right p (sq_nonneg (B:ℤ)))
    simpa only [mul_pow,←pow_mul] using h
  by_contra! h
  exact (not_le_of_gt square) (pow_le_pow_left₀ (by positivity : 0≤(X:ℤ)^2*B) h 2)

def Supported (Q d : ℕ) : Prop := ∀ p : ℕ, p.Prime → p∣d → p∣Q

def exponent (X Q : ℕ) : ℕ :=
  let s := Q.primeFactors.card+1
  (18*s)^(10206*s)*Q^243*X^11664

/-- The explicit S-integral denominator consequence of equation (2.4) in
Bérczes–Evertse–Győry, with n=m=3 and K=ℚ. -/
def BEGDenominator : Prop :=
  ∀ (X Q : ℕ) (H K : ℤ) (T Y : ℚ), 3≤X → 0<Q → 0<H → H<K → K≤(X:ℤ)^3 →
    T*(T+(H:ℚ))*(T+(K:ℚ))=Y^3 → Supported Q T.den → Supported Q Y.den →
    T.den ≤ 3^exponent X Q

theorem height_of_fixed_support (BEG : BEGDenominator) {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : Primitive g) (L : Line g) {X Q : ℕ} (X3 : 3≤X) (Qp : 0<Q)
    (xcap : L.a 2 ≤ X) (supp : Supported Q L.d.natAbs) :
    g 2 2 < (X:ℤ)^2*(3:ℤ)^exponent X Q := by
  let H := L.a 1^3-L.a 0^3
  let K := L.a 2^3-L.a 0^3
  have pos : 0<L.a 0 := by
    have p := hg.2.1 L.r 0
    rw [L.eq] at p
    exact pos_of_mul_pos_right p L.pos.le
  have mono {i j : I} (h : i<j) : L.a i<L.a j := by
    have e := hg.2.2.1 L.r h
    rw [L.eq,L.eq] at e
    exact (mul_lt_mul_iff_right₀ L.pos).mp e
  have cb := Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)
  have hp : 0<H := sub_pos.mpr (cb (mono (by decide : (0:I)<1)))
  have hk : H<K := sub_lt_sub_right (cb (mono (by decide : (1:I)<2))) _
  have cp : 0<L.a 2 := pos.trans (mono (by decide))
  have kcap : K≤(X:ℤ)^3 :=
    (sub_le_self _ (pow_nonneg pos.le 3)).trans (pow_le_pow_left₀ cp.le xcap 3)
  have sup_root (i j : I) : Supported Q (root g L.d i j).den := by
    intro p pp d
    apply supp p pp
    apply d.trans
    have h : ((root g L.d i j).den : ℤ) ∣ L.d := by
      unfold root
      rw [←Rat.divInt_eq_div]
      exact Rat.den_dvd _ _
    exact Int.ofNat_dvd_left.mp h
  have bound (i : I) : (start g L.d i).den ≤ 3^exponent X Q := by
    let a := root g L.d i
    let T := start g L.d i
    let Y := a 0*a 1*a 2
    have T0 : T = (a 0)^3 := rfl
    have T1 : T+(H:ℚ)=(a 1)^3 := by
      have h := cubed_gap hg L i 1
      change (a 1)^3-(a 0)^3=(H:ℚ) at h
      rw [T0]
      linear_combination -h
    have T2 : T+(K:ℚ)=(a 2)^3 := by
      have h := cubed_gap hg L i 2
      change (a 2)^3-(a 0)^3=(K:ℚ) at h
      rw [T0]
      linear_combination -h
    have eq : T*(T+(H:ℚ))*(T+(K:ℚ))=Y^3 := by rw [T2,T1,T0]; simp [Y,mul_pow]
    have mulSupport {b c : ℚ} (hb : Supported Q b.den) (hc : Supported Q c.den) :
        Supported Q (b*c).den := by
      intro p pp d
      rcases pp.dvd_mul.mp (d.trans (Rat.mul_den_dvd b c)) with e|e
      · exact hb p pp e
      · exact hc p pp e
    have ts : Supported Q T.den := by
      rw [T0,Rat.den_pow]
      exact fun p pp d => sup_root i 0 p pp (pp.dvd_of_dvd_pow d)
    exact BEG X Q H K T Y X3 Qp hp hk kcap eq ts
      (mulSupport (mulSupport (sup_root i 0) (sup_root i 1)) (sup_root i 2))
  exact_mod_cast (height_of_two_start_denominators hg prim L xcap
    (bound (leftCol L.r)) (bound (rightCol L.r)))

/-- An arbitrary integral shift difference is compatible with two local
translations of any integral line at the same nonintegral norm. -/
theorem local_both_shifts {p : ℕ} [Fact p.Prime] (a : I → ℤ) (δ : ℤ)
    {q : ℚ_[p]} (large : 1<‖q‖) :
    ∃ u v : I → ℚ_[p], ∀ j,
      (u j)^3=(a j : ℚ_[p])^3+q^3 ∧
      (v j)^3=(a j : ℚ_[p])^3+q^3+(δ:ℚ_[p]) ∧
      (v j)^3-(u j)^3=(δ:ℚ_[p]) ∧ ‖u j‖=‖q‖ ∧ ‖v j‖=‖q‖ := by
  have roots (n : ℤ) : ∃ z : ℚ_[p], z^3=q^3+(n:ℚ_[p]) ∧ ‖z‖=‖q‖ := by
    obtain ⟨z,h⟩ := LocalCubeBases.translate_nonintegral_cube large (n:ℤ_[p])
    have e : z^3=q^3+(n:ℚ_[p]) := by simpa only [PadicInt.coe_intCast] using h
    have small : ‖(n:ℚ_[p])‖ ≤ 1 := by
      rw [←PadicInt.coe_intCast,←PadicInt.norm_def]
      exact PadicInt.norm_le_one _
    have big : 1<‖q^3‖ := by rw [norm_pow]; exact one_lt_pow₀ large (by decide)
    have top := Padic.nonarchimedean (q^3) (n:ℚ_[p])
    have low := Padic.nonarchimedean (q^3+(n:ℚ_[p])) (-(n:ℚ_[p]))
    rw [add_neg_cancel_right,norm_neg] at low
    have normeq : ‖q^3+(n:ℚ_[p])‖ = ‖q^3‖ := by
      apply le_antisymm (top.trans (max_le le_rfl (small.trans big.le)))
      by_contra! h
      exact (not_lt_of_ge low) (max_lt h (small.trans_lt big))
    have same := (congrArg norm e).trans normeq
    rw [norm_pow,norm_pow] at same
    exact ⟨z,e,(Odd.strictMono_pow (R:=ℝ) (by decide : Odd 3)).injective same⟩
  choose u hu using fun j => roots ((a j)^3)
  choose v hv using fun j => roots ((a j)^3+δ)
  refine ⟨u,v,?_⟩
  intro j
  have ueq := (hu j).1
  have veq := (hv j).1
  push_cast at ueq veq
  exact ⟨by linear_combination ueq,by linear_combination veq,
    by linear_combination veq-ueq,(hu j).2,(hv j).2⟩

/-- Clearing a rational table with a marked primitive integral line
recovers a primitive physical table with that very line. -/
theorem reconstruct_marked {r : Grid ℚ} (hr : SortedRootGrid r)
    (i : I) (a : I → ℤ) (mark : ∀ j, r i j=(a j:ℚ))
    (ap : Int.gcd (a 0) (Int.gcd (a 1) (a 2) : ℤ)=1) :
    ∃ (g : Grid ℤ) (L : Line g), SortedRootGrid g ∧ Primitive g ∧
      L.r=i ∧ L.a=a ∧ ∀ k j, root g L.d k j=r k j := by
  obtain ⟨D,Dp,h⟩ := RationalGapDenominator.exists_commonDen r
  choose b bq using h
  have Dq : 0<(D:ℚ) := by exact_mod_cast Dp
  have bg : SortedRootGrid b := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro u v k j e
      have hh := congrArg (fun z : ℤ => (z:ℚ)) e
      rw [←bq,←bq] at hh
      exact hr.1 (mul_left_cancel₀ Dq.ne' hh)
    · intro k j
      have h : (0:ℚ)<(b k j:ℚ) := by rw [←bq]; exact mul_pos Dq (hr.2.1 k j)
      exact_mod_cast h
    · intro k j l jl
      have h : (b k j:ℚ)<(b k l:ℚ) := by
        rw [←bq,←bq]
        exact mul_lt_mul_of_pos_left (hr.2.2.1 k jl) Dq
      exact_mod_cast h
    · intro j k l kl
      have h : (b k j:ℚ)<(b l j:ℚ) := by
        rw [←bq,←bq]
        exact mul_lt_mul_of_pos_left (hr.2.2.2.1 j kl) Dq
      exact_mod_cast h
    · intro k j
      apply Int.cast_injective (α:=ℚ)
      push_cast
      simp only [←bq,mul_pow,←mul_add,hr.2.2.2.2]
  obtain ⟨e,g,ep,gg,pg,scale⟩ := primitive_factor bg
  have roweq (j : I) : b i j=(D:ℤ)*a j := by
    apply Int.cast_injective (α:=ℚ)
    push_cast
    rw [←bq,mark]
  have dv (j : I) : e∣(D:ℤ)*a j := ⟨g i j,(roweq j).symm.trans (scale i j)⟩
  have gcd_dvd {x y : ℤ} (hx : e∣(D:ℤ)*x) (hy : e∣(D:ℤ)*y) :
      e∣(D:ℤ)*(Int.gcd x y:ℤ) := by
    rw [Int.gcd_eq_gcd_ab,mul_add,←mul_assoc,←mul_assoc]
    exact dvd_add (hx.mul_right _) (hy.mul_right _)
  have de : e∣(D:ℤ) := by
    simpa only [ap,Nat.cast_one,mul_one] using gcd_dvd (dv 0) (gcd_dvd (dv 1) (dv 2))
  obtain ⟨d,hd⟩ := de
  have dp : 0<d := pos_of_mul_pos_right (hd ▸ (by exact_mod_cast Dp : (0:ℤ)<D)) ep.le
  have rel (k j : I) : (g k j:ℚ)=(d:ℚ)*r k j := by
    have h := bq k j
    have hq : (D:ℚ)=(e:ℚ)*(d:ℚ) := by exact_mod_cast hd
    rw [scale k j,hq] at h
    push_cast at h
    apply mul_left_cancel₀ (show (e:ℚ)≠0 by exact_mod_cast ep.ne')
    simpa only [mul_assoc] using h.symm
  have eq (j : I) : g i j=d*a j := by
    apply Int.cast_injective (α:=ℚ)
    push_cast
    rw [rel,mark]
  let L : Line g := ⟨i,d,a,dp,eq⟩
  refine ⟨g,L,gg,pg,rfl,rfl,?_⟩
  intro k j
  change (g k j:ℚ)/(d:ℚ)=r k j
  rw [rel,mul_comm, mul_div_cancel_right₀ _ (show (d:ℚ)≠0 by exact_mod_cast dp.ne')]

#print axioms den_lcm_overlap
#print axioms difference_of_shifts
#print axioms grid_difference
#print axioms scale_cube
#print axioms height_of_overlap_and_difference
#print axioms height_of_two_start_denominators
#print axioms height_of_fixed_support
#print axioms local_both_shifts
#print axioms reconstruct_marked
end OMA.SemiMagicCubes.WholeSquareTwoShiftEffectivity
