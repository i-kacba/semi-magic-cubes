import WholeSquareXiaoHeight
import WholeSquareRationalHesseDescent

/-! The exact part of the Hesse denominator left after transversal gcd removal. -/
namespace OMA.SemiMagicCubes.WholeSquareXiaoHesseDenominator
open ResearchClaims WholeSquareXiaoMatching WholeSquareXiaoHeight
open scoped BigOperators

theorem trace_congruence {P x y z w A B C D L u v : ℤ}
    (hc : P+z+w=L) (hx : x+A+C=L) (hy : y+B+D=L)
    (hP : u*v∣P) (uL : u∣L) (ux : u∣x) (uy : u∣y) (vw : v∣w) :
    u*v∣P*x*y+z*A*B+w*C*D-L*A*B := by
  have d : u∣C*D-A*B := by
    have e : C*D-A*B=(L-x)*D-A*(L-y) := by linear_combination D*hx-A*hy
    rw [e]
    exact dvd_sub (dvd_mul_of_dvd_left (dvd_sub uL ux) _) (dvd_mul_of_dvd_right (dvd_sub uL uy) _)
  have e : P*x*y+z*A*B+w*C*D-L*A*B=P*(x*y-A*B)+w*(C*D-A*B) := by
    linear_combination A*B*hc
  rw [e]
  exact dvd_add (dvd_mul_of_dvd_left hP _) (by rw [mul_comm w]; exact mul_dvd_mul d vw)

theorem equal_margins_trace {A B C D E F G H J L : ℤ}
    (r₁ : A+B+C=L) (r₂ : D+E+F=L) (r₃ : G+H+J=L)
    (c₁ : A+D+G=L) (c₂ : B+E+H=L) :
    A*B*C+D*E*F+G*H*J=A*D*G+B*E*H+C*F*J := by
  rw [show C=L-A-B by omega,show F=L-D-E by omega,show G=L-A-D by omega,
    show H=L-B-E by omega,show J=A+B+D+E-L by omega]
  ring

namespace Data
variable (X : WholeSquareXiaoHeight.Data)

def trace : ℕ := (∑ i, (line X.root i)^3).toNat
def residueProduct : ℕ := (total X.r).toNat

private theorem trace_pos : 0<∑ i, (line X.root i)^3 := by
  exact Finset.sum_pos (fun i _ => pow_pos (Finset.prod_pos fun j _ => X.root_pos i j) _) Finset.univ_nonempty

private theorem trace_cast : (trace X:ℤ)=∑ i, (line X.root i)^3 :=
  Int.toNat_of_nonneg (trace_pos X).le

private theorem trace_pos_nat : 0<trace X := by
  exact_mod_cast (show (0:ℤ)<trace X by rw [trace_cast]; exact trace_pos X)

private theorem trace_cols : (trace X:ℤ)=∑ j, (column X.root j)^3 := by
  rw [trace_cast]
  simp only [line,column,Fin.sum_univ_three,Fin.prod_univ_three,mul_pow]
  apply equal_margins_trace
  · simpa only [Fin.sum_univ_three] using X.rows 0
  · simpa only [Fin.sum_univ_three] using X.rows 1
  · simpa only [Fin.sum_univ_three] using X.rows 2
  · simpa only [Fin.sum_univ_three] using X.cols 0
  · simpa only [Fin.sum_univ_three] using X.cols 1

private theorem cycle_sum (f : I → ℤ) (i : I) :
    f i+f (i+1)+f (i+2)=∑ j, f j := by
  rw [Fin.sum_univ_three]
  fin_cases i
  · rfl
  · change f 1+f 2+f 0=f 0+f 1+f 2; ring
  · change f 2+f 0+f 1=f 0+f 1+f 2; ring

private theorem trace_expanded (i : I) :
    (trace X:ℤ)=(line X.root i)^3+(line X.root (i+1))^3+(line X.root (i+2))^3 := by
  rw [trace_cast]
  exact (cycle_sum (fun k => (line X.root k)^3) i).symm

private theorem cube_line (i j : I) :
    (line X.root i)^3=(X.root i j)^3*(X.root i (j+1))^3*(X.root i (j+2))^3 := by
  unfold line
  rw [Fin.prod_univ_three]
  fin_cases j
  · change (X.root i 0*X.root i 1*X.root i 2)^3=(X.root i 0)^3*(X.root i 1)^3*(X.root i 2)^3; ring
  · change (X.root i 0*X.root i 1*X.root i 2)^3=(X.root i 1)^3*(X.root i 2)^3*(X.root i 0)^3; ring
  · change (X.root i 0*X.root i 1*X.root i 2)^3=(X.root i 2)^3*(X.root i 0)^3*(X.root i 1)^3; ring

private theorem left_cube_dvd {p : ℕ} {i : I} (h : p∣(X.u i)^3) (j : I) :
    (p:ℤ)∣(X.root i j)^3 := by
  rw [X.factor,mul_pow,mul_pow]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by exact_mod_cast h) _) _

private theorem right_cube_dvd {p : ℕ} {j : I} (h : p∣(X.v j)^3) (i : I) :
    (p:ℤ)∣(X.root i j)^3 := by
  rw [X.factor,mul_pow,mul_pow]
  exact dvd_mul_of_dvd_right (by exact_mod_cast h) _

private theorem left_trace_dvd (i : I) : (X.u i)^3∣trace X := by
  apply Int.natCast_dvd_natCast.mp
  rw [trace_cols]
  exact Finset.dvd_sum fun j _ => by
    unfold column
    rw [←Finset.prod_pow]
    exact (left_cube_dvd X (dvd_refl ((X.u i)^3)) j).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))

private theorem right_trace_dvd (j : I) : (X.v j)^3∣trace X := by
  apply Int.natCast_dvd_natCast.mp
  rw [trace_cast]
  exact Finset.dvd_sum fun i _ => by
    unfold line
    rw [←Finset.prod_pow]
    exact (right_cube_dvd X (dvd_refl ((X.v j)^3)) i).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))

private theorem single_order (f : I → ℕ) (fp : ∀ i, 0<f i) (p : ℕ)
    (unique : ∀ {i j}, p∣f i → p∣f j → i=j) :
    ∃ i, (∏ j, f j).factorization p=(f i).factorization p := by
  rw [Nat.factorization_prod_apply (fun i _ => (fp i).ne')]
  by_cases occ : ∃ i, p∣f i
  · obtain ⟨i,hi⟩ := occ
    refine ⟨i,Finset.sum_eq_single i (fun j _ ne => ?_) (by simp)⟩
    exact Nat.factorization_eq_zero_of_not_dvd (fun h => ne (unique h hi))
  · refine ⟨0,?_⟩
    have all (i : I) := Nat.factorization_eq_zero_of_not_dvd (fun h => occ ⟨i,h⟩)
    simp only [all,Finset.sum_const_zero]

private theorem split_depth {p : ℕ} (hp : p.Prime) {i j : I}
    (di : p∣X.u i) (dj : p∣X.v j) {m n k : ℕ}
    (hu : p^(3*m)∣(X.u i)^3) (hv : p^(3*n)∣(X.v j)^3) (hk : k≤3*(m+n)) :
    p^k∣trace X ↔ p^k∣X.S := by
  let A := (X.root (i+1) (j+1))^3
  let B := (X.root (i+1) (j+2))^3
  have punit {f : I} (hn : f≠j) : ¬ (p:ℤ)∣X.root (i+1) f :=
    X.complementary_unit hp di dj (by fin_cases i <;> decide) hn
  have unit : ¬ (p:ℤ)∣A*B := by
    intro h
    rcases (Nat.prime_iff_prime_int.mp hp).dvd_mul.mp h with h|h
    · exact punit (by fin_cases j <;> decide) ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow h)
    · exact punit (by fin_cases j <;> decide) ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow h)
  have modulus : (p:ℤ)^(3*m)*(p:ℤ)^(3*n)∣(trace X:ℤ)-(X.S:ℤ)*A*B := by
    rw [trace_expanded X i,cube_line X i j,cube_line X (i+1) j,cube_line X (i+2) j]
    apply trace_congruence
    · exact (cycle_sum (fun k => (X.root k j)^3) i).trans (X.cols j)
    · exact (cycle_sum (fun k => (X.root k (j+1))^3) i).trans (X.cols (j+1))
    · exact (cycle_sum (fun k => (X.root k (j+2))^3) i).trans (X.cols (j+2))
    · rw [X.factor,mul_pow,mul_pow]
      have h₁ : (p:ℤ)^(3*m) ∣ (X.u i:ℤ)^3 := by exact_mod_cast hu
      have h₂ : (p:ℤ)^(3*n) ∣ (X.v j:ℤ)^3 := by exact_mod_cast hv
      exact mul_dvd_mul (dvd_mul_of_dvd_left h₁ _) h₂
    · exact_mod_cast hu.trans (X.scale_dvd_left i)
    · exact left_cube_dvd X hu _
    · exact left_cube_dvd X hu _
    · exact right_cube_dvd X hv _
  have h : (p:ℤ)^k∣(trace X:ℤ)-(X.S:ℤ)*(A*B) := by
    rw [←mul_assoc]
    rw [←pow_add] at modulus
    exact (pow_dvd_pow _ (by omega : k≤3*m+3*n)).trans modulus
  have co : IsCoprime ((p:ℤ)^k) (A*B) := by
    have prime := Nat.prime_iff_prime_int.mp hp
    exact ((prime.coprime_iff_not_dvd).mpr unit).pow_left
  rw [←Int.natCast_dvd_natCast,←Int.natCast_dvd_natCast]
  push_cast
  constructor
  · intro ht
    exact co.dvd_of_dvd_mul_right (by simpa only [sub_sub_cancel] using dvd_sub ht h)
  · intro hs
    simpa only [sub_add_cancel] using dvd_add h (dvd_mul_of_dvd_left hs (A*B))

private theorem P_pos : 0<X.P :=
  mul_pos (Finset.prod_pos fun i _ => X.up i) (Finset.prod_pos fun j _ => X.vp j)

/-- The Hesse trace and the ordinary common sum lose exactly the same part
of the cubed product of removed row and column factors. -/
theorem exact_truncated_gcd : (X.P^3).gcd (trace X)=(X.P^3).gcd X.S := by
  have pn : X.P^3≠0 := pow_ne_zero _ (P_pos X).ne'
  have tn := (trace_pos_nat X).ne'
  apply Nat.eq_of_factorization_eq (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero pn)).ne'
    (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero pn)).ne'
  intro p
  simp only [Nat.factorization_gcd pn tn,Nat.factorization_gcd pn X.sp.ne',Finsupp.inf_apply]
  by_cases hp : p.Prime
  · obtain ⟨i,hi⟩ := single_order X.u X.up p (fun di dj => X.unique_left hp di dj)
    obtain ⟨j,hj⟩ := single_order X.v X.vp p (fun di dj => X.unique_right hp di dj)
    let m := (X.u i).factorization p
    let n := (X.v j).factorization p
    have eq : (X.P^3).factorization p=3*(m+n) := by
      simp only [WholeSquareXiaoHeight.Data.P,Nat.factorization_pow,Nat.factorization_mul
        (Finset.prod_pos fun i _ => X.up i).ne' (Finset.prod_pos fun j _ => X.vp j).ne',
        Finsupp.smul_apply,Finsupp.add_apply,smul_eq_mul,hi,hj,m,n]
    have um : p^(3*m)∣(X.u i)^3 :=
      (hp.pow_dvd_iff_le_factorization (pow_ne_zero _ (X.up i).ne')).mpr
        (by simp [Nat.factorization_pow,m])
    have vn : p^(3*n)∣(X.v j)^3 :=
      (hp.pow_dvd_iff_le_factorization (pow_ne_zero _ (X.vp j).ne')).mpr
        (by simp [Nat.factorization_pow,n])
    by_cases hm : m=0
    · rw [eq,hm,zero_add]
      exact (min_eq_left ((hp.pow_dvd_iff_le_factorization tn).mp (vn.trans (right_trace_dvd X j)))).trans
        (min_eq_left ((hp.pow_dvd_iff_le_factorization X.sp.ne').mp (vn.trans (X.scale_dvd_right j)))).symm
    by_cases hn : n=0
    · rw [eq,hn,add_zero]
      exact (min_eq_left ((hp.pow_dvd_iff_le_factorization tn).mp (um.trans (left_trace_dvd X i)))).trans
        (min_eq_left ((hp.pow_dvd_iff_le_factorization X.sp.ne').mp (um.trans (X.scale_dvd_left i)))).symm
    have ui : p∣X.u i := by
      have hm1 : 1≤(X.u i).factorization p := Nat.pos_of_ne_zero hm
      simpa only [pow_one] using (hp.pow_dvd_iff_le_factorization (X.up i).ne').mpr hm1
    have vj : p∣X.v j := by
      have hn1 : 1≤(X.v j).factorization p := Nat.pos_of_ne_zero hn
      simpa only [pow_one] using (hp.pow_dvd_iff_le_factorization (X.vp j).ne').mpr hn1
    rw [eq]
    apply le_antisymm
    · apply le_min (min_le_left _ _)
      exact (hp.pow_dvd_iff_le_factorization X.sp.ne').mp
        ((split_depth X hp ui vj um vn (min_le_left _ _)).mp
          ((hp.pow_dvd_iff_le_factorization tn).mpr (min_le_right _ _)))
    · apply le_min (min_le_left _ _)
      exact (hp.pow_dvd_iff_le_factorization tn).mp
        ((split_depth X hp ui vj um vn (min_le_left _ _)).mpr
          ((hp.pow_dvd_iff_le_factorization X.sp.ne').mpr (min_le_right _ _)))
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

end Data

theorem exact_excess {A B S L : ℕ} (ap : A≠0) (bp : B≠0) (sp : S≠0) (lp : L≠0)
    (h : A.gcd S=A.gcd L) :
    let b := A*B/((A*B).gcd S)
    b/(b.gcd B)=A/(A.gcd L) := by
  dsimp
  let b := A*B/((A*B).gcd S)
  have bn : b≠0 := by
    have e : b*((A*B).gcd S)=A*B := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
    intro z
    rw [z,zero_mul] at e
    exact (mul_ne_zero ap bp) e.symm
  have gn := Nat.gcd_pos_of_pos_left L (Nat.pos_of_ne_zero ap)
  have qp : A/(A.gcd L)≠0 := by
    have e := Nat.div_mul_cancel (Nat.gcd_dvd_left A L)
    intro z
    rw [z,zero_mul] at e
    exact ap e.symm
  have hp : b/b.gcd B≠0 := by
    have e := Nat.div_mul_cancel (Nat.gcd_dvd_left b B)
    intro z
    rw [z,zero_mul] at e
    exact bn e.symm
  apply Nat.eq_of_factorization_eq hp qp
  intro p
  have g : min (A.factorization p) (S.factorization p)=min (A.factorization p) (L.factorization p) := by
    have e := congrArg (fun w : ℕ => w.factorization p) h
    simpa only [Nat.factorization_gcd ap sp,Nat.factorization_gcd ap lp,Finsupp.inf_apply] using e
  have v : b.factorization p=A.factorization p+B.factorization p-
      min (A.factorization p+B.factorization p) (S.factorization p) := by
    simp only [b,Nat.factorization_div (Nat.gcd_dvd_left _ _),
      Nat.factorization_gcd (mul_ne_zero ap bp) sp,Nat.factorization_mul ap bp,
      Finsupp.tsub_apply,Finsupp.inf_apply,Finsupp.add_apply]
  change (b/b.gcd B).factorization p=(A/(A.gcd L)).factorization p
  simp only [Nat.factorization_div (Nat.gcd_dvd_left _ _),Nat.factorization_gcd bn bp,
    Nat.factorization_gcd ap lp,Finsupp.tsub_apply,Finsupp.inf_apply,v]
  omega

theorem charged_denominator {A B S L K : ℕ} (ap : A≠0) (bp : B≠0) (sp : S≠0)
    (lp : L≠0) (kp : K≠0) (h : A.gcd S=A.gcd L) (charge : A∣L*K) :
    A*B/((A*B).gcd S) ∣ B*K := by
  let b := A*B/((A*B).gcd S)
  have bn : b≠0 := by
    have e : b*((A*B).gcd S)=A*B := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
    intro z
    rw [z,zero_mul] at e
    exact (mul_ne_zero ap bp) e.symm
  apply (Nat.factorization_le_iff_dvd bn (mul_ne_zero bp kp)).mp
  intro p
  have g : min (A.factorization p) (S.factorization p)=min (A.factorization p) (L.factorization p) := by
    have e := congrArg (fun w : ℕ => w.factorization p) h
    simpa only [Nat.factorization_gcd ap sp,Nat.factorization_gcd ap lp,Finsupp.inf_apply] using e
  have c := (Nat.factorization_le_iff_dvd ap (mul_ne_zero lp kp)).mpr charge p
  simp only [Nat.factorization_mul lp kp,Finsupp.add_apply] at c
  change b.factorization p ≤ (B*K).factorization p
  simp only [b,Nat.factorization_div (Nat.gcd_dvd_left _ _),
      Nat.factorization_gcd (mul_ne_zero ap bp) sp,Nat.factorization_mul ap bp,
      Nat.factorization_mul bp kp,Finsupp.tsub_apply,Finsupp.inf_apply,Finsupp.add_apply]
  omega

namespace Data
variable (X : WholeSquareXiaoHeight.Data)

def hesseDen : ℕ := ((trace X:ℚ)/(X.P^3*residueProduct X:ℕ)).den

private theorem residue_cast : (residueProduct X:ℤ)=total X.r := by
  exact Int.toNat_of_nonneg (Finset.prod_pos (fun i _ => Finset.prod_pos fun j _ => X.rpos i j)).le

private theorem residue_pos : 0<residueProduct X := by
  exact_mod_cast (show (0:ℤ)<residueProduct X by
    rw [residue_cast]; exact Finset.prod_pos (fun i _ => Finset.prod_pos fun j _ => X.rpos i j))

theorem hesseDen_eq : hesseDen X = (X.P^3*residueProduct X)/((X.P^3*residueProduct X).gcd (trace X)) := by
  unfold hesseDen
  rw [←Int.cast_natCast (trace X),←Int.cast_natCast (X.P^3*residueProduct X),
    ←Rat.divInt_eq_div,Rat.den_divInt,
    if_neg (by exact_mod_cast (mul_ne_zero (pow_ne_zero _ (P_pos X).ne') (residue_pos X).ne')),
    Int.natAbs_natCast]
  rfl

theorem denominator_charge : hesseDen X ∣ residueProduct X * charge X.r := by
  rw [hesseDen_eq]
  exact charged_denominator (pow_ne_zero _ (P_pos X).ne') (residue_pos X).ne'
    (trace_pos_nat X).ne' X.sp.ne' (WholeSquareXiaoHeight.Data.charge_pos X.r).ne' (exact_truncated_gcd X) X.scale_cube_dvd

theorem denominator_bound : hesseDen X ≤ (residueProduct X)^13 := by
  have h : charge X.r ≤ (residueProduct X)^12 := by
    exact_mod_cast (show ((charge X.r:ℕ):ℤ)≤(residueProduct X:ℤ)^12 by
      rw [residue_cast]; exact charge_le X.rpos)
  calc
    hesseDen X ≤ residueProduct X * charge X.r :=
      Nat.le_of_dvd (mul_pos (residue_pos X) (WholeSquareXiaoHeight.Data.charge_pos X.r)) (denominator_charge X)
    _ ≤ residueProduct X * (residueProduct X)^12 := Nat.mul_le_mul_left _ h
    _ = (residueProduct X)^13 := by ring

def excess : ℕ := hesseDen X/(hesseDen X).gcd (residueProduct X)

theorem excess_eq : excess X=X.P^3/(X.P^3).gcd X.S := by
  unfold excess
  rw [hesseDen_eq X]
  exact exact_excess (pow_ne_zero _ (P_pos X).ne') (residue_pos X).ne' (trace_pos_nat X).ne'
    X.sp.ne' (exact_truncated_gcd X)

theorem excess_mul_gcd : excess X*((X.P^3).gcd X.S)=X.P^3 := by
  rw [excess_eq]
  exact Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)

theorem excess_pos : 0<excess X := by
  apply Nat.pos_of_ne_zero
  intro h
  have e := excess_mul_gcd X
  rw [h,zero_mul] at e
  exact (pow_ne_zero _ (P_pos X).ne') e.symm

theorem scale_cube_dvd_excess : X.P^3 ∣ X.S*excess X := by
  rw [←excess_mul_gcd X,mul_comm (excess X)]
  exact mul_dvd_mul (Nat.gcd_dvd_right _ _) (dvd_refl _)

/-- At a prime the excess is bounded by each of the two removed scale
depths, each multiplied by the cube degree, and by the common sum depth. -/
theorem excess_depth {p : ℕ} (hp : p.Prime) :
    ∃ i j : I, (excess X).factorization p ≤ 3*(X.u i).factorization p ∧
      (excess X).factorization p ≤ 3*(X.v j).factorization p ∧
      (excess X).factorization p ≤ X.S.factorization p := by
  obtain ⟨i,hi⟩ := single_order X.u X.up p (fun di dj => X.unique_left hp di dj)
  obtain ⟨j,hj⟩ := single_order X.v X.vp p (fun di dj => X.unique_right hp di dj)
  have up : 0 < ∏ i, X.u i := Finset.prod_pos fun i _ => X.up i
  have vp : 0 < ∏ j, X.v j := Finset.prod_pos fun j _ => X.vp j
  have lv := (Nat.factorization_le_iff_dvd (pow_ne_zero 3 (X.up i).ne') X.sp.ne').mpr
    (X.scale_dvd_left i) p
  have rv := (Nat.factorization_le_iff_dvd (pow_ne_zero 3 (X.vp j).ne') X.sp.ne').mpr
    (X.scale_dvd_right j) p
  simp only [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at lv rv
  have eq : (excess X).factorization p =
      3*((X.u i).factorization p+(X.v j).factorization p)-X.S.factorization p := by
    rw [excess_eq, Nat.factorization_div (Nat.gcd_dvd_left _ _),
      Nat.factorization_gcd (pow_ne_zero 3 (P_pos X).ne') X.sp.ne']
    simp only [WholeSquareXiaoHeight.Data.P,Nat.factorization_pow,Nat.factorization_mul up.ne' vp.ne',
      Finsupp.tsub_apply,Finsupp.inf_apply,Finsupp.smul_apply,Finsupp.add_apply,smul_eq_mul,hi,hj]
    omega
  exact ⟨i,j,by omega,by omega,by omega⟩

theorem excess_dvd_sum : excess X ∣ X.S := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p k hp h
  obtain ⟨i,j,_,_,dep⟩ := excess_depth X hp
  exact (hp.pow_dvd_iff_le_factorization X.sp.ne').mpr
    (((hp.pow_dvd_iff_le_factorization (excess_pos X).ne').mp h).trans dep)

end Data

theorem rational_ninth {r m s : ℚ} (hm : m≠0) (hs : s≠0) :
    (∃ h : ℚ, h^3=r ∧ h≠0) ↔ (∃ a : ℚ, a≠0 ∧ a^3*m^3*r=s^3) := by
  constructor
  · rintro ⟨h,rfl,hn⟩
    refine ⟨s/(m*h),div_ne_zero hs (mul_ne_zero hm hn),?_⟩
    field_simp [hm,hn]
  · rintro ⟨a,an,e⟩
    refine ⟨s/(a*m),?_,div_ne_zero hs (mul_ne_zero an hm)⟩
    field_simp [an,hm]
    linear_combination -e

/-- The nonzero normalized abscissa gap retains the same ninth-cube condition. -/
theorem rational_gap {r m δ : ℚ} (rn : r≠0) (mn : m≠0) (dn : δ≠0) :
    (∃ h : ℚ, h^3=r) ↔ (∃ x : ℚ, x^3*m^6*r^2=δ^3) := by
  constructor
  · rintro ⟨h, rfl⟩
    have hn : h≠0 := by intro e; simp [e] at rn
    refine ⟨δ/(m^2*h^2),?_⟩
    field_simp [mn,hn]
  · rintro ⟨x,e⟩
    refine ⟨x*m^2*r/δ,?_⟩
    field_simp [dn]
    linear_combination e

theorem grid_residue_product {g : Grid ℤ} (hg : g∈WholeSquarePrimitiveFiniteness.candidates) :
    Data.residueProduct (gridData hg)=budget g := by
  exact_mod_cast (show (Data.residueProduct (gridData hg):ℤ)=(budget g:ℤ) by
    rw [Data.residue_cast]
    simp only [total,budget,Nat.cast_prod,gridData])

theorem grid_denominator_bound {g : Grid ℤ} (hg : g∈WholeSquarePrimitiveFiniteness.candidates) :
    Data.hesseDen (gridData hg)≤(budget g)^13 := by
  rw [←grid_residue_product hg]
  exact Data.denominator_bound (gridData hg)

#print axioms trace_congruence
#print axioms equal_margins_trace
#print axioms Data.exact_truncated_gcd
#print axioms exact_excess
#print axioms charged_denominator
#print axioms Data.hesseDen_eq
#print axioms Data.excess_eq
#print axioms Data.excess_depth
#print axioms Data.excess_dvd_sum
#print axioms Data.denominator_charge
#print axioms Data.denominator_bound
#print axioms rational_ninth
#print axioms rational_gap
#print axioms grid_denominator_bound
end OMA.SemiMagicCubes.WholeSquareXiaoHesseDenominator
