import WholeSquareHeronAbelOrbit
import WholeSquareHeronCyclicHeight
import WholeSquareHeronTwoPackets
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Height.MvPolynomial
import Mathlib.NumberTheory.Height.NumberField

/-! Numerical cutoff and height transfer for two parallel cyclic Heron packets. -/
namespace OMA.SemiMagicCubes.WholeSquareHeronRankOneCutoff

open WholeSquareUnitaryCubes (I)
open Height

private theorem log_comparison {a : ℝ} (ap : 0<a) (m n : ℕ)
    (bound : a^m≤(27/10:ℝ)^n) : (m:ℝ)*Real.log a≤n := by
  have he : (27/10:ℝ)≤Real.exp 1 :=
    (by norm_num : (27/10:ℝ)<2.7182818283).le.trans Real.exp_one_gt_d9.le
  have h := bound.trans (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤27/10) he n)
  rw [←Real.exp_nat_mul, mul_one] at h
  have q := (Real.log_le_iff_le_exp (pow_pos ap m)).mpr h
  rwa [Real.log_pow] at q

theorem point_comparison_constants :
    (3/2:ℝ)*Real.log 5≤3 ∧ (3/2:ℝ)*Real.log (333/4)≤7 ∧
      (1/2:ℝ)*Real.log 7≤1 := by
  have a := log_comparison (by norm_num : (0:ℝ)<5) 1 2 (by norm_num)
  have b := log_comparison (by norm_num : (0:ℝ)<333/4) 3 14 (by norm_num)
  have c := log_comparison (by norm_num : (0:ℝ)<7) 1 2 (by norm_num)
  push_cast at a b c
  exact ⟨by linarith only [a],by linarith only [b],by linarith only [c]⟩

/-- The arithmetic of the degree, orthogonal residual, Chow upper bound and
hyperplane specialization at approximation parameter 7. -/
theorem packet_height_cap {H R deg C hp : ℝ}
    (degree : deg≤9*7^4) (residual : deg*R≤18*H/49)
    (compare : 3*H-3≤hp) (chow : C≤6*(deg*R)+14*deg) (sectionHeight : hp≤C+deg) :
    hp≤1221748 := by
  have h : hp≤6*(deg*R)+15*deg := by linarith only [chow,sectionHeight]
  linarith only [h,degree,residual,compare]

section Completion

variable {K : Type*} [Field K]

/-- The lower two coordinates of a fixed-curve column give the third ordinate
by a single bilinear fractional map. -/
theorem minimal_column {a b c : K}
    (trace : a*b+a*c+b*c+a+b+c+1=0) (sum_ne : a+b+1≠0) :
    c= -(a+1)*(b+1)/(a+b+1) := by
  apply (eq_div_iff sum_ne).mpr
  linear_combination trace

variable [AdmissibleAbsValues K]

private def completionMatrix (K : Type*) [Field K]
    (i : Fin 2 × (Fin 2 × Fin 2)) : K :=
  if i.1=0 then -1 else if i.2=(0,0) then 0 else 1

private theorem completion_matrix_height : logHeight (completionMatrix K)=0 := by
  let i₀ : Fin 2 × (Fin 2 × Fin 2) := (0,(0,0))
  have nz : completionMatrix K≠0 := by
    intro e
    have q := congrFun e i₀
    simp [completionMatrix,i₀] at q
  have localMax (v : AbsoluteValue K ℝ) : (⨆ i, v (completionMatrix K i))=1 := by
    apply le_antisymm
    · apply ciSup_le
      intro i
      unfold completionMatrix
      split_ifs <;> simp
    · refine Finite.le_ciSup_of_le i₀ ?_
      simp [completionMatrix,i₀]
  rw [logHeight_eq_log_mulHeight,mulHeight_eq nz]
  simp only [localMax,Multiset.map_const',Multiset.prod_replicate,one_pow,finprod_one,
    mul_one,Real.log_one]

theorem column_height {a b c : K}
    (trace : a*b+a*c+b*c+a+b+c+1=0) (sum_ne : a+b+1≠0) :
    logHeight₁ c≤logHeight₁ a+logHeight₁ b+(totalWeight K:ℝ)*Real.log 4 := by
  let u : Fin 2 → K := ![a,1]
  let v : Fin 2 → K := ![b,1]
  let x (i : Fin 2 × Fin 2) := u i.1*v i.2
  have un : u≠0 := by simp [u]
  have vn : v≠0 := by simp [v]
  have input : logHeight x=logHeight₁ a+logHeight₁ b := by
    rw [logHeight₁_eq_logHeight,logHeight₁_eq_logHeight]
    exact logHeight_fun_mul_eq un vn
  have applyMatrix :
      (fun j => ∑ i,completionMatrix K (j,i)*x i)=![-(a+1)*(b+1),a+b+1] := by
    funext j
    fin_cases j <;> simp [completionMatrix,x,u,v,Fintype.sum_prod_type,Fin.sum_univ_two] <;> ring
  have h := logHeight_linearMap_apply_le (completionMatrix K) x
  rw [applyMatrix,completion_matrix_height,input,add_zero] at h
  have w : Nat.card (Fin 2 × Fin 2)=4 := by simp [Nat.card_eq_fintype_card]
  rw [w] at h
  rw [minimal_column trace sum_ne,logHeight₁_div_eq_logHeight]
  norm_num at h
  simpa only [neg_add_rev,add_assoc,add_comm,add_left_comm] using h

theorem abscissa_height {w v : K} (curve : v^2+v=w^3) :
    3*logHeight₁ w ≤ 2*logHeight₁ v+(totalWeight K:ℝ)*Real.log 2 := by
  have h := logHeight₁_mul_le v (v+1)
  have h' := logHeight₁_add_le v (1:K)
  rw [logHeight₁_one,add_zero] at h'
  rw [show v*(v+1)=w^3 by linear_combination curve,logHeight₁_pow] at h
  norm_num at h
  linarith only [h,h']

/-- Each column costs at most the sum of the two supplied ordinates and a
single bilinear contribution. This keeps the benefit of the packet sum. -/
theorem nine_abscissa_heights (w v : I → I → K)
    (curve : ∀ i j, (v i j)^2+v i j=(w i j)^3)
    (trace : ∀ j, v 0 j*v 1 j+v 0 j*v 2 j+v 1 j*v 2 j+v 0 j+v 1 j+v 2 j+1=0)
    (sum_ne : ∀ j, v 0 j+v 1 j+1≠0) {B : ℝ}
    (first : (∑ j,logHeight₁ (v 0 j))≤(totalWeight K:ℝ)*B)
    (second : (∑ j,logHeight₁ (v 1 j))≤(totalWeight K:ℝ)*B) :
    3*(∑ i,∑ j,logHeight₁ (w i j))≤(totalWeight K:ℝ)*(8*B+21*Real.log 2) := by
  have tail := Finset.sum_le_sum (s:=Finset.univ)
    (fun j _ => column_height (trace j) (sum_ne j))
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_ofNat] at tail
  have hc := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    Finset.sum_le_sum (s:=Finset.univ) fun j _ => abscissa_height (curve i j)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hc
  have hw := Fin.sum_univ_three (fun i => ∑ j, logHeight₁ (w i j))
  have hv := Fin.sum_univ_three (fun i => ∑ j, logHeight₁ (v i j))
  rw [hw,hv] at hc
  rw [hw]
  rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow] at tail
  push_cast at tail
  linarith only [hc,tail,first,second]

end Completion

section Projective

variable {K : Type*} [Field K] [AdmissibleAbsValues K]

theorem tuple_height_le_sum {ι : Type*} [Fintype ι] (x : ι → K) :
    logHeight x≤∑ i, logHeight₁ (x i) := by
  classical
  let t (i : ι) : Fin 2 → K := ![x i,1]
  let pick (i j : ι) : Fin 2 := if i=j then 0 else 1
  let products (f : ι → Fin 2) := ∏ j, t j (f j)
  have select : products ∘ pick=x := by
    funext i
    change (∏ j, t j (pick i j))=x i
    rw [Finset.prod_eq_single i]
    · simp [t,pick]
    · intro j _ hj
      simp [t,pick,Ne.symm hj]
    · simp
  have nz (i : ι) : t i≠0 := by simp [t]
  calc
    _ = logHeight (products ∘ pick) := by rw [select]
    _ ≤ logHeight products := logHeight_comp_le _ _
    _ = _ := by
      unfold products
      rw [logHeight_fun_prod_eq nz]
      simp only [logHeight₁_eq_logHeight,t]

open WholeSquareUnitaryCubes (first second third)
open WholeSquareHeronAbelOrbit (corners heightMonomial)

theorem projective_root_transfer (g p : I → I → K) {s : K} (sn : s≠0)
    (gn : ∀ i j, g i j≠0) (read : ∀ i j, corners g i j=s*p i j) :
    4*logHeight (fun e : I × I => g e.1 e.2)≤
      10*logHeight (fun e : I × I => p e.1 e.2) := by
  let flat (a : I → I → K) (e : I × I) := a e.1 e.2
  let f (i : I) := first (third i)
  let h (i : I) := second (third i)
  let select (x y : I → I) (e : I × I) := (x e.1,y e.2)
  let q := flat p
  let a := q ∘ select f f
  let b := q ∘ select f h
  let c := q ∘ select h f
  let d := q ∘ select h h
  have expr : flat (heightMonomial p)=(q*a*b*c*d)^2 := by
    funext e
    simp only [flat,heightMonomial,corners,f,h,q,a,b,c,d,select,
      Function.comp_apply,Pi.mul_apply,Pi.pow_apply]
    ring
  have ha : logHeight a≤logHeight q := logHeight_comp_le _ _
  have hb : logHeight b≤logHeight q := logHeight_comp_le _ _
  have hc : logHeight c≤logHeight q := logHeight_comp_le _ _
  have hd : logHeight d≤logHeight q := logHeight_comp_le _ _
  have hqa := logHeight_mul_le q a
  have hqb := logHeight_mul_le (q*a) b
  have hqc := logHeight_mul_le (q*a*b) c
  have hqd := logHeight_mul_le (q*a*b*c) d
  have upper : logHeight (flat (heightMonomial p))≤10*logHeight q := by
    rw [expr,logHeight_pow]
    norm_num
    linarith only [ha,hb,hc,hd,hqa,hqb,hqc,hqd]
  let t := ∏ i,∏ j,corners g i j
  have tn : t≠0 := by
    unfold t
    exact Finset.prod_ne_zero_iff.mpr fun i _ =>
      Finset.prod_ne_zero_iff.mpr fun j _ => by
        unfold corners
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (gn _ _) (gn _ _)) (gn _ _)) (gn _ _)
  have hg : flat (heightMonomial (corners g))=t • (flat g)^4 := by
    funext e
    simp only [flat,Pi.smul_apply,Pi.pow_apply,smul_eq_mul]
    rw [WholeSquareHeronAbelOrbit.projective_inverse_monomial]
    ring
  have hp : flat (heightMonomial (corners g))=s^10 • flat (heightMonomial p) := by
    have eq : corners g=fun i j => s*p i j := by funext i j; exact read i j
    funext e
    simp only [flat,Pi.smul_apply,smul_eq_mul,eq,
      WholeSquareHeronAbelOrbit.height_monomial_dilate]
  have eq := congrArg logHeight (hg.symm.trans hp)
  rw [logHeight_smul_eq_logHeight _ tn,logHeight_smul_eq_logHeight _ (pow_ne_zero 10 sn),
    logHeight_pow] at eq
  norm_num at eq
  exact eq.le.trans upper

end Projective

theorem explicit_log_root {Z B : ℝ}
    (charged : 4*Z≤10*B) (height : 3*B≤8*1221748+21*Real.log 2) :
    Z<8145005 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  linarith only [charged,height,h]

theorem integer_cutoff_of_log {z : ℤ} (zp : 0<z) (bound : Real.log (z:ℝ)<8145005) :
    z<4^8145005 := by
  have zp' : (0:ℝ)<z := by exact_mod_cast zp
  have expBound := Real.exp_lt_exp.mpr bound
  rw [Real.exp_log zp',show (8145005:ℝ)=(8145005:ℕ)*1 by norm_num,
    Real.exp_nat_mul] at expBound
  have expOne : Real.exp 1<4 := Real.exp_one_lt_three.trans (by norm_num)
  have h := expBound.trans (pow_lt_pow_left₀ expOne (Real.exp_pos _).le
    (by decide : (8145005:ℕ)≠0))
  apply (Int.cast_lt (R:=ℝ)).mp
  simpa only [Int.cast_pow,Int.cast_ofNat] using h

section Physical

open NumberField WholeSquareHeronFixedTwist
open WholeSquareUnitaryScale (reducedX rationalRoots)
open WholeSquareUnitaryCubes (first second third rectangle pairProduct)
open WholeSquareHeronAbelOrbit (corners)
open WholeSquareHeronCyclicHeight (minimal_model minimal_trace)

variable {K : Type*} [Field K] [NumberField K]

private theorem primitive_gcd (g : I → I → ℤ) (prim : PrimitiveRoots.Primitive g) :
    Finset.univ.gcd (fun e : I × I => g e.1 e.2)=1 := by
  let d := Finset.univ.gcd (fun e : I × I => g e.1 e.2)
  have dn : 0≤d := Int.nonneg_of_normalize_eq_self Finset.normalize_gcd
  have h : d.natAbs=1 := by
    by_contra hn
    obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd hn
    exact prim p hp fun i j =>
      (Int.natCast_dvd.mpr pd).trans (Finset.gcd_dvd (Finset.mem_univ (i,j)))
  exact (Int.natAbs_of_nonneg dn).symm.trans (by exact_mod_cast h)

private theorem primitive_finite_place {ι : Type*} [Fintype ι] [Nonempty ι]
    (f : ι → ℤ) (content : Finset.univ.gcd f=1) (v : FinitePlace K) :
    (⨆ i, v (f i : K))=1 := by
  have hv : IsNonarchimedean (v ·) := FinitePlace.add_le v
  have H (n : ℤ) : v (n:K)≤1 := IsNonarchimedean.apply_intCast_le_one hv
  obtain ⟨a,ha⟩ := Finset.gcd_eq_sum_mul Finset.univ f
  have eq : (1:K)=∑ i, (f i:K)*(a i:K) := by
    exact_mod_cast (content ▸ ha)
  have E := congrArg (v : K → ℝ) eq
  rw [map_one] at E
  have low := E.le.trans hv.apply_sum_univ_le
  obtain ⟨i,hi⟩ := exists_eq_ciSup_of_finite (f := fun i => v ((f i:K)*(a i:K)))
  rw [←hi,map_mul] at low
  exact le_antisymm (ciSup_le fun i => H _) <|
    Finite.le_ciSup_of_le i (low.trans (mul_le_of_le_one_right (apply_nonneg v _) (H _)))

theorem primitive_root_height (g : I → I → ℤ) (prim : PrimitiveRoots.Primitive g)
    (pos : ∀ i j, 0<g i j) (r c : I) :
    (totalWeight K:ℝ)*Real.log (g r c:ℝ)≤
      logHeight (fun e : I × I => (g e.1 e.2:K)) := by
  let f (e : I × I) := g e.1 e.2
  have hn : (fun e => (f e:K))≠0 := by
    intro e
    have h := congrFun e (r,c)
    change (g r c:K)=0 at h
    exact (pos r c).ne' (Int.cast_eq_zero.mp h)
  have rootpos : (0:ℝ)<(g r c:ℝ) := by exact_mod_cast pos r c
  have finite (v : FinitePlace K) : (⨆ i, v (f i : K))=1 :=
    primitive_finite_place f (primitive_gcd g prim) v
  have fp : (∏ᶠ v : FinitePlace K, ⨆ i, v (f i : K))=1 :=
    finprod_eq_one_of_forall_eq_one finite
  have lower : (g r c:ℝ)^(totalWeight K) ≤ mulHeight (fun e => (f e:K)) := by
    rw [NumberField.mulHeight_eq hn,fp,mul_one]
    rw [totalWeight_eq_sum_mult,←Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod (fun _ _ => by positivity) fun v _ => ?_
    apply pow_le_pow_left₀ rootpos.le
    refine Finite.le_ciSup_of_le (r,c) ?_
    change (g r c:ℝ)≤v ((g r c:ℤ):K)
    rw [v.map_intCast,Int.norm_eq_abs,abs_of_pos rootpos]
  simpa only [Real.log_pow,logHeight_eq_log_mulHeight,f] using
    Real.log_le_log (pow_pos rootpos _) lower

/-- The two affine coordinates on the fixed model `v²+v=w³`. -/
noncomputable def fixedW {d : ℚ} (m : Model d) (δ : K) (i j : I) : K :=
  algebraMap ℚ K (rowPacket m i j).1/(4*δ^2)

noncomputable def fixedV {d : ℚ} (m : Model d) (δ : K) (i j : I) : K :=
  (algebraMap ℚ K (rowPacket m i j).2/δ^3-4)/8

private theorem fixed_coords {d : ℚ} (m : Model d) {δ : K} (δn : δ≠0) (i j : I) :
    4*fixedW m δ i j=algebraMap ℚ K (rowPacket m i j).1/δ^2 ∧
      8*fixedV m δ i j+4=algebraMap ℚ K (rowPacket m i j).2/δ^3 := by
  constructor
  · unfold fixedW
    field_simp
  · unfold fixedV
    ring

theorem physical_fixed_equations {d : ℚ} (m : Model d) {δ : K}
    (δn : δ≠0) (δeq : δ^6=algebraMap ℚ K d) :
    (∀ i j, (fixedV m δ i j)^2+fixedV m δ i j=(fixedW m δ i j)^3) ∧
    (∀ j, fixedV m δ 0 j*fixedV m δ 1 j+fixedV m δ 0 j*fixedV m δ 2 j+
      fixedV m δ 1 j*fixedV m δ 2 j+fixedV m δ 0 j+fixedV m δ 1 j+fixedV m δ 2 j+1=0) ∧
    (∀ j, fixedV m δ 0 j+fixedV m δ 1 j+1≠0) := by
  refine ⟨?_,?_,?_⟩
  · intro i j
    apply (minimal_model _ _).mp
    rw [(fixed_coords m δn i j).1,(fixed_coords m δn i j).2]
    have h := congrArg (algebraMap ℚ K) ((row_packet_allowed m i).1 j).2
    simp only [map_add,map_mul,map_pow,map_ofNat] at h
    rw [←δeq] at h
    field_simp
    linear_combination h
  · intro j
    apply (minimal_trace _ _ _).mp
    rw [(fixed_coords m δn 0 j).2,(fixed_coords m δn 1 j).2,(fixed_coords m δn 2 j).2]
    have h := congrArg (algebraMap ℚ K) (col_packet_allowed m j).2
    change algebraMap ℚ K
      ((rowPacket m 0 j).2*(rowPacket m 1 j).2+(rowPacket m 0 j).2*(rowPacket m 2 j).2+
        (rowPacket m 1 j).2*(rowPacket m 2 j).2)=algebraMap ℚ K (-16*d) at h
    simp only [map_add,map_mul,map_neg,map_ofNat] at h
    rw [←δeq] at h
    field_simp
    linear_combination h
  · intro j e
    have h := (WholeSquareHeronTwoPackets.packet_ordinate_completion (col_packet_allowed m j)
      (show (0:I)≠1 by decide) (show (0:I)≠2 by decide) (show (1:I)≠2 by decide)).1
    have hn : algebraMap ℚ K ((rowPacket m 0 j).2+(rowPacket m 1 j).2)≠0 :=
      (map_ne_zero_iff _ (algebraMap ℚ K).injective).mpr h
    apply hn
    rw [map_add]
    have a := (fixed_coords m δn 0 j).2
    have b := (fixed_coords m δn 1 j).2
    field_simp at a b
    linear_combination -a-b+(8*δ^3)*e

private theorem point_ordinate_height (w v : K) :
    logHeight₁ v≤logHeight ![w,v,1] := by
  have e : ![w,v,1] ∘ (Fin.succ : Fin 2 → Fin 3)=![v,1] := by
    funext j
    fin_cases j <;> rfl
  simpa only [logHeight₁_eq_logHeight,e] using
    logHeight_comp_le (Fin.succ : Fin 2 → Fin 3) ![w,v,1]

/-- Two bounded rows on the fixed curve give the absolute root cutoff.
The cap uses aggregate ordinary projective heights times the field degree. -/
theorem model_log_root_cutoff {d : ℚ} (m : Model d) {δ : K} (δn : δ≠0)
    (δeq : δ^6=algebraMap ℚ K d)
    (cap : ∀ i : Fin 2, (∑ j,logHeight ![fixedW m δ (i.castLE (by decide)) j,
      fixedV m δ (i.castLE (by decide)) j,1])≤(totalWeight K:ℝ)*1221748)
    (r c : I) : Real.log (m.roots r c:ℝ)<8145005 := by
  let w := fixedW m δ
  let v := fixedV m δ
  have row (i : Fin 2) :
      (∑ j,logHeight₁ (v (i.castLE (by decide)) j))≤(totalWeight K:ℝ)*1221748 :=
    (Finset.sum_le_sum fun j _ => point_ordinate_height _ _).trans (cap i)
  obtain ⟨curve,trace,nonzero⟩ := physical_fixed_equations m δn δeq
  have h := nine_abscissa_heights w v curve trace nonzero (row 0) (row 1)
  let g (i j : I) : K := m.roots i j
  let p (i j : I) : K := w (third i) (third j)
  let s : K := (m.scale:K)^2*δ^2
  have u : (m.scale:K)≠0 := Nat.cast_ne_zero.mpr m.scale_pos.ne'
  have sn : s≠0 := mul_ne_zero (pow_ne_zero _ u) (pow_ne_zero _ δn)
  have gn (i j : I) : g i j≠0 := Int.cast_ne_zero.mpr (m.positive i j).ne'
  have read (i j : I) : corners g i j=s*p i j := by
    let R := rectangle (rationalRoots m.roots) (third i) (third j)
    have rect : algebraMap ℚ K R=corners g i j := by
      unfold R rectangle pairProduct
      simp only [rationalRoots,map_mul,map_intCast,corners,g]
      ring
    change corners g i j=(m.scale:K)^2*δ^2*(algebraMap ℚ K (4*R/(m.scale:ℚ)^2)/(4*δ^2))
    rw [map_div₀,map_mul,map_ofNat,rect,map_pow,map_natCast]
    field_simp
  let hw := logHeight (fun e : I × I => w e.1 e.2)
  have hp : logHeight (fun e : I × I => p e.1 e.2)≤hw :=
    logHeight_comp_le (fun e : I × I => (third e.1,third e.2)) (fun e : I × I => w e.1 e.2)
  have hs : hw≤∑ i,∑ j,logHeight₁ (w i j) := by
    simpa only [Fintype.sum_prod_type] using tuple_height_le_sum (fun e : I × I => w e.1 e.2)
  have hproj := projective_root_transfer g p sn gn read
  have hroot := primitive_root_height (K:=K) m.roots m.primitive m.positive r c
  have T : (0:ℝ)<totalWeight K := Nat.cast_pos.mpr (totalWeight_pos K)
  have charged : 4*Real.log (m.roots r c:ℝ)*(totalWeight K:ℝ)≤10*hw := by
    linarith only [hroot,hproj,hp]
  have height : 3*hw≤(8*1221748+21*Real.log 2)*(totalWeight K:ℝ) := by
    linarith only [hs,h]
  apply explicit_log_root (B:=hw/(totalWeight K:ℝ))
  · rw [←mul_div_assoc,le_div_iff₀ T]
    exact charged
  · rw [←mul_div_assoc,div_le_iff₀ T]
    exact height

end Physical

#print axioms point_comparison_constants
#print axioms packet_height_cap
#print axioms minimal_column
#print axioms column_height
#print axioms abscissa_height
#print axioms nine_abscissa_heights
#print axioms tuple_height_le_sum
#print axioms projective_root_transfer
#print axioms explicit_log_root
#print axioms integer_cutoff_of_log
#print axioms primitive_root_height
#print axioms physical_fixed_equations
#print axioms model_log_root_cutoff

end OMA.SemiMagicCubes.WholeSquareHeronRankOneCutoff
