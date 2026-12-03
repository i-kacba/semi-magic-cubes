import RowLabelDenominatorsIntegral

/-! A height estimate controlled by each exclusive prime-power part separately,
and a support-independent count for the union of the integral-label loci. -/

namespace OMA.SemiMagicCubes.RowLabelDenominators.Row

open RowThreeSplitFiniteness

/-- A split denominator prime contributes to none of the labels exactly when
all three root residues coincide. -/
theorem inactive_iff (r : Row) {p : ℕ} (hp : p.Prime) (pw : p∣r.w) (sp : p%3=1) :
    (∀ i, ¬p∣r.rootDen i) ↔ p∣r.L 0 ∧ p∣r.L 1 := by
  constructor
  · intro no
    have exc (i : Fin 4) (m : r.Pattern p i) : False :=
      no i ((r.prime_dvd_rootDen_iff hp i).mpr ⟨pw,sp,(r.only_iff_pattern hp pw sp i).mpr m⟩)
    by_cases x : p∣r.L 0 <;> by_cases y : p∣r.L 1
    · exact ⟨x,y⟩
    · exact (exc 0 ⟨x,y⟩).elim
    · exact (exc 1 ⟨y,x⟩).elim
    · by_cases z : p∣r.L 2
      · exact (exc 2 ⟨z,x⟩).elim
      · exact (exc 3 ⟨x,y,z⟩).elim
  · rintro ⟨x,y⟩ i h
    have own := ((r.prime_dvd_rootDen_iff hp i).mp h).2.2
    by_cases e : i=0
    · exact own.2 1 (by subst i; decide) y
    · exact own.2 0 (Ne.symm e) x

theorem root_cube_dvd_form (r : Row) (i : Fin 4) : (r.rootDen i)^3∣r.L i := by
  classical
  apply (Nat.factorization_le_iff_dvd (pow_ne_zero _ (r.rootDen_pos i).ne') (r.form_pos i).ne').mp
  intro p
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,r.rootDen_factorization,exponents,Finsupp.filter_apply]
  split_ifs with own
  · by_cases z : r.w.factorization p=0
    · simp [z]
    have hp : p.Prime := by by_contra no; exact z (Nat.factorization_eq_zero_of_not_prime _ no)
    have pw : p∣r.w := by by_contra no; exact z (Nat.factorization_eq_zero_of_not_dvd no)
    have d := r.lift_form hp pw own.1 own.2.1
    rw [←pow_mul] at d
    simpa [Nat.mul_comm] using (hp.pow_dvd_iff_le_factorization (r.form_pos i).ne').mp d
  · simp

private def coeffSize (H K A B G : ℤ) : ℕ :=
  max (max (H*B^3-K*G^3).natAbs (3*H*A*B^2).natAbs)
    (max (3*H*A^2*B).natAbs ((K-H)*G^3+H*A^3).natAbs)

private theorem coeffSize_scale (d : ℕ) (H K A B G : ℤ) :
    coeffSize (d*H) (d*K) A B G = d*coeffSize H K A B G := by
  unfold coeffSize
  rw [show (d:ℤ)*H*B^3-d*K*G^3=d*(H*B^3-K*G^3) by ring,
    show 3*((d:ℤ)*H)*A*B^2=d*(3*H*A*B^2) by ring,
    show 3*((d:ℤ)*H)*A^2*B=d*(3*H*A^2*B) by ring,
    show ((d:ℤ)*K-d*H)*G^3+d*H*A^3=d*((K-H)*G^3+H*A^3) by ring]
  simp only [Int.natAbs_mul,Int.natAbs_natCast,Nat.mul_max_mul_left]

/-- Every exclusive part gives a height bound, even if all four labels are
fractional. In particular every new unbounded-denominator family would require
each of the four exclusive parts to grow. -/
theorem relative_height (r : Row) (i : Fin 4) : r.w < 2187*r.K^4*(r.rootDen i)^9 := by
  let d := (r.label i).den
  let n := (r.label i).num.natAbs
  let h := d*r.H
  let k := d*r.K
  have dp : 0<d := (r.label i).den_pos
  have hk : h<k := Nat.mul_lt_mul_of_pos_left r.gaps.2 dp
  have np : 0<n := Int.natAbs_pos.mpr (Rat.num_pos.mpr (r.label_pos i)).ne'
  have nr : (n:ℚ)=r.label i*d := by
    have j := Int.natAbs_of_nonneg (Rat.num_pos.mpr (r.label_pos i)).le
    exact (Int.cast_natCast _).symm.trans ((congrArg (fun z : ℤ => (z:ℚ)) j).trans (r.label i).mul_den_eq_num.symm)
  have nb : n≤6*k := by
    have rat : (n:ℚ)≤6*(k:ℚ) := by
      rw [nr]; dsimp [k]; push_cast
      calc
        _ ≤ (6*(r.K:ℚ))*d := mul_le_mul_of_nonneg_right (r.label_le i) (by exact_mod_cast dp.le)
        _ = _ := by ring
    exact_mod_cast rat
  have law : (n:ℚ)*rowForm i r.a r.b r.c+3*h*((r.c:ℚ)-r.a)=3*k*((r.b:ℚ)-r.a) := by
    rw [nr]; dsimp [h,k]; push_cast
    linear_combination (d:ℚ)*(r.label_line i)
  have line := (rowLine_iff i r.a r.b r.c h k n).mp law
  let A := coeffA i (h:ℤ) k n
  let B := coeffB i (k:ℤ) n
  let G := coeffG i (h:ℤ) n
  have aa : (A:ℚ)=coeffA i (h:ℚ) k n := by fin_cases i <;> simp [A,coeffA]
  have bb : (B:ℚ)=coeffB i (k:ℚ) n := by fin_cases i <;> simp [B,coeffB]
  have gg : (G:ℚ)=coeffG i (h:ℚ) n := by fin_cases i <;> simp [G,coeffG]
  rw [←aa,←bb,←gg] at line
  have hp := Nat.mul_pos dp r.gaps.1
  have gp : 0<G := by fin_cases i <;> simp [G,coeffG] <;> omega
  have bd : ((r.a:ℚ)/r.b).den ≤ coeffSize r.H r.K A B G := r.projection_on_line gp line
  have scaled : d*coeffSize r.H r.K A B G = slopeHeight i h k n := by
    rw [←coeffSize_scale]
    change coeffSize ((d:ℤ)*r.H) (d*r.K) A B G=coeffSize (h:ℤ) (k:ℤ) A B G
    simp [h,k]
  have sharp : ((r.a:ℚ)/r.b).den ≤ 2187*r.K^4*d^3 := by
    apply Nat.le_of_mul_le_mul_left (c:=d) _ dp
    calc
      _ ≤ _ := Nat.mul_le_mul_left d bd
      _ = _ := scaled
      _ ≤ 2187*k^4 := slopeHeight_le hk nb i
      _ = _ := by dsimp [k]; ring
  apply r.projection_compare.1.trans_le
  calc
    _ ≤ _ := sharp
    _ = _ := by dsimp [d]; rw [r.label_den]; ring

/-- Positive start values from an integral label, with arbitrary denominator support. -/
def integralStarts (H K : ℕ) : Set ℚ :=
  {s | ∃ r : Row, r.H=H ∧ r.K=K ∧ s=((r.a:ℚ)/r.w)^3 ∧ ∃ i, (r.label i).den=1}

/-- No two starts can occupy the same bounded integral label at fixed gaps. -/
theorem finite_integral_starts (H K : ℕ) :
    (integralStarts H K).Finite ∧ (integralStarts H K).ncard≤24*K := by
  classical
  let pick (i : Fin 4) (n : ℕ) := if h : ∃ s, onLine H K n i s then h.choose else 0
  let S := (Finset.univ : Finset (Fin 4 × Fin (6*K))).image (fun j => pick j.1 (j.2.val+1))
  have sub : integralStarts H K ⊆ (S:Set ℚ) := by
    rintro s ⟨r,h,k,rfl,i,integ⟩
    obtain ⟨n,np,nb,law⟩ := r.integral_onLine integ
    rw [h,k] at law
    rw [k] at nb
    let j : Fin (6*K) := ⟨n-1,by omega⟩
    have eq : j.val+1=n := by dsimp [j]; omega
    apply Finset.mem_image.mpr
    refine ⟨(i,j),Finset.mem_univ _,?_⟩
    change pick i (j.val+1)=_
    rw [eq]
    have ex : ∃ t, onLine H K n i t := ⟨_,law⟩
    simp only [pick,dif_pos ex]
    have hp : 0<H := h ▸ r.gaps.1
    exact unique_start (by exact_mod_cast hp) (by exact_mod_cast np) ex.choose_spec law
  refine ⟨S.finite_toSet.subset sub,(Set.ncard_le_ncard sub S.finite_toSet).trans ?_⟩
  rw [Set.ncard_coe_finset]
  apply Finset.card_image_le.trans
  simp [Fintype.card_prod]
  omega

#print axioms inactive_iff
#print axioms root_cube_dvd_form
#print axioms relative_height
#print axioms finite_integral_starts

end OMA.SemiMagicCubes.RowLabelDenominators.Row
