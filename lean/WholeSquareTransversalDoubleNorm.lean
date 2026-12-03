import WholeSquareScoreFermatDefects

/-! The common Fermat value of the two physical transversal triples. -/
namespace OMA.SemiMagicCubes.WholeSquareTransversalDoubleNorm

open ResearchClaims WholeSquarePrimitiveFiniteness WholeSquareScoreFermatDefects
open WholeSquareCyclicGrowth (a b c x y z)
open WholeSquareCanonicalCyclic (cycle trGrid)

def sum (d : Scores) := d 0+d 1+d 2

def norm (d : Scores) := (d 0-d 1)^2+(d 0-d 2)*(d 1-d 2)

def fermat (d : Scores) := traceC d-3*product d

def parityNorm (s t : ℤ) := s^2+s*t+t^2

theorem factor (d : Scores) : fermat d=sum d*norm d := by
  unfold fermat traceC product sum norm
  ring

theorem norm_identity (d : Scores) :
    2*norm d=(d 0-d 1)^2+(d 0-d 2)^2+(d 1-d 2)^2 := by
  unfold norm
  ring

theorem norm_pos {d : Scores} {i j : I} (ne : d i≠d j) : 0<norm d := by
  have eq := norm_identity d
  by_contra! h
  have ab : (d 0-d 1)^2=0 := by
    nlinarith only [eq,h,sq_nonneg (d 0-d 1),sq_nonneg (d 0-d 2),sq_nonneg (d 1-d 2)]
  have ac : (d 0-d 2)^2=0 := by
    nlinarith only [eq,h,sq_nonneg (d 0-d 1),sq_nonneg (d 0-d 2),sq_nonneg (d 1-d 2)]
  have b : d 0=d 1 := by
    rw [pow_two,mul_eq_zero] at ab
    exact sub_eq_zero.mp (ab.elim id id)
  have c : d 0=d 2 := by
    rw [pow_two,mul_eq_zero] at ac
    exact sub_eq_zero.mp (ac.elim id id)
  have e (i : I) : d i=d 0 := by
    fin_cases i
    · rfl
    · exact b.symm
    · exact c.symm
  exact ne ((e i).trans (e j).symm)

theorem sum_pos {d : Scores} (pos : ∀ i, 0<d i) : 0<sum d := by
  unfold sum
  linarith only [pos 0,pos 1,pos 2]

theorem score_nonconst {g : Grid ℤ} (hg : g ∈ candidates) :
    evenScores g 0 ≠ evenScores g 1 ∧ oddScores g 0 ≠ oddScores g 2 := by
  obtain ⟨_,ax,_,xb,_,_,_,bz,_⟩ := WholeSquareCyclicGrowth.comparisons hg.1
  exact ⟨(ax.trans xb).ne,(xb.trans bz).ne⟩

theorem sum_determinant (g : Grid ℤ) :
    sum (evenScores g)-sum (oddScores g)=(Matrix.of g).det := by
  rw [Matrix.det_fin_three]
  simp [sum,evenScores,oddScores,a,b,c,x,y,z,cycle,trGrid,Matrix.of_apply]
  ring

theorem common_value {g : Grid ℤ} (hg : g ∈ candidates) :
    0<fermat (evenScores g) ∧ fermat (evenScores g)=fermat (oddScores g) := by
  obtain ⟨m,n,_⟩ := physical_data hg
  have s := sum_pos (fun i => (physical_order hg i 0).1)
  have q := norm_pos (score_nonconst hg).1
  refine ⟨factor _ ▸ mul_pos s q,?_⟩
  unfold fermat
  rw [m,n]

structure Reduced (d e : Scores) where
  h : ℤ
  s : ℤ
  t : ℤ
  k : ℤ
  h_pos : 0<h
  s_pos : 0<s
  t_pos : 0<t
  k_pos : 0<k
  sums : sum d=h*s ∧ sum e=h*t
  norms : norm d=t*k ∧ norm e=s*k
  h_gcd : h=Int.gcd (sum d) (sum e)
  k_gcd : k=Int.gcd (norm d) (norm e)
  cop : IsCoprime s t

theorem reduced {d e : Scores} (sp : 0<sum d) (tp : 0<sum e) (up : 0<norm d)
    (eq : fermat d=fermat e) : Nonempty (Reduced d e) := by
  let h : ℤ := Int.gcd (sum d) (sum e)
  let s := sum d/h
  let t := sum e/h
  have hp : 0<h := Int.natCast_pos.mpr (Int.gcd_pos_of_ne_zero_left _ sp.ne')
  have hs : h*s=sum d := Int.mul_ediv_cancel' (Int.gcd_dvd_left ..)
  have ht : h*t=sum e := Int.mul_ediv_cancel' (Int.gcd_dvd_right ..)
  have sn : 0<s := pos_of_mul_pos_right (hs ▸ sp) hp.le
  have tn : 0<t := pos_of_mul_pos_right (ht ▸ tp) hp.le
  have cop : IsCoprime s t := Int.isCoprime_iff_gcd_eq_one.mpr
    (Int.gcd_div_gcd_div_gcd (Int.gcd_pos_of_ne_zero_left _ sp.ne'))
  have rel : s*norm d=t*norm e := by
    apply mul_left_cancel₀ hp.ne'
    rw [←mul_assoc,←mul_assoc,hs,ht,←factor,←factor]
    exact eq
  have dv : t∣norm d := cop.symm.dvd_of_dvd_mul_left (show t∣s*norm d from ⟨_,rel⟩)
  let k := norm d/t
  have ku : t*k=norm d := Int.mul_ediv_cancel' dv
  have kn : 0<k := pos_of_mul_pos_right (ku ▸ up) tn.le
  have kv : s*k=norm e := by
    apply mul_left_cancel₀ tn.ne'
    rw [←rel,←ku]
    ring
  refine ⟨⟨h,s,t,k,hp,sn,tn,kn,⟨hs.symm,ht.symm⟩,⟨ku.symm,kv.symm⟩,rfl,?_,cop⟩⟩
  rw [←ku,←kv,Int.gcd_mul_right,(Int.isCoprime_iff_gcd_eq_one.mp cop.symm),one_mul,
    Int.natAbs_of_nonneg kn.le]

theorem grid_reduced {g : Grid ℤ} (hg : g ∈ candidates) :
    Nonempty (Reduced (evenScores g) (oddScores g)) := by
  apply reduced (sum_pos (fun i => (physical_order hg i 0).1))
    (sum_pos (fun i => (physical_order hg 0 i).2.1)) (norm_pos (score_nonconst hg).1)
    (common_value hg).2

theorem Reduced.fermat_eq {d e : Scores} (r : Reduced d e) :
    fermat d=r.h*r.s*r.t*r.k := by rw [factor,r.sums.1,r.norms.1]; ring

theorem Reduced.sum_diff {d e : Scores} (r : Reduced d e) :
    sum d-sum e=r.h*(r.s-r.t) := by rw [r.sums.1,r.sums.2]; ring

theorem Reduced.norm_diff {d e : Scores} (r : Reduced d e) :
    norm e-norm d=r.k*(r.s-r.t) := by rw [r.norms.1,r.norms.2]; ring

private theorem pair_expansion (d : Scores) :
    27*pairC d=(sum d^2-norm d)^3-27*product d*(sum d^3-fermat d)+81*product d^2 := by
  unfold pairC norm sum fermat product traceC
  ring

/-- After taking out the gcds from both norm factorizations, the
difference of the cubes of the reduced sums divides 27 times the gap product. -/
theorem Reduced.gap_factor {g : Grid ℤ} (hg : g ∈ candidates)
    (r : Reduced (evenScores g) (oddScores g)) :
    27*SixGaps.gapProduct g = (r.s^3-r.t^3) *
      (r.h^3*(sum (evenScores g)^3+sum (oddScores g)^3-
        3*fermat (evenScores g)-27*product (evenScores g))+r.k^3) := by
  let d := evenScores g
  let e := oddScores g
  have de := physical_data hg
  have F := (common_value hg).2
  have h₁ := pair_expansion d
  have h₂ := pair_expansion e
  change product d=product e ∧ traceC d=traceC e ∧ pairC d-pairC e=SixGaps.gapProduct g at de
  change fermat d=fermat e at F
  rw [←de.1,←F,r.sums.2,r.norms.2,r.fermat_eq] at h₂
  rw [r.sums.1,r.norms.1,r.fermat_eq] at h₁
  rw [←de.2.2,r.sums.1,r.sums.2,r.fermat_eq]
  linear_combination h₁-h₂

theorem even_score_cap {g : Grid ℤ} (hg : g ∈ candidates) (i : I) :
    evenScores g i ≤ g 2 2 ^ 3 := by
  have top (i j : I) : g i j≤g 2 2 :=
    ((hg.1.2.2.1 i).monotone (by omega)).trans ((hg.1.2.2.2.1 2).monotone (by omega))
  have proof (i j k l m n : I) : g i j*g k l*g m n≤g 2 2 ^ 3 := by
    rw [pow_succ,pow_two]
    exact mul_le_mul
      (mul_le_mul (top i j) (top k l) (hg.1.2.1 k l).le (hg.1.2.1 2 2).le)
      (top m n) (hg.1.2.1 m n).le (by positivity [hg.1.2.1 2 2])
  fin_cases i
  · exact proof 0 0 1 1 2 2
  · exact proof 0 2 1 0 2 1
  · exact proof 2 0 0 1 1 2

theorem fermat_height {g : Grid ℤ} (hg : g ∈ candidates) :
    fermat (evenScores g) < 3*g 2 2 ^ 9 := by
  have y (i : I) : (evenScores g i)^3≤g 2 2 ^ 9 := by
    rw [show (9:ℕ)=3*3 by decide,pow_mul]
    exact pow_le_pow_left₀ (physical_order hg i 0).1.le (even_score_cap hg i) _
  have P : 0<product (evenScores g) :=
    mul_pos (mul_pos (physical_order hg 0 0).1 (physical_order hg 1 0).1) (physical_order hg 2 0).1
  unfold fermat traceC
  linarith only [y 0,y 1,y 2,P]

#print axioms factor
#print axioms sum_determinant
#print axioms common_value
#print axioms reduced
#print axioms Reduced.gap_factor
#print axioms fermat_height

end OMA.SemiMagicCubes.WholeSquareTransversalDoubleNorm
