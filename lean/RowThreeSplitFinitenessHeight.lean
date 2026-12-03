import RowThreeSplitFiniteness

/-! Effective height of the positive projective ratio a/b via the ordinary
rational root theorem. -/

namespace OMA.SemiMagicCubes.RowThreeSplitFiniteness

open Polynomial

private def coeffBound (v₀ v₁ v₂ v₃ : ℤ) := max (max v₀.natAbs v₁.natAbs) (max v₂.natAbs v₃.natAbs)

private theorem denominator_le {v₀ v₁ v₂ v₃ : ℤ} {t : ℚ}
    (nz : ¬(v₀=0 ∧ v₁=0 ∧ v₂=0 ∧ v₃=0))
    (eq : (v₀:ℚ)+v₁*t+v₂*t^2+v₃*t^3=0) :
    t.den≤coeffBound v₀ v₁ v₂ v₃ := by
  let p : ℤ[X] := C v₀+C v₁*X+C v₂*X^2+C v₃*X^3
  have coeff (i : ℕ) : p.coeff i=
      (if i=0 then v₀ else 0)+(if i=1 then v₁ else 0)+
      (if i=2 then v₂ else 0)+(if i=3 then v₃ else 0) := by
    dsimp [p]
    simp only [coeff_add,coeff_C,coeff_C_mul_X,coeff_C_mul_X_pow]
  have np : p≠0 := by
    intro e
    apply nz
    have c := coeff
    rw [e] at c
    exact ⟨by simpa using (c 0).symm,by simpa using (c 1).symm,
      by simpa using (c 2).symm,by simpa using (c 3).symm⟩
  have root : aeval t p=0 := by simpa [p] using eq
  have le := Int.natAbs_le_of_dvd_ne_zero (den_dvd_of_is_root root) (leadingCoeff_ne_zero.mpr np)
  rw [Rat.isFractionRingDen] at le
  apply le.trans
  change (p.coeff p.natDegree).natAbs≤_
  have deg : p.natDegree≤3 := by dsimp [p]; compute_degree
  generalize p.natDegree=j at deg ⊢
  interval_cases j <;> rw [coeff] <;> norm_num [coeffBound]

/-- An explicit bound determined by the four integer coefficients of the
intersection polynomial in a/b. Works when either extreme coefficient vanishes. -/
def slopeHeight (i : Fin 4) (H K n : ℕ) : ℕ :=
  let A := coeffA i (H:ℤ) K n
  let B := coeffB i (K:ℤ) n
  let G := coeffG i (H:ℤ) n
  coeffBound (H*B^3-K*G^3) (3*H*A*B^2) (3*H*A^2*B) ((K-H:ℤ)*G^3+H*A^3)

private theorem projective_height {a b c : ℚ} (bp : 0<b) {H K A B G : ℤ}
    (hp : 0<H) (kp : H<K) (gp : 0<G)
    (line : (G:ℚ)*c=A*a+B*b) (cubic : ((K:ℚ)-H)*a^3-K*b^3+H*c^3=0) :
    (a/b).den≤coeffBound (H*B^3-K*G^3) (3*H*A*B^2) (3*H*A^2*B) ((K-H)*G^3+H*A^3) := by
  apply denominator_le
  · rintro ⟨e,_,f,z⟩
    by_cases aa : A=0
    · simp [aa,gp.ne',(sub_pos.mpr kp).ne'] at z
    by_cases bb : B=0
    · simp [bb,gp.ne',(hp.trans kp).ne'] at e
    · simp [hp.ne',aa,bb] at f
  · push_cast
    field_simp [bp.ne']
    linear_combination (G:ℚ)^3*cubic-(H:ℚ)*((G:ℚ)^2*c^2+G*c*(A*a+B*b)+(A*a+B*b)^2)*line

/-- Effective projective enumeration for actual restricted starts: enumerate i,n
in the existing 4 by 6K line cover, and 0<m<d≤slopeHeight i H K n. -/
theorem effective_starts {H K : ℕ} (h : 0<H) (k : H<K) {s : ℚ} (hs : s∈restrictedStarts H K) :
    ∃ (i : Fin 4) (n m d : ℕ), 0 < n ∧ n ≤ 6*K ∧ 0 < m ∧ m < d ∧ d ≤ slopeHeight i H K n ∧
      s=(H:ℚ)*m^3/((d:ℚ)^3-m^3) := by
  obtain ⟨i,n,np,nb,x,u,xp,_,cx,ln,st⟩ := covers h k hs
  have fp : rowForm i x (x+1) (x+u)=normalForm i x u := by
    fin_cases i <;> simp [rowForm,normalForm]
    ring
  have line := (rowLine_iff i x (x+1) (x+u) H K n).mp (by simpa [fp] using ln)
  let A := coeffA i (H:ℤ) K n
  let B := coeffB i (K:ℤ) n
  let G := coeffG i (H:ℤ) n
  have aa : (A:ℚ)=coeffA i (H:ℚ) K n := by fin_cases i <;> simp [A,coeffA]
  have bb : (B:ℚ)=coeffB i (K:ℚ) n := by fin_cases i <;> simp [B,coeffB]
  have gg : (G:ℚ)=coeffG i (H:ℚ) n := by fin_cases i <;> simp [G,coeffG]
  rw [←aa,←bb,←gg] at line
  have gp : 0<G := by fin_cases i <;> simp [G,coeffG] <;> omega
  have bp : 0<x+1 := by linarith
  have cub : ((K:ℚ)-H)*x^3-K*(x+1)^3+H*(x+u)^3=0 := by
    dsimp [D,N] at cx
    linear_combination cx
  have bd := projective_height bp (H:=(H:ℤ)) (K:=(K:ℤ)) (by exact_mod_cast h) (by exact_mod_cast k)
    gp line (by simpa using cub)
  let t := x/(x+1)
  have tp : 0<t := div_pos xp bp
  have lt1 : t<1 := (div_lt_one bp).mpr (by linarith)
  let m := t.num.natAbs
  let d := t.den
  have mp : 0 < m := Int.natAbs_pos.mpr (Rat.num_pos.mpr tp).ne'
  have j := Int.natAbs_of_nonneg (Rat.num_pos.mpr tp).le
  have mr : (m:ℚ)=t.num := (Int.cast_natCast _).symm.trans (congrArg (fun z : ℤ => (z:ℚ)) j)
  have td : t*(d:ℚ)=m := (Rat.mul_den_eq_num t).trans mr.symm
  have dp : 0<(d:ℚ) := by exact_mod_cast t.den_pos
  have md : (m:ℚ) < d := by rw [←td]; simpa using (mul_lt_mul_of_pos_right lt1 dp)
  refine ⟨i,n,m,d,np,nb,mp,by exact_mod_cast md,bd,?_⟩
  have h3 := (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)) md
  apply (eq_div_iff (sub_pos.mpr h3).ne').mpr
  rw [←td]
  change s*((d:ℚ)^3-(x/(x+1)*d)^3)=H*(x/(x+1)*d)^3
  field_simp [bp.ne']
  dsimp [D] at st
  linear_combination st

/-- Bounds for the reduced start itself and, by taking a cube root, for its root
denominator. They depend on the gaps and a bounded line label alone. -/
theorem start_height {H K : ℕ} (h : 0<H) (k : H<K) {s : ℚ} (hs : s∈restrictedStarts H K) :
    ∃ (i : Fin 4) (n : ℕ), 0<n ∧ n≤6*K ∧ s.den≤(slopeHeight i H K n)^3 ∧
      s.num.natAbs≤H*(slopeHeight i H K n)^3 := by
  obtain ⟨i,n,m,d,np,nb,mp,md,bd,eq⟩ := effective_starts h k hs
  have cubes : m^3<d^3 := Nat.pow_lt_pow_left md (by decide)
  let q := d^3-m^3
  have qp : 0<q := Nat.sub_pos_of_lt cubes
  have top : 0<H*m^3 := by positivity
  have qz : (q:ℤ)≠0 := by exact_mod_cast qp.ne'
  have nz : ((H*m^3:ℕ):ℤ)≠0 := by exact_mod_cast top.ne'
  have repr : s=Rat.divInt ((H*m^3:ℕ):ℤ) q := by
    rw [Rat.divInt_eq_div]
    simpa [q,Nat.cast_sub cubes.le] using eq
  have dd := Int.natAbs_le_of_dvd_ne_zero (Rat.den_dvd ((H*m^3:ℕ):ℤ) q) qz
  have nn := Int.natAbs_le_of_dvd_ne_zero (Rat.num_dvd ((H*m^3:ℕ):ℤ) qz) nz
  rw [←repr] at dd nn
  simp only [Int.natAbs_natCast] at dd nn
  exact ⟨i,n,np,nb,dd.trans ((Nat.sub_le _ _).trans (Nat.pow_le_pow_left bd 3)),
    nn.trans (Nat.mul_le_mul_left H (Nat.pow_le_pow_left (md.le.trans bd) 3))⟩

/-- A single polynomial height bound for every label in the finite line cover. -/
theorem slopeHeight_le {H K n : ℕ} (hk : H<K) (hn : n≤6*K) (i : Fin 4) :
    slopeHeight i H K n ≤ 2187*K^4 := by
  let M := 9*K
  let A := coeffA i (H:ℤ) K n
  let B := coeffB i (K:ℤ) n
  let G := coeffG i (H:ℤ) n
  have bound {z : ℤ} {j : ℕ} (lo : -(j:ℤ)≤z) (hi : z≤j) : z.natAbs≤j := by
    exact_mod_cast (show (z.natAbs:ℤ)≤j by rw [Int.natCast_natAbs,abs_le]; exact ⟨lo,hi⟩)
  have a : A.natAbs≤M := by apply bound <;> fin_cases i <;> simp [A,coeffA,M] <;> omega
  have b : B.natAbs≤M := by apply bound <;> fin_cases i <;> simp [B,coeffB,M] <;> omega
  have g : G.natAbs≤M := by apply bound <;> fin_cases i <;> simp [G,coeffG,M] <;> omega
  have h : (H:ℤ).natAbs≤K := hk.le
  have k : (K:ℤ).natAbs≤K := le_rfl
  have gap : ((K:ℤ)-H).natAbs≤K := bound (by omega) (by omega)
  have cube {v z : ℤ} (vle : v.natAbs≤K) (zle : z.natAbs≤M) : (v*z^3).natAbs≤K*M^3 := by
    rw [Int.natAbs_mul,Int.natAbs_pow]
    gcongr
  have mixed {U V : ℤ} (ub : U.natAbs≤M) (vb : V.natAbs≤M) :
      (3*(H:ℤ)*U*V^2).natAbs≤2187*K^4 := by
    simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
    calc
      _ ≤ 3*K*M*M^2 := by gcongr; omega
      _ = 2187*K^4 := by dsimp [M]; ring
  have two : K*M^3+K*M^3≤2187*K^4 := by dsimp [M]; ring_nf; omega
  change coeffBound ((H:ℤ)*B^3-K*G^3) (3*(H:ℤ)*A*B^2) (3*(H:ℤ)*A^2*B)
    (((K:ℤ)-H)*G^3+H*A^3) ≤ _
  simp only [coeffBound,max_le_iff]
  refine ⟨⟨(Int.natAbs_sub_le ..).trans ((Nat.add_le_add (cube h b) (cube k g)).trans two),mixed a b⟩,
    ⟨?_,(Int.natAbs_add_le ..).trans ((Nat.add_le_add (cube gap g) (cube h a)).trans two)⟩⟩
  rw [show 3*(H:ℤ)*A^2*B=3*(H:ℤ)*B*A^2 by ring]
  exact mixed b a

/-- Uniform height for fixed gaps, independent of prime factors and line labels. -/
theorem uniform_start_height {H K : ℕ} (h : 0<H) (k : H<K) {s : ℚ} (hs : s∈restrictedStarts H K) :
    s.den≤(2187*K^4)^3 ∧ s.num.natAbs≤H*(2187*K^4)^3 := by
  obtain ⟨i,n,_,nb,hd,hn⟩ := start_height h k hs
  have b := Nat.pow_le_pow_left (slopeHeight_le k nb i) 3
  exact ⟨hd.trans b,hn.trans (Nat.mul_le_mul_left H b)⟩

/-- Bounds for the numerator and common denominator of the least cube root. -/
theorem root_height {H K : ℕ} (h : 0<H) (k : H<K) {x : ℚ} (hs : x^3∈restrictedStarts H K) :
    x.den≤2187*K^4 ∧ x.num.natAbs^3≤H*(2187*K^4)^3 := by
  obtain ⟨hd,hn⟩ := uniform_start_height h k hs
  rw [Rat.den_pow] at hd
  exact ⟨(Nat.pow_le_pow_iff_left (by decide : 3≠0)).mp hd,by simpa only [Rat.num_pow,Int.natAbs_pow] using hn⟩

#print axioms root_height
#print axioms slopeHeight_le
#print axioms uniform_start_height
#print axioms effective_starts
#print axioms start_height

end OMA.SemiMagicCubes.RowThreeSplitFiniteness
