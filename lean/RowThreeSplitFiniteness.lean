import RowThreeSplitFinitenessAlgebra
import RowThreeSplitLines
import ThreeRationalTranslates

/-! A bound on the number of positive rational cube starts with fixed integral
gaps and at most three split primes in the common root denominator. -/

namespace OMA.SemiMagicCubes.RowThreeSplitFiniteness

/-- Rational form of the four linear factors. -/
def rowForm (i : Fin 4) (a b c : ℚ) : ℚ := ![b-a,c-b,c-a,a+b+c] i

def coeffA {R : Type*} [Ring R] (i : Fin 4) (H K n : R) : R := ![n+3*H-3*K,3*H-3*K,n+3*H-3*K,3*H-3*K-n] i
def coeffB {R : Type*} [Ring R] (i : Fin 4) (K n : R) : R := ![3*K-n,3*K+n,3*K,3*K-n] i
def coeffG {R : Type*} [Ring R] (i : Fin 4) (H n : R) : R := ![3*H,n+3*H,n+3*H,n+3*H] i

theorem rowLine_iff (i : Fin 4) (a b c H K n : ℚ) :
    n*rowForm i a b c+3*H*(c-a)=3*K*(b-a) ↔
      coeffG i H n*c=coeffA i H K n*a+coeffB i K n*b := by
  fin_cases i <;> simp [rowForm,coeffG,coeffA,coeffB] <;> constructor <;> intro e <;> linear_combination e

/-- For each one of the four lines the set of projective intersection codes has
at most three elements; membership tests the diagonal cubic exactly. -/
theorem projective_line_bound (i : Fin 4) {H K n : ℚ} (h : 0<H) (k : H<K) (hn : 0<n) :
    ∃ S : Finset (Option ℚ), S.card≤3 ∧ ∀ a b c : ℚ, (a≠0 ∨ b≠0 ∨ c≠0) →
      n*rowForm i a b c+3*H*(c-a)=3*K*(b-a) →
      (projectiveCode a b∈S ↔ (K-H)*a^3-K*b^3+H*c^3=0) := by
  refine ⟨_,intersections_card H K (coeffA i H K n) (coeffB i K n) (coeffG i H n),?_⟩
  intro a b c nz line
  have g : 0<coeffG i H n := by fin_cases i <;> simp [coeffG] <;> linarith
  exact intersection_iff h k g.ne' ((rowLine_iff ..).mp line) nz

/-- Different positive ordered projective ratios give different starts. -/
theorem start_injective {H : ℚ} (h : 0<H) :
    Set.InjOn (fun t : ℚ => H/(t^3-1)) {t | 1<t} := by
  intro a ha b hb eq
  have m := Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)
  have ap : 1<a^3 := by simpa using m ha
  have bp : 1<b^3 := by simpa using m hb
  have e := (div_eq_div_iff (sub_ne_zero.mpr ap.ne') (sub_ne_zero.mpr bp.ne')).mp eq
  apply m.injective
  exact sub_left_injective (mul_left_cancel₀ h.ne' e).symm

/-- Every realized positive start has this projective value. -/
theorem start_eq_of_ratio {a b H : ℚ} (ha : 0<a) (hab : a<b) (hb : b^3=a^3+H) :
    H/((b/a)^3-1)=a^3 := by
  have h : b^3≠a^3 := ((Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)) hab).ne'
  rw [div_pow]
  field_simp [ha.ne',sub_ne_zero.mpr h]
  linarith

/-- Starts whose reduced denominator has at most three distinct primes 1 mod 3.
For a rational cube this counts exactly the same primes as its root denominator. -/
def restrictedStarts (H K : ℕ) : Set ℚ :=
  {s | s∈ThreeRationalTranslates.starts H K ∧ (s.den.primeFactors.filter (fun p => p%3=1)).card≤3}

def onLine (H K n : ℚ) (i : Fin 4) (s : ℚ) : Prop :=
  ∃ x u : ℚ, 0<x ∧ 1<u ∧ H*N x u=K*D x ∧ n*normalForm i x u+3*H*u=3*K ∧ s*D x=H*x^3

theorem unique_start {s t H K n : ℚ} {i : Fin 4} (h : 0<H) (hn : 0<n)
    (hs : onLine H K n i s) (ht : onLine H K n i t) : s=t := by
  obtain ⟨x,u,xp,up,cx,lx,sx⟩ := hs
  obtain ⟨y,v,yp,vp,cy,ly,ty⟩ := ht
  obtain ⟨rfl,rfl⟩ := positive_unique i h hn xp yp up vp cx cy lx ly
  exact mul_right_cancel₀ (dpos _).ne' (sx.trans ty.symm)

theorem normalize {a b c w s H K n : ℚ} {i : Fin 4} (ap : 0<a) (ab : a<b) (bc : b<c)
    (hb : b^3=a^3+H*w^3) (hc : c^3=a^3+K*w^3) (hs : s*w^3=a^3)
    (line : n*rowForm i a b c+3*H*(c-a)=3*K*(b-a)) :
    onLine H K n i s := by
  let d := b-a
  have dp : 0<d := sub_pos.mpr ab
  let x := a/d
  let u := (c-a)/d
  have dx : d^3*D x=b^3-a^3 := by dsimp [D,x,d]; field_simp [(sub_pos.mpr ab).ne']; ring
  have du : d^3*N x u=c^3-a^3 := by dsimp [N,x,u,d]; field_simp [(sub_pos.mpr ab).ne']; ring
  have rf : d*normalForm i x u=rowForm i a b c := by
    fin_cases i <;> simp [normalForm,rowForm,x,u,d] <;> field_simp [(sub_pos.mpr ab).ne'] <;> ring
  refine ⟨x,u,div_pos ap dp,(lt_div_iff₀ dp).mpr (by dsimp [d]; linarith),?_,?_,?_⟩
  · apply mul_left_cancel₀ (pow_ne_zero 3 dp.ne')
    linear_combination H*du-K*dx+H*hc-K*hb
  · apply mul_left_cancel₀ dp.ne'
    have gu : d*u=c-a := by dsimp [u]; field_simp
    linear_combination n*rf + 3*H*gu + line
  · apply mul_left_cancel₀ (pow_ne_zero 3 dp.ne')
    have ax : d*x=a := by dsimp [x]; field_simp
    have ax3 := congrArg (fun q : ℚ => q^3) ax
    linear_combination s*dx+s*hb+H*hs-H*ax3

theorem cast_line {a b c H K n : ℕ} (i : Fin 4) (ab : a≤b) (bc : b≤c)
    (l : n*RowThreeSplitLines.form a b c i+3*H*(c-a)=3*K*(b-a)) :
    (n:ℚ)*rowForm i a b c+3*H*((c:ℚ)-a)=3*K*((b:ℚ)-a) := by
  have subCast : (↑(RowThreeSplitLines.form a b c i):ℚ)=rowForm i a b c := by
    fin_cases i <;> simp [rowForm,RowThreeSplitLines.form,Nat.cast_sub ab,Nat.cast_sub bc,Nat.cast_sub (ab.trans bc)]
  have line := congrArg (fun q : ℕ => (q:ℚ)) l
  push_cast [Nat.cast_sub ab,Nat.cast_sub (ab.trans bc)] at line
  rwa [subCast] at line

theorem covers {H K : ℕ} (hH : 0<H) (hK : H<K) {s : ℚ} (hs : s∈restrictedStarts H K) :
    ∃ (i : Fin 4) (n : ℕ), 0<n ∧ n≤6*K ∧ onLine H K n i s := by
  obtain ⟨⟨sp,⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩⟩,few⟩ := hs
  have m := Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)
  have xp : 0<x := m.lt_iff_lt.mp (by simpa [hx] using sp)
  have xy : x<y := m.lt_iff_lt.mp (by rw [hx,hy]; exact lt_add_of_pos_right _ (by exact_mod_cast hH))
  have yz : y<z := m.lt_iff_lt.mp (by rw [hy,hz]; linarith only [show (H:ℚ)<K by exact_mod_cast hK])
  let w := x.den
  let a := x.num.natAbs
  let b := y.num.natAbs
  let c := z.num.natAbs
  have wp : 0<w := x.den_pos
  have wq : 0<(w:ℚ) := by exact_mod_cast wp
  have same {v : ℚ} {J : ℕ} (e : v^3=s+J) : v.den=w := by
    have d := congrArg Rat.den e
    rw [←hx,Rat.add_natCast_den,Rat.den_pow,Rat.den_pow] at d
    exact Nat.pow_left_injective (by decide : 3≠0) d
  have num (v : ℚ) (p : 0<v) (e : v.den=w) : (v.num.natAbs:ℚ)=v*w := by
    have j : ((v.num.natAbs:ℕ):ℤ)=v.num := Int.natAbs_of_nonneg (Rat.num_pos.mpr p).le
    rw [←e,Rat.mul_den_eq_num]
    exact (Int.cast_natCast _).symm.trans (congrArg (fun z : ℤ => (z:ℚ)) j)
  have ax : (a:ℚ)=x*w := num x xp rfl
  have by' : (b:ℚ)=y*w := num y (xp.trans xy) (same hy)
  have cz : (c:ℚ)=z*w := num z ((xp.trans xy).trans yz) (same hz)
  have ap : 0<(a:ℚ) := ax ▸ mul_pos xp wq
  have ab : (a:ℚ)<b := by rw [ax,by']; exact mul_lt_mul_of_pos_right xy wq
  have bc : (b:ℚ)<c := by rw [by',cz]; exact mul_lt_mul_of_pos_right yz wq
  have hb : (b:ℚ)^3=a^3+H*(w:ℚ)^3 := by rw [ax,by',mul_pow,mul_pow,hy,hx]; ring
  have hc : (c:ℚ)^3=a^3+K*(w:ℚ)^3 := by rw [ax,cz,mul_pow,mul_pow,hz,hx]; ring
  have sw : s*(w:ℚ)^3=(a:ℚ)^3 := by rw [ax,mul_pow,hx]
  have few' : (w.primeFactors.filter (fun p => p%3=1)).card≤3 := by
    rwa [←hx,Rat.den_pow,Nat.primeFactors_pow _ (by decide : 3≠0)] at few
  have ab' : a<b := by exact_mod_cast ab
  have bc' : b<c := by exact_mod_cast bc
  obtain ⟨i,n,np,nb,l⟩ := RowThreeSplitLines.finite_lines wp ab' bc' x.reduced
    (by exact_mod_cast hb) (by exact_mod_cast hc) few'
  exact ⟨i,n,np,nb,normalize ap ab bc hb hc sw (cast_line i ab'.le bc'.le l)⟩

/-- At fixed integral gaps, at most 24K positive starting cube values have at most
three distinct split primes in the root denominator, with unrestricted exponents. -/
theorem finite_starts {H K : ℕ} (hH : 0<H) (hK : H<K) :
    (restrictedStarts H K).Finite ∧ (restrictedStarts H K).ncard≤24*K := by
  classical
  let pick (i : Fin 4) (n : ℕ) := if h : ∃ s, onLine H K n i s then h.choose else 0
  let S := (Finset.univ : Finset (Fin 4 × Fin (6*K))).image (fun j => pick j.1 (j.2.val+1))
  have sub : restrictedStarts H K ⊆ (S : Set ℚ) := by
    intro s hs
    obtain ⟨i,n,np,nb,ls⟩ := covers hH hK hs
    let j : Fin (6*K) := ⟨n-1,by omega⟩
    have e : j.val+1=n := by dsimp [j]; omega
    apply Finset.mem_image.mpr
    refine ⟨(i,j),Finset.mem_univ _,?_⟩
    change pick i (j.val+1)=s
    rw [e]
    have ex : ∃ t, onLine H K n i t := ⟨s,ls⟩
    simp only [pick,dif_pos ex]
    exact unique_start (by exact_mod_cast hH) (by exact_mod_cast np) ex.choose_spec ls
  refine ⟨S.finite_toSet.subset sub,(Set.ncard_le_ncard sub S.finite_toSet).trans ?_⟩
  rw [Set.ncard_coe_finset]
  apply Finset.card_image_le.trans
  simp [Fintype.card_prod]
  omega

#print axioms projective_line_bound
#print axioms start_injective
#print axioms start_eq_of_ratio
#print axioms finite_starts

end OMA.SemiMagicCubes.RowThreeSplitFiniteness
