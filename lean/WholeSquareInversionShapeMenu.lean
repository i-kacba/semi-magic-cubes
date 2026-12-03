import WholeSquareInversionShape

/-! Effective reconstruction once elliptic abscissae are supplied. -/
namespace OMA.SemiMagicCubes.WholeSquareInversionShapeMenu

open OMA.SemiMagicCubes.WholeSquareInversionShape
open ResearchClaims WholeSquarePrimitiveFiniteness
open WholeSquareCanonicalPrimitive (transProd)
open WholeSquareProjectiveTransversalFiniteness
open WholeSquareProjectiveSupportFiniteness (Supported)

theorem all_ratio_den_support {g : Grid ℤ} (hg : g ∈ candidates) (σ τ : Perm)
    {S : Finset ℕ} (support : Supported S (projectiveCoordinate g σ)) :
    ∀ p : ℕ, p.Prime → p ∣ ((transProd g τ:ℚ)/transProd g σ).den → p ∈ S := by
  let D : ℤ := transversalContent g
  have d0 : (D:ℚ)≠0 := by
    dsimp [D]
    exact_mod_cast (content_pos hg.1.2.1).ne'
  have scaled (ξ : Perm) : transProd g ξ=projectiveCoordinate g ξ*D :=
    (Int.ediv_mul_cancel (content_dvd g ξ)).symm
  have e : (transProd g τ:ℚ)/transProd g σ=
      (projectiveCoordinate g τ:ℚ)/projectiveCoordinate g σ := by
    rw [scaled τ,scaled σ]
    push_cast
    exact mul_div_mul_right _ _ d0
  intro p hp pd
  apply support p hp
  have d : (((projectiveCoordinate g τ:ℚ)/projectiveCoordinate g σ).den:ℤ) ∣
      projectiveCoordinate g σ := by
    rw [←Rat.divInt_eq_div]
    exact Rat.den_dvd _ _
  rw [e] at pd
  exact (Int.natCast_dvd_natCast.mpr pd).trans d

private theorem finite_quadratic (a b c : ℚ) (a0 : a≠0) :
    {x : ℚ | a*x^2+b*x+c=0}.Finite := by
  classical
  let Q : Set ℚ := {x | a*x^2+b*x+c=0}
  by_cases hn : Q.Nonempty
  · obtain ⟨x,hx⟩ := hn
    apply ((Set.finite_singleton (-b/a-x)).insert x).subset
    intro y hy
    have e : (y-x)*(a*(y+x)+b)=0 := by
      change a*y^2+b*y+c=0 at hy
      change a*x^2+b*x+c=0 at hx
      linear_combination hy-hx
    rcases mul_eq_zero.mp e with s|s
    · exact Set.mem_insert_iff.mpr (Or.inl (sub_eq_zero.mp s))
    · have h : y = -b/a-x := by
        apply (eq_sub_iff_add_eq).mpr
        apply (eq_div_iff a0).mpr
        linear_combination s
      exact Set.mem_insert_iff.mpr (Or.inr h)
  · have e := Set.not_nonempty_iff_eq_empty.mp hn
    change Q.Finite
    rw [e]
    exact Set.finite_empty

def physicalShapes (r : ℚ) : Set (ℚ × ℚ) :=
  {p | 1<p.1 ∧ 1<p.2 ∧ 1+(r*p.1*p.2)^3=p.1^3+p.2^3}

def cornerMark (r : ℚ) (useRatio : Bool) (p : ℚ × ℚ) : ℚ :=
  if useRatio then p.1/p.2 else r*p.1*p.2

private theorem finite_mark_fibre {r : ℚ} (r0 : r≠0) (mode : Bool) (w : ℚ) :
    {p ∈ physicalShapes r | cornerMark r mode p=w}.Finite := by
  let A := if mode then r^3 else 1
  let C := if mode then w^3 else (w/r)^3
  have A0 : A≠0 := by cases mode <;> simp [A,r0]
  apply Set.Finite.of_injOn (f:=fun p : ℚ × ℚ => p.1^3)
    (ht:=finite_quadratic A (-(1+w^3)) C A0)
  · rintro p ⟨⟨hp,hq,e⟩,mark⟩
    cases mode
    · change r*p.1*p.2=w at mark
      have q : (w/r)^3=p.1^3*p.2^3 := by
        rw [←mark]
        field_simp [r0]
      rw [mark] at e
      change 1*(p.1^3)^2+(-(1+w^3))*p.1^3+(w/r)^3=0
      rw [q]
      linear_combination -(p.1^3)*e
    · change p.1/p.2=w at mark
      have hq0 : p.2≠0 := (one_pos.trans hq).ne'
      have q : w^3*p.2^3=p.1^3 := by rw [←mark,div_pow,div_mul_cancel₀ _ (pow_ne_zero _ hq0)]
      change r^3*(p.1^3)^2+(-(1+w^3))*p.1^3+w^3=0
      linear_combination w^3*e+(1-r^3*p.1^3)*q
  · rintro p ⟨⟨hp,hq,e⟩,mark⟩ t ⟨⟨tp,tq,f⟩,tag⟩ eq
    have x : p.1=t.1 := (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).injective eq
    have m := mark.trans tag.symm
    apply Prod.ext x
    cases mode
    · change r*p.1*p.2=r*t.1*t.2 at m
      rw [x] at m
      exact mul_left_cancel₀ (mul_ne_zero r0 (one_pos.trans tp).ne') m
    · change p.1/p.2=t.1/t.2 at m
      rw [x] at m
      have y := (div_eq_div_iff (one_pos.trans hq).ne' (one_pos.trans tq).ne').mp m
      exact (mul_left_cancel₀ (one_pos.trans tp).ne' y).symm

/-- Each supplied elliptic abscissa yields at most two quadratic
reconstructions of the mark, and another quadratic in the corner cube. -/
theorem finite_shapes_from_abscissae {r : ℚ} (r0 : r≠0)
    {T : Set ℚ} (ht : T.Finite) :
    {p ∈ physicalShapes r | ∃ mode : Bool,
      cornerMark r mode p+1/cornerMark r mode p ∈ T}.Finite := by
  let M := ⋃ s ∈ T, {w : ℚ | 1*w^2+(-s)*w+1=0}
  have fm : M.Finite := ht.biUnion fun s _ => finite_quadratic 1 (-s) 1 one_ne_zero
  have f : (⋃ mode : Bool, ⋃ w ∈ M,
      {p ∈ physicalShapes r | cornerMark r mode p=w}).Finite :=
    Set.finite_iUnion fun mode => fm.biUnion fun w _ => finite_mark_fibre r0 mode w
  apply f.subset
  rintro p ⟨h,mode,hm⟩
  let w := cornerMark r mode p
  have p1 : p.1≠0 := (one_pos.trans h.1).ne'
  have p2 : p.2≠0 := (one_pos.trans h.2.1).ne'
  have w0 : w≠0 := by
    cases mode
    · exact mul_ne_zero (mul_ne_zero r0 p1) p2
    · exact div_ne_zero p1 p2
  have eq : 1*w^2+(-(w+1/w))*w+1=0 := by
    have z := recover_mark w0
    linear_combination z
  exact Set.mem_iUnion.mpr ⟨mode,Set.mem_iUnion₂.mpr
    ⟨w,Set.mem_iUnion₂.mpr ⟨w+1/w,hm,eq⟩,⟨h,rfl⟩⟩⟩

private theorem pos_num_repr {q : ℚ} (qpos : 0<q) :
    q=(q.num.natAbs:ℚ)/q.den := by
  have castc : (q.num.natAbs:ℤ)=q.num := Int.natAbs_of_nonneg (Rat.num_pos.mpr qpos).le
  have castq : (q.num.natAbs:ℚ)=(q.num:ℚ) := by
    calc
      (q.num.natAbs:ℚ) = ((q.num.natAbs:ℤ):ℚ) := (Int.cast_natCast _).symm
      _ = _ := congrArg (fun t : ℤ => (t:ℚ)) castc
  calc
    q = (q.num:ℚ)/q.den := (Rat.num_div_den q).symm
    _ = _ := by rw [castq]

/-- The two positive cubic gaps reduce by the same divisor of the fixed
branch discriminant. The residual numerators are coprime cubes. -/
theorem finite_twist_divisor {a b m n F G : ℕ} {q : ℚ}
    (cop : a.Coprime b) (mn : m ≤ n) (Gpos : 0 < G) (qpos : 0 < q)
    (gap₁ : F + b^3 = a^3) (gap₂ : G + n^3*b^3 = m^3*a^3)
    (ratio : (F:ℚ)/G=q^3) :
    ∃ k c d : ℕ, 0<k ∧ k ∣ n^3-m^3 ∧ c.Coprime d ∧ 0<d ∧
      q=(c:ℚ)/d ∧ F=k*c^3 ∧ G=k*d^3 := by
  let c := q.num.natAbs
  let d := q.den
  have cp : 0 < c := by
    change 0<q.num.natAbs
    exact Int.natAbs_pos.mpr (Rat.num_pos.mpr qpos).ne'
  have dc : (d:ℚ)≠0 := by exact_mod_cast q.den_ne_zero
  have repr : q=(c:ℚ)/d := pos_num_repr qpos
  have cross : F*d^3=G*c^3 := by
    rw [repr,div_pow,div_eq_div_iff (by exact_mod_cast Gpos.ne') (pow_ne_zero _ dc)] at ratio
    exact_mod_cast (ratio.trans (mul_comm _ _))
  have cpd : c.Coprime d := q.reduced
  have cpp : (c^3).Coprime (d^3) := (cpd.pow_left 3).pow_right 3
  have cdF : c^3 ∣ F :=
    cpp.dvd_of_dvd_mul_right ⟨G, cross.trans (mul_comm _ _)⟩
  obtain ⟨k, hk⟩ := cdF
  have kG : G=k*d^3 := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos cp 3)
    calc
      c^3*G = F*d^3 := (mul_comm _ _).trans cross.symm
      _ = c^3*(k*d^3) := by rw [hk,mul_assoc]
  have kp : 0<k := by
    by_contra! kn
    rw [Nat.eq_zero_of_le_zero kn,zero_mul] at kG
    omega
  have kdF : k ∣ F := ⟨c^3,hk.trans (mul_comm _ _)⟩
  have kdG : k ∣ G := ⟨d^3,kG⟩
  have gapcop : F.Coprime (b^3) := by
    have co : (F+b^3).Coprime (b^3) := gap₁.symm ▸ (cop.pow_left 3).pow_right 3
    rwa [show F+b^3=F+b^3*1 by simp, Nat.coprime_add_mul_left_left] at co
  have eq : G+(n^3-m^3)*b^3=m^3*F := by
    apply Nat.add_right_cancel (m := m^3*b^3)
    calc
      G+(n^3-m^3)*b^3+m^3*b^3 = G+((n^3-m^3)+m^3)*b^3 := by ring
      _ = m^3*a^3 := by rw [Nat.sub_add_cancel (Nat.pow_le_pow_left mn 3),gap₂]
      _ = m^3*F+m^3*b^3 := by rw [←gap₁,mul_add]
  have kd : k ∣ G+(n^3-m^3)*b^3 := eq ▸ dvd_mul_of_dvd_right kdF _
  exact ⟨k,c,d,kp,(gapcop.coprime_dvd_left kdF).dvd_of_dvd_mul_right
    ((Nat.dvd_add_right kdG).mp kd),cpd,q.den_pos,repr,hk.trans (mul_comm _ _),kG⟩

/-- Every physical shape enters a covering curve with coefficient among the
positive divisors of the difference of the denominator and numerator cubes. -/
theorem finite_twist_lift {r u v : ℚ} (rpos : 0<r) (rlt : r<1)
    (shape : (u,v) ∈ physicalShapes r) :
    let a := u.num.natAbs
    let b := u.den
    let m := r.num.natAbs
    let n := r.den
    ∃ k c d : ℕ, 0<k ∧ k ∣ n^3-m^3 ∧ 0<d ∧ c.Coprime d ∧
      b^3+k*c^3=a^3 ∧ n^3*b^3+k*d^3=m^3*a^3 ∧ v=(n:ℚ)*c/d := by
  dsimp only
  let a := u.num.natAbs
  let b := u.den
  let m := r.num.natAbs
  let n := r.den
  change ∃ k c d : ℕ, 0<k ∧ k ∣ n^3-m^3 ∧ 0<d ∧ c.Coprime d ∧
      b^3+k*c^3=a^3 ∧ n^3*b^3+k*d^3=m^3*a^3 ∧ v=(n:ℚ)*c/d
  obtain ⟨u1,v1,e⟩ := shape
  have ur : u=(a:ℚ)/b := pos_num_repr (one_pos.trans u1)
  have nr : r=(m:ℚ)/n := pos_num_repr rpos
  have bp : (0:ℚ)<b := by exact_mod_cast u.den_pos
  have np : (0:ℚ)<n := by exact_mod_cast r.den_pos
  have mn : m≤n := by
    rw [nr] at rlt
    have h := (div_lt_iff₀ np).mp rlt
    exact_mod_cast h.le.trans_eq (one_mul (n:ℚ))
  have ba : b≤a := by
    rw [ur] at u1
    have h := (lt_div_iff₀ bp).mp u1
    rw [one_mul] at h
    exact_mod_cast h.le
  have h := (physical_product rpos u1 v1 e).1
  rw [nr,ur,div_mul_div_comm] at h
  have cross := (lt_div_iff₀ (mul_pos np bp)).mp h
  rw [one_mul] at cross
  have crossN : n*b < m*a := by exact_mod_cast cross
  have ltN : n^3*b^3 < m^3*a^3 := by
    rw [←mul_pow,←mul_pow]
    exact Nat.pow_lt_pow_left crossN (by decide)
  let F := a^3-b^3
  let G := m^3*a^3-n^3*b^3
  have Gp : 0<G := Nat.sub_pos_of_lt ltN
  have f : F+b^3=a^3 := Nat.sub_add_cancel (Nat.pow_le_pow_left ba 3)
  have g : G+n^3*b^3=m^3*a^3 := Nat.sub_add_cancel ltN.le
  have fc := congrArg (fun t : ℕ => (t:ℚ)) f
  have gc := congrArg (fun t : ℕ => (t:ℚ)) g
  push_cast at fc gc
  have e' : 1+((m:ℚ)/n*((a:ℚ)/b)*v)^3=((a:ℚ)/b)^3+v^3 := by
    simpa only [nr,ur] using e
  field_simp [np.ne',bp.ne'] at e'
  have ratio : (F:ℚ)/G=(v/n)^3 := by
    field_simp [show (G:ℚ)≠0 by exact_mod_cast Gp.ne',np.ne']
    linear_combination -e'+(n:ℚ)^3*fc-v^3*gc
  obtain ⟨k,c,d,kp,kd,cp,dp,q,ef,eg⟩ :=
    finite_twist_divisor u.reduced mn Gp (div_pos (one_pos.trans v1) np) f g ratio
  refine ⟨k,c,d,kp,kd,dp,cp,?_,?_,?_⟩
  · rw [←ef,add_comm,f]
  · rw [←eg,add_comm,g]
  · have eq := (div_eq_div_iff np.ne' (by exact_mod_cast dp.ne')).mp q
    exact (eq_div_iff (by exact_mod_cast dp.ne')).mpr (eq.trans (mul_comm _ _))

#print axioms all_ratio_den_support
#print axioms finite_shapes_from_abscissae
#print axioms finite_twist_divisor
#print axioms finite_twist_lift

end OMA.SemiMagicCubes.WholeSquareInversionShapeMenu
