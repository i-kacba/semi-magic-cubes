import WholeSquareProjectiveTransversalBudget
import WholeSquareCanonicalFibres

/-! Finiteness of the primitive slice with a bounded nonidentity coordinate
of the projective vector of all six transversal products. -/
namespace OMA.SemiMagicCubes.WholeSquareProjectiveTransversalFiniteness

open ResearchClaims WholeSquarePrimitiveFiniteness WholeSquareCanonicalPrimitive
open WholeSquareCanonicalAbelianIntegral WholeSquareCanonicalFibres WholeSquareProjectiveTransversalBudget
open WholeSquareProjectiveUniform (normalize normalize_inj)
open scoped BigOperators

abbrev Perm := Equiv.Perm (Fin 3)

/-- The gcd of all six transversal products. -/
def transversalContent (g : Grid ℤ) : ℕ :=
  Finset.univ.gcd (fun σ : Perm => (transProd g σ).natAbs)

/-- The coordinate of a transversal in the primitive integral projective vector. -/
def projectiveCoordinate (g : Grid ℤ) (σ : Perm) : ℤ :=
  transProd g σ / (transversalContent g : ℤ)

theorem content_dvd (g : Grid ℤ) (σ : Perm) : (transversalContent g : ℤ) ∣ transProd g σ :=
  Int.natCast_dvd.mpr (Finset.gcd_dvd (b:=σ) (Finset.mem_univ _))

private theorem product_pos {g : Grid ℤ} (pos : ∀ i j, 0<g i j) (σ : Perm) :
    0<transProd g σ := mul_pos (mul_pos (pos _ _) (pos _ _)) (pos _ _)

theorem content_pos {g : Grid ℤ} (pos : ∀ i j, 0<g i j) : 0<(transversalContent g:ℤ) := by
  exact_mod_cast Nat.pos_of_dvd_of_pos (Int.natCast_dvd.mp (content_dvd g 1))
    (Int.natAbs_pos.mpr (product_pos pos 1).ne')

private def reorder (g : Grid ℤ) (ρ κ : Perm) : Grid ℤ := fun i j => g (ρ i) (κ j)

private theorem reorder_product (g : Grid ℤ) (ρ κ τ : Perm) :
    transProd (reorder g ρ κ) τ = transProd g (κ * τ * ρ.symm) := by
  let f (i : Fin 3) := g i ((κ * τ * ρ.symm) i)
  have eq (i : Fin 3) : f (ρ i)=reorder g ρ κ i (τ i) := by
    simp [f,reorder,Equiv.Perm.mul_apply]
  simpa only [Fin.prod_univ_three,eq,transProd,f] using Equiv.prod_comp ρ f

private theorem additive {g : Grid ℤ} (hg : SortedRootGrid g) (i k j l : Fin 3) :
    (g i j)^3+(g k l)^3=(g i l)^3+(g k j)^3 := by
  have a := hg.2.2.2.2
  linear_combination a i j+a k l-a i l-a k j

private def smallRatios (B : ℤ) : Set ℚ :=
  (fun z : ℤ × ℤ => (z.1:ℚ)/z.2) '' (Set.Icc (1:ℤ) B ×ˢ Set.Icc (1:ℤ) B)

private theorem smallRatios_finite (B : ℤ) : (smallRatios B).Finite :=
  ((Set.finite_Icc _ _).prod (Set.finite_Icc _ _)).image _

private def ratioShapes (B : ℤ) : Set (ℚ × ℚ × ℚ) :=
  ⋃ r ∈ smallRatios B ∩ Set.Ioo 0 1,
    (fun p : ℚ × ℚ => (p.1,p.2,r*p.1*p.2)) '' fibre r

private theorem ratioShapes_finite (faltings : FibreFinite) (B : ℤ) :
    (ratioShapes B).Finite :=
  ((smallRatios_finite B).subset Set.inter_subset_left).biUnion fun r hr =>
    (faltings r hr.2.1 hr.2.2).image _

private structure Corner where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

private def denominator (z : ℚ × ℚ × ℚ) : ℕ :=
  z.1.den.lcm (z.2.1.den.lcm z.2.2.den)

private def integralCorner (z : ℚ × ℚ × ℚ) : Corner :=
  ⟨denominator z, (z.1*denominator z).num,
    (z.2.1*denominator z).num, (z.2.2*denominator z).num⟩

private theorem scaled_corner {t x y w : ℤ} (tp : 0<t)
    {z : ℚ × ℚ × ℚ} (zx : z.1=(x:ℚ)/t) (zy : z.2.1=(y:ℚ)/t) (zw : z.2.2=(w:ℚ)/t) :
    ∃ s : ℤ, 0<s ∧ t=s*(integralCorner z).a ∧ x=s*(integralCorner z).b ∧
      y=s*(integralCorner z).c ∧ w=s*(integralCorner z).d := by
  let a := denominator z
  have az : 0<a := Nat.lcm_pos z.1.den_pos (Nat.lcm_pos z.2.1.den_pos z.2.2.den_pos)
  have den_dvd {r : ℚ} {n : ℤ} (e : r=(n:ℚ)/t) : r.den ∣ t.natAbs := by
    rw [e,←Rat.divInt_eq_div]
    exact Int.natCast_dvd.mp (Rat.den_dvd _ _)
  have atd : a ∣ t.natAbs := Nat.lcm_dvd (den_dvd zx) (Nat.lcm_dvd (den_dvd zy) (den_dvd zw))
  obtain ⟨s,ts⟩ := Int.natCast_dvd.mpr atd
  have ap : (0:ℤ)<a := by exact_mod_cast az
  have sp : 0<s := pos_of_mul_pos_right (ts ▸ tp) ap.le
  have sc {r : ℚ} {n : ℤ} (e : r=(n:ℚ)/t) (dr : r.den ∣ a) : n=s*(r*a).num := by
    obtain ⟨k,ak⟩ := dr
    have ra : r*(a:ℚ) = ((r.num*(k:ℤ):ℤ):ℚ) := by
      rw [ak,Nat.cast_mul,←mul_assoc,Rat.mul_den_eq_num]
      push_cast
      rfl
    have nr : (r*a).num=r.num*(k:ℤ) := by rw [ra, Rat.num_intCast]
    rw [nr]
    apply Int.cast_injective (α:=ℚ)
    have tr := (div_eq_iff (by exact_mod_cast tp.ne')).mp e.symm
    have nt : (n:ℚ)=r*(t:ℚ) := tr
    rw [nt,ts]
    push_cast
    calc r*((a:ℚ)*(s:ℚ)) = (r*(a:ℚ))*(s:ℚ) := by ring
      _ = (s:ℚ)*((r.num*(k:ℤ):ℤ):ℚ) := by rw [ra,mul_comm]
      _ = _ := by push_cast; ring
  exact ⟨s,sp,ts.trans (mul_comm _ _),
    sc zx (Nat.dvd_lcm_left _ _),
    sc zy ((Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_right _ _)),
    sc zw ((Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_right _ _))⟩

private def goodCorners (B : ℤ) : Set Corner :=
  integralCorner '' ratioShapes B ∩ {p | 0<p.a ∧ p.a<p.b ∧ p.a<p.c ∧ 0<p.d}

private def cornerMultiple (p : Corner) : ℤ := p.a*p.b*p.c*p.d

private def ceiling (B : ℤ) (p : Corner) : ℤ :=
  (B*cornerMultiple p*(p.b^3-p.a^3)*(p.c^3-p.a^3))^3

private def unscale (ρ κ : Perm) (q : Grid ℚ) : Grid ℚ :=
  fun i j => q (ρ.symm i) (κ.symm j) / q (ρ.symm 0) (κ.symm 0)

private theorem inversion_exists :
    ∀ σ : Perm, σ≠1 → ∃ ρ : Perm, ρ 0<ρ 1 ∧ σ (ρ 1)<σ (ρ 0) := by decide

private theorem fixed_chart_cover (B : ℤ) {g : Grid ℤ} (hg : g ∈ candidates)
    {σ : Perm} (hσ : σ≠1) (cap : transProd g σ≤B*(transversalContent g:ℤ)) :
    ∃ ρ κ : Perm, ∃ p ∈ goodCorners B, ∃ q ∈ fixedChart p.a p.b p.c p.d (ceiling B p),
      unscale ρ κ q=normalize g := by
  obtain ⟨ρ,rr,cr⟩ := inversion_exists σ hσ
  let sw : Perm := Equiv.swap 0 1
  let κ := σ * ρ * sw
  let v := reorder g ρ κ
  let D : ℤ := transversalContent g
  have pos (i j : Fin 3) : 0<v i j := hg.1.2.1 _ _
  have gp : 0<D := content_pos hg.1.2.1
  have dv (τ : Perm) : D ∣ transProd v τ := by
    rw [reorder_product]
    exact content_dvd _ _
  have chosen : transProd v sw=transProd g σ := by
    rw [reorder_product]
    congr 1
    apply Equiv.ext
    intro i
    simp [κ,sw,Equiv.Perm.mul_apply]
  have k01 : κ 0<κ 1 := by
    simpa [κ,sw,Equiv.Perm.mul_apply] using cr
  have ab : v 0 0<v 0 1 := hg.1.2.2.1 _ k01
  have ac : v 0 0<v 1 0 := hg.1.2.2.2.1 _ rr
  have ad (i k j l : Fin 3) : (v i j)^3+(v k l)^3=(v i l)^3+(v k j)^3 :=
    additive hg.1 _ _ _ _
  have w (τ : Perm) := product_pos pos τ
  let a : ℚ := v 0 0
  let b : ℚ := v 0 1
  let c : ℚ := v 1 0
  let d : ℚ := v 1 1
  let r := a*d/(b*c)
  have qa : 0<a := by dsimp [a]; exact_mod_cast pos 0 0
  have qb : 0<b := by dsimp [b]; exact_mod_cast pos 0 1
  have qc : 0<c := by dsimp [c]; exact_mod_cast pos 1 0
  have qd : 0<d := by dsimp [d]; exact_mod_cast pos 1 1
  have qr := ordered_rectangle qa qb qc qd (by dsimp [a,b]; exact_mod_cast ab) (by dsimp [a,c]; exact_mod_cast ac)
    (show d^3+a^3=c^3+b^3 by dsimp [a,b,c,d]; exact_mod_cast ad 1 0 1 0)
  have swcap : transProd v sw≤B*D := chosen ▸ cap
  obtain ⟨m,hm⟩ := dv 1
  obtain ⟨n,hn⟩ := dv sw
  have mp : 0 < m := pos_of_mul_pos_right (hm ▸ w 1) gp.le
  have np : 0 < n := pos_of_mul_pos_right (hn ▸ w sw) gp.le
  have nB : n≤B := by
    apply (mul_le_mul_iff_right₀ gp).mp
    simpa only [hn,mul_comm] using swcap
  have rprod : r=(transProd v 1:ℚ)/(transProd v sw:ℚ) := by
    have e : (v 2 2:ℚ)≠0 := by exact_mod_cast (pos 2 2).ne'
    change a*d/(b*c)=((v 0 0*v 1 1*v 2 2:ℤ):ℚ)/((v 0 1*v 1 0*v 2 2:ℤ):ℚ)
    push_cast
    exact (mul_div_mul_right _ _ e).symm
  have rmn : r=(m:ℚ)/n := by
    rw [rprod,hm,hn]
    push_cast
    exact mul_div_mul_left _ _ (by exact_mod_cast gp.ne')
  have mn : m < n := by
    have rlt : (m:ℚ)/n<1 := by rw [←rmn]; exact qr.2.1
    exact_mod_cast (div_lt_one (show (0:ℚ)<n by exact_mod_cast np)).mp rlt
  let z : ℚ × ℚ × ℚ := (b/a,c/a,d/a)
  have zmem : z ∈ ratioShapes B := by
    refine Set.mem_iUnion₂.mpr ⟨r,⟨⟨(m,n),⟨⟨by omega,by omega⟩,⟨by omega,nB⟩⟩,rmn.symm⟩,
      qr.1,qr.2.1⟩, (b/a,c/a),qr.2.2,?_⟩
    change (b/a,c/a,r*(b/a)*(c/a))=(b/a,c/a,d/a)
    have e : r*(b/a)*(c/a)=d/a := by dsimp [r]; field_simp [qa.ne',qb.ne',qc.ne']
    rw [e]
  let p := integralCorner z
  obtain ⟨s,sp,sa,sb,sc,sd⟩ := scaled_corner (pos 0 0)
    (z:=z) (x:=v 0 1) (y:=v 1 0) (w:=v 1 1) rfl rfl rfl
  have ap : 0<p.a := pos_of_mul_pos_right (sa ▸ pos 0 0) sp.le
  have dp : 0<p.d := pos_of_mul_pos_right (sd ▸ pos 1 1) sp.le
  have a_b : p.a<p.b := (mul_lt_mul_iff_right₀ sp).mp (by rw [←sa,←sb]; exact ab)
  have a_c : p.a<p.c := (mul_lt_mul_iff_right₀ sp).mp (by rw [←sa,←sc]; exact ac)
  have bp := ap.trans a_b
  have cp := ap.trans a_c
  have lp : 0<cornerMultiple p := mul_pos (mul_pos (mul_pos ap bp) cp) dp
  have la : p.a∣cornerMultiple p := ⟨p.b*p.c*p.d,by unfold cornerMultiple; ring⟩
  have lb : p.b∣cornerMultiple p := ⟨p.a*p.c*p.d,by unfold cornerMultiple; ring⟩
  have lc : p.c∣cornerMultiple p := ⟨p.a*p.b*p.d,by unfold cornerMultiple; ring⟩
  have ld : p.d∣cornerMultiple p := ⟨p.a*p.b*p.c,by unfold cornerMultiple; ring⟩
  have row : (v 2 1)^3-(v 2 0)^3=(p.b^3-p.a^3)*s^3 := by
    have h := ad 2 0 1 0
    rw [sa,sb] at h
    linear_combination h
  have col : (v 1 2)^3-(v 0 2)^3=(p.c^3-p.a^3)*s^3 := by
    have h := ad 1 0 2 0
    rw [sa,sc] at h
    linear_combination h
  let q : Grid ℚ := fun i j => (v i j:ℚ)/s
  have qmem : q ∈ fixedChart p.a p.b p.c p.d (ceiling B p) :=
    grid_to_projective_chart pos gp sp lp bp cp a_b a_c sa sb sc sd la lb lc ld dv
      row col (ad 2 0 2 0) (show v 0 1*v 1 0*v 2 2≤B*D from swcap)
  refine ⟨ρ,κ,p,⟨⟨z,zmem,rfl⟩,ap,a_b,a_c,dp⟩,q,qmem,?_⟩
  funext i j
  simpa [unscale,q,v,reorder,WholeSquareProjectiveUniform.normalize] using
    div_div_div_cancel_right₀ (show (s:ℚ)≠0 by exact_mod_cast sp.ne') (g i j:ℚ) (g 0 0:ℚ)

/-- For each uniform bound B, only finitely many primitive sorted positive grids
have any nonidentity coordinate of their primitive projective transversal vector
at most B. The two geometric finiteness inputs are explicit hypotheses. -/
theorem finite_bounded_projective_nonidentity (curves : FibreFinite)
    (abelian : AbelianIntegralFiniteness) (B : ℤ) :
    {g ∈ candidates | ∃ σ : Perm, σ≠1 ∧ projectiveCoordinate g σ≤B}.Finite := by
  let S := {g ∈ candidates | ∃ σ : Perm, σ≠1 ∧ projectiveCoordinate g σ≤B}
  let charts := ⋃ o : Perm × Perm, ⋃ p ∈ goodCorners B,
    unscale o.1 o.2 '' fixedChart p.a p.b p.c p.d (ceiling B p)
  have fc : (goodCorners B).Finite :=
    ((ratioShapes_finite curves B).image _).subset Set.inter_subset_left
  have finite : charts.Finite := Set.finite_iUnion fun o => fc.biUnion fun p hp =>
    (finite_fixed_chart abelian p.d (ceiling B p) hp.2.1 hp.2.2.1 hp.2.2.2.1).image _
  apply Set.Finite.of_injOn (f:=normalize) (ht:=finite)
  · rintro g ⟨hg,σ,hσ,hcap⟩
    have gp := content_pos hg.1.2.1
    have h := mul_le_mul_of_nonneg_right hcap gp.le
    have cap : transProd g σ≤B*(transversalContent g:ℤ) := by
      simpa only [projectiveCoordinate,Int.ediv_mul_cancel (content_dvd g σ)] using h
    obtain ⟨ρ,κ,p,hp,q,hq,eq⟩ := fixed_chart_cover B hg hσ cap
    exact Set.mem_iUnion.mpr ⟨(ρ,κ),Set.mem_iUnion₂.mpr ⟨p,hp,q,hq,eq⟩⟩
  · exact normalize_inj.mono (show S ⊆ candidates from fun _ hg => hg.1)

#print axioms WholeSquareCanonicalFibres.ordered_rectangle
#print axioms WholeSquareCanonicalAbelianIntegral.branch_identity
#print axioms WholeSquareCanonicalAbelianIntegral.finite_fixed_chart
#print axioms WholeSquareProjectiveUniform.normalize_inj
#print axioms content_dvd
#print axioms inversion_exists
#print axioms fixed_chart_cover
#print axioms finite_bounded_projective_nonidentity
end OMA.SemiMagicCubes.WholeSquareProjectiveTransversalFiniteness
