import WholeSquareOuterSlopePrime

/-! Sharp height of full primitive grids from canonical ordinary slopes. -/
namespace OMA.SemiMagicCubes.WholeSquareOuterSlopeSharpGrid

open ResearchClaims PrimitiveRoots WholeSquareOuterSlopeGrid
open WholeSquareOuterSlopeCertificate WholeSquareOuterSlopePrime

private theorem cmp {H V N Z : ℤ} (x : Perimeter H V N Z) :
    4*(x.p-x.r)*x.A≤H*x.u ∧ (x.a-x.c)*(x.C-x.A)≤V*x.u ∧ x.v≤x.u := by
  let A : ℚ := x.A
  let C : ℚ := x.C
  let u : ℚ := x.u
  let v : ℚ := x.v
  let s : ℚ := (x.p:ℚ)/H
  let t : ℚ := (x.r:ℚ)/H
  let α : ℚ := (x.a:ℚ)/V
  let β : ℚ := (x.c:ℚ)/V
  have Hp : (0:ℚ)<H := by exact_mod_cast x.horiz.1.trans (x.horiz.2.1.trans x.horiz.2.2)
  have Vp : (0:ℚ)<V := by exact_mod_cast x.vert.1.trans (x.vert.2.1.trans x.vert.2.2)
  have Ap : 0<A := by dsimp [A]; exact_mod_cast x.Apos
  have ac : A<C := by dsimp [A,C]; exact_mod_cast x.AC
  have up : 0<u := by dsimp [u]; exact_mod_cast x.upos
  have vp : 0<v := by dsimp [v]; exact_mod_cast x.vpos
  have tp : 0<t := div_pos (by exact_mod_cast x.horiz.1) Hp
  have ts : t<s := (div_lt_div_iff_of_pos_right Hp).mpr (by exact_mod_cast x.horiz.2.1)
  have s1 : s<1 := (div_lt_one Hp).mpr (by exact_mod_cast x.horiz.2.2)
  have bp : 0<β := div_pos (by exact_mod_cast x.vert.1) Vp
  have o : u*quad A u=v*quad C v := by
    simpa [A,C,u,v,outer,quad,sub_eq_zero] using congrArg (fun z : ℤ => (z:ℚ)) x.o
  have h : s*u*quad A (s*u)=t*v*quad C (t*v) := by
    dsimp [s,t,A,C,u,v]
    unfold quad
    field_simp [Hp.ne']
    have hh := congrArg (fun z : ℤ => (z:ℚ)) x.h
    simp [scaledQuad] at hh
    linear_combination hh
  have f : (A+α*(C-A))^3-A^3=(A+u+β*(C+v-(A+u)))^3-(A+u)^3 := by
    dsimp [A,C,u,v,α,β]
    field_simp [Vp.ne']
    have ff := congrArg (fun z : ℤ => (z:ℚ)) x.f
    push_cast at ff
    linear_combination ff
  obtain ⟨e,g,i⟩ :=
    WholeSquareOuterSlopeCertifiedHeight.corner_inequalities Ap ac up vp tp ts s1 bp o h f
  constructor
  · have eq : (H:ℚ)*(s-t)=(x.p:ℚ)-x.r := by dsimp [s,t]; field_simp [Hp.ne']
    have hh := mul_le_mul_of_nonneg_left e Hp.le
    have main : 4*((x.p:ℚ)-x.r)*A≤(H:ℚ)*u := by linear_combination hh-4*A*eq
    dsimp [A,u] at main
    exact_mod_cast main
  constructor
  · have eq : (V:ℚ)*(α-β)=(x.a:ℚ)-x.c := by dsimp [α,β]; field_simp [Vp.ne']
    have hh := mul_le_mul_of_nonneg_left g Vp.le
    have main : ((x.a:ℚ)-x.c)*(C-A)≤(V:ℚ)*u := by linear_combination hh-(C-A)*eq
    dsimp [A,C,u] at main
    exact_mod_cast main
  · dsimp [u,v] at i
    exact_mod_cast i

theorem directional_bound {H V N Z : ℤ} (x : Perimeter H V N Z) (Np : 0<N) :
    4*Z≤59049*N*H^7*V^16 := by
  obtain ⟨A,C,u,v,p,r,a,c,ap,ac,up,vp,⟨rp,rt,ph⟩,⟨cp,ct,av⟩,prim,o,h,f,scale⟩ := x
  let x : Perimeter H V N Z :=
    ⟨A,C,u,v,p,r,a,c,ap,ac,up,vp,⟨rp,rt,ph⟩,⟨cp,ct,av⟩,prim,o,h,f,scale⟩
  have Hp := rp.trans (rt.trans ph)
  have Vp := cp.trans (ct.trans av)
  let d := p-r
  let e := a-c
  have dp : 0<d := sub_pos.mpr rt
  have ep : 0<e := sub_pos.mpr ct
  have dp' : 0<p-r := dp
  have ep' : 0≤a-c := ep.le
  have dH : d≤H := by dsimp [d]; omega
  have eV : e≤V := by dsimp [e]; omega
  have s0 : 0<r^2-r*H+H^2 := by
    nlinarith only [sq_nonneg (H-r),mul_pos rp Hp]
  have s1 : r^2-r*H+H^2≤H^2 := by
    nlinarith only [mul_nonneg rp.le (sub_nonneg.mpr (rt.trans ph).le)]
  have k1neg : K1 H r<0 := by
    unfold K1 sideFactor
    exact mul_neg_of_pos_of_neg rp (mul_neg_of_neg_of_pos (sub_neg.mpr (rt.trans ph)) s0)
  have k1 : ((K1 H r).natAbs:ℤ)≤H^4 := by
    rw [Int.natCast_natAbs,abs_of_neg k1neg]
    calc _ = r*(H-r)*(r^2-r*H+H^2) := by unfold K1 sideFactor; ring
      _ ≤ H*H*H^2 := by
        apply mul_le_mul _ s1 s0.le (by positivity)
        apply mul_le_mul (rt.trans ph).le (sub_le_self _ rp.le)
          (sub_nonneg.mpr (rt.trans ph).le) Hp.le
      _ = _ := by ring
  have k2p : 0<K2 H p r := by unfold K2; positivity
  have lav : 0<V-a := sub_pos.mpr av
  have lcv : 0<V-c := sub_pos.mpr (ct.trans av)
  have lqp : 0<LQ V a c := by unfold LQ; positivity
  have a0 : 0<a := cp.trans ct
  have rqp : 0<RQ a c := by unfold RQ; positivity
  have qbound {a b : ℤ} (ha : 0≤a) (hb : 0≤b) (hA : a≤V) (hB : b≤V) :
      a^2+a*b+b^2≤3*V^2 := by
    have m := mul_le_mul hA hB hb Vp.le
    nlinarith only [m,pow_le_pow_left₀ ha hA 2,pow_le_pow_left₀ hb hB 2]
  have lq : LQ V a c≤3*V^2 := qbound (by omega) (by omega) (by omega) (by omega)
  have rq : RQ a c≤3*V^2 := qbound (by omega) cp.le av.le (ct.trans av).le
  have nz : sharpBudget H V p r a c≠0 := by
    unfold sharpBudget
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero k1neg.ne k2p.ne')
      (pow_ne_zero _ ep.ne')) (pow_ne_zero _ lqp.ne')) (pow_ne_zero _ rqp.ne')
  have uv := Int.natAbs_le_of_dvd_ne_zero (sharp_dvd x k1neg.ne k2p.ne' lqp.ne' rqp.ne') nz
  have ui : (u.natAbs:ℤ)≤((sharpBudget H V p r a c).natAbs:ℤ) := by exact_mod_cast uv
  rw [Int.natAbs_of_nonneg up.le] at ui
  let S := 6561*H^6*V^12
  have Sp : 0≤S := by unfold S; positivity
  have ub : u≤S*d*e^4 := ui.trans (by
    unfold sharpBudget
    simp only [Int.natAbs_mul,Int.natAbs_pow,Nat.cast_mul,Nat.cast_pow,
      Int.natAbs_of_nonneg k2p.le,Int.natAbs_of_nonneg ep',
      Int.natAbs_of_nonneg lqp.le,Int.natAbs_of_nonneg rqp.le]
    change ((K1 H r).natAbs:ℤ)*K2 H p r*e^4*(LQ V a c)^4*(RQ a c)^2 ≤ S*d*e^4
    calc _ ≤ H^4*K2 H p r*e^4*(3*V^2)^4*(3*V^2)^2 := by gcongr <;> positivity
      _ = _ := by unfold S K2 d; ring)
  obtain ⟨Ab,Cb,vb⟩ := cmp x
  change 4*d*A≤H*u at Ab
  change e*(C-A)≤V*u at Cb
  change v≤u at vb
  have aa : 4*A≤S*H*V^4 := by
    apply le_of_mul_le_mul_left _ dp
    calc d*(4*A) = 4*d*A := by ring
      _ ≤ H*u := Ab
      _ ≤ H*(S*d*e^4) := mul_le_mul_of_nonneg_left ub Hp.le
      _ = d*(S*H*e^4) := by ring
      _ ≤ _ := by gcongr
  have cc : C-A≤S*H*V^4 := by
    apply le_of_mul_le_mul_left _ ep
    calc e*(C-A) ≤ V*u := Cb
      _ ≤ V*(S*d*e^4) := mul_le_mul_of_nonneg_left ub Vp.le
      _ = e*(S*d*V*e^3) := by ring
      _ ≤ e*(S*H*V*V^3) := by gcongr
      _ = _ := by ring
  have vv : v≤S*H*V^4 := vb.trans (ub.trans (by gcongr))
  have M : 4*(C+v)≤9*(S*H*V^4) := by linarith only [aa,cc,vv]
  calc
    4*Z ≤ 4*(N*(C+v)) := by gcongr
    _ = N*(4*(C+v)) := by ring
    _ ≤ N*(9*(S*H*V^4)) := mul_le_mul_of_nonneg_left M Np.le
    _ = _ := by unfold S; ring

private theorem denominators_pos (g : Grid ℤ) :
    0<horizontalDen g ∧ 0<verticalDen g ∧ 0<outerDen g := by
  have h := Nat.lcm_pos (rowSlope g 0).den_pos (rowSlope g 2).den_pos
  have v := Nat.lcm_pos (colSlope g 0).den_pos (colSlope g 2).den_pos
  exact ⟨h,v,Nat.lcm_pos h v⟩

theorem whole_grid_joint {g : Grid ℤ} (hg : SortedRootGrid g) (hp : Primitive g) :
    16*(g 2 2)^2≤59049^2*(outerDen g:ℤ)^2*((horizontalDen g:ℤ)*(verticalDen g:ℤ))^23 := by
  let gT : Grid ℤ := fun i j=>g j i
  have hT : SortedRootGrid gT := AxialSearch.transpose_grid hg
  have pT : Primitive gT := fun p pp h => hp p pp (fun i j => h j i)
  have h : horizontalDen gT=verticalDen g := rfl
  have v : verticalDen gT=horizontalDen g := rfl
  have n : outerDen gT=outerDen g := by unfold outerDen; rw [h,v,Nat.lcm_comm]
  obtain ⟨x⟩ := normalized_perimeter hg hp
  obtain ⟨y⟩ := normalized_perimeter hT pT
  have xp : (0:ℤ)<outerDen g := by exact_mod_cast (denominators_pos g).2.2
  have yp : (0:ℤ)<outerDen gT := by simpa [n] using xp
  have l := directional_bound x xp
  have r := directional_bound y yp
  rw [n,h,v] at r
  change 4*g 2 2≤_ at r
  have sq := mul_le_mul l r (by have := hg.2.1 2 2; positivity)
    (by have := (denominators_pos g).1; have := (denominators_pos g).2.1; positivity)
  linear_combination sq

theorem whole_grid_lcm {g : Grid ℤ} (hg : SortedRootGrid g) (hp : Primitive g) :
    4*g 2 2≤59049*(outerDen g:ℤ)^24 := by
  obtain ⟨h,v,n⟩ := denominators_pos g
  have HN : (horizontalDen g:ℤ)≤outerDen g := by
    exact_mod_cast Nat.le_of_dvd n (Nat.dvd_lcm_left (horizontalDen g) (verticalDen g))
  have VN : (verticalDen g:ℤ)≤outerDen g := by
    exact_mod_cast Nat.le_of_dvd n (Nat.dvd_lcm_right (horizontalDen g) (verticalDen g))
  have pow : (4*g 2 2)^2≤(59049*(outerDen g:ℤ)^24)^2 := calc
    _ = 16*(g 2 2)^2 := by ring
    _ ≤ _ := whole_grid_joint hg hp
    _ ≤ 59049^2*(outerDen g:ℤ)^2*((outerDen g:ℤ)*(outerDen g:ℤ))^23 := by gcongr
    _ = _ := by ring
  exact (sq_le_sq₀ (by have := hg.2.1 2 2; positivity) (by positivity)).mp pow

theorem whole_grid_product {g : Grid ℤ} (hg : SortedRootGrid g) (hp : Primitive g) :
    16*(g 2 2)^2≤59049^2*(outerProduct g:ℤ)^25 := by
  obtain ⟨h,v,n⟩ := denominators_pos g
  have hl : horizontalDen g ≤ (rowSlope g 0).den*(rowSlope g 2).den :=
    Nat.le_of_dvd (by positivity) (Nat.lcm_dvd_mul _ _)
  have vl : verticalDen g ≤ (colSlope g 0).den*(colSlope g 2).den :=
    Nat.le_of_dvd (by positivity) (Nat.lcm_dvd_mul _ _)
  have hv : horizontalDen g*verticalDen g≤outerProduct g := Nat.mul_le_mul hl vl
  have nq : outerDen g≤outerProduct g :=
    (Nat.le_of_dvd (Nat.mul_pos h v) (Nat.lcm_dvd_mul (horizontalDen g) (verticalDen g))).trans hv
  have hv' : (horizontalDen g:ℤ)*(verticalDen g:ℤ)≤outerProduct g := by exact_mod_cast hv
  have nq' : (outerDen g:ℤ)≤outerProduct g := by exact_mod_cast nq
  calc _ ≤ _ := whole_grid_joint hg hp
    _ ≤ 59049^2*(outerProduct g:ℤ)^2*(outerProduct g:ℤ)^23 := by gcongr
    _ = _ := by ring

/-- A subcritical denominator estimate uniform across all primitive grids gives an absolute box. -/
theorem global_height_of_uniform_n25 {K : ℤ}
    (uniform : ∀ g : Grid ℤ, SortedRootGrid g → Primitive g →
      (outerDen g:ℤ)^25≤K*g 2 2) :
    ∀ g : Grid ℤ, SortedRootGrid g → Primitive g →
      4*g 2 2≤59049*(59049*K)^24 := by
  intro g hg hp
  let Z := g 2 2
  let N : ℤ := outerDen g
  have zp : 0<Z := hg.2.1 2 2
  have np : 0<N := by
    change (0:ℤ)<(outerDen g:ℤ)
    exact_mod_cast (denominators_pos g).2.2
  have h : 4*Z≤59049*N^24 := whole_grid_lcm hg hp
  have e : (4*N)*Z≤(59049*K)*Z := calc
    _ = (4*Z)*N := by ring
    _ ≤ (59049*N^24)*N := mul_le_mul_of_nonneg_right h np.le
    _ = 59049*N^25 := by ring
    _ ≤ 59049*(K*Z) := mul_le_mul_of_nonneg_left (uniform g hg hp) (by decide)
    _ = _ := by ring
  have hn : 4*N≤59049*K := le_of_mul_le_mul_right e zp
  have hn' : N≤59049*K := by omega
  exact h.trans (by gcongr)

#print axioms directional_bound
#print axioms whole_grid_joint
#print axioms whole_grid_lcm
#print axioms whole_grid_product
#print axioms global_height_of_uniform_n25

end OMA.SemiMagicCubes.WholeSquareOuterSlopeSharpGrid
