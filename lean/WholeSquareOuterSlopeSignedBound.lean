import WholeSquareOuterSlopeSignedGrid
import WholeSquareOuterSlopeSigned

/-! Exact signed coefficient budgets and the combined height of the two ninth-containing charts. -/
namespace OMA.SemiMagicCubes.WholeSquareOuterSlopeSignedBound

open ResearchClaims PrimitiveRoots WholeSquareOuterSlopeCharts WholeSquareOuterSlopeSignedGrid
open WholeSquareOuterSlopeCertificate WholeSquareOuterSlopePrime WholeSquareOuterSlopeSigned

private theorem abs_bounds (H p r : ℤ) (Hp : 0 ≤ H) :
    let S := H+|p|+|r|
    |r| ≤ S ∧ |r-H| ≤ S ∧ |p-r| ≤ S ∧ H ≤ S := by
  intro S
  refine ⟨?_,?_,?_,?_⟩
  · dsimp [S]; linarith only [Hp, abs_nonneg p]
  · have h := abs_sub r H
    rw [abs_of_nonneg Hp] at h
    dsimp [S]; linarith only [h, abs_nonneg p]
  · have h := abs_sub p r
    dsimp [S]; linarith only [h,Hp]
  · dsimp [S]; linarith only [abs_nonneg p,abs_nonneg r]

private theorem quad_pos {a b : ℤ} (h : a≠b) : 0 < a^2+a*b+b^2 := by
  have p := sq_pos_of_ne_zero (sub_ne_zero.mpr h)
  nlinarith only [p, sq_nonneg (a+b)]

private theorem quad_le {a b N : ℤ} (Np : 0≤N) (ha : |a|≤N) (hb : |b|≤N) :
    a^2+a*b+b^2≤3*N^2 := by
  have ab : a*b≤N^2 := calc
    _ ≤ |a| * |b| := by rw [←abs_mul]; exact le_abs_self _
    _ ≤ N*N := mul_le_mul ha hb (abs_nonneg _) Np
    _ = _ := by ring
  have aa := pow_le_pow_left₀ (abs_nonneg a) ha 2
  have bb := pow_le_pow_left₀ (abs_nonneg b) hb 2
  rw [sq_abs] at aa bb
  linarith only [ab,aa,bb]

def hDelta (g : Grid ℤ) (e f : Axis) : ℤ := |hNum g e f 0-hNum g e f 2|
def vDelta (g : Grid ℤ) (e f : Axis) : ℤ := |vNum g e f 0-vNum g e f 2|

def directionalCost (g : Grid ℤ) (e f : Axis) : ℤ :=
  let H : ℤ := hDen g e f
  let V : ℤ := vDen g e f
  let S := hCost g e f
  let T := vCost g e f
  let d := hDelta g e f
  let t := vDelta g e f
  6561*S^4*T^12*(2*S^3*(t^4+V*t^3)+H^2*d*(T*t^3+t^4))

set_option maxHeartbeats 600000 in
private theorem archimedean {g : Grid ℤ} {e f : Axis} (hg : SortedRootGrid g)
    (x : Frame g e f) :
    let H : ℤ := hDen g e f
    let V : ℤ := vDen g e f
    let S := H+|x.d.p|+|x.d.r|
    let T := V+|x.d.a|+|x.d.c|
    x.d.A*H^2*|x.d.p-x.d.r|≤2*S^3*x.d.u ∧
    |x.d.a-x.d.c| *(x.d.C-x.d.A)≤V*x.d.A+T*x.d.u ∧ x.d.v≤x.d.u := by
  intro H V S T
  let A : ℚ := x.d.A
  let C : ℚ := x.d.C
  let u : ℚ := x.d.u
  let v : ℚ := x.d.v
  let s : ℚ := (x.d.p:ℚ)/H
  let t : ℚ := (x.d.r:ℚ)/H
  let α : ℚ := (x.d.a:ℚ)/V
  let β : ℚ := (x.d.c:ℚ)/V
  let E : ℚ := (g (e 1) (f 0):ℚ)/mass g e f
  let F : ℚ := (g (e 1) (f 2):ℚ)/mass g e f
  have Hp : (0:ℚ)<H := by
    change (0:ℚ)<((hDen g e f:ℤ):ℚ)
    exact_mod_cast hDen_pos g e f
  have Vp : (0:ℚ)<V := by
    change (0:ℚ)<((vDen g e f:ℤ):ℚ)
    exact_mod_cast vDen_pos g e f
  have mp : (0:ℚ)< mass g e f := by exact_mod_cast x.mp
  have ap : 0<A := by dsimp [A]; exact_mod_cast x.d.Apos
  have ac : A<C := by dsimp [A,C]; exact_mod_cast x.d.AC
  have up : 0<u := by dsimp [u]; exact_mod_cast x.d.upos
  have vp : 0<v := by dsimp [v]; exact_mod_cast x.d.vpos
  have ep : 0<E := div_pos (by exact_mod_cast hg.2.1 (e 1) (f 0)) mp
  have o : u*quad A u=v*quad C v := by
    simpa [A,C,u,v,outer,quad,sub_eq_zero] using congrArg (fun z : ℤ => (z:ℚ)) x.d.o
  have h : s*u*quad A (s*u)=t*v*quad C (t*v) := by
    dsimp [s,t,A,C,u,v]
    unfold quad
    field_simp [Hp.ne']
    have hh := congrArg (fun z : ℤ => (z:ℚ)) x.d.h
    simp [scaledQuad] at hh
    linear_combination hh
  have left : E=A+α*(C-A) := by
    dsimp [E,A,C,α]
    field_simp [mp.ne',Vp.ne']
    have eq := congrArg (fun z : ℤ => (z:ℚ)) x.v10
    push_cast at eq
    linear_combination -eq
  have right : F=A+u+β*(C+v-(A+u)) := by
    dsimp [F,A,C,u,v,β]
    field_simp [mp.ne',Vp.ne']
    have eq := congrArg (fun z : ℤ => (z:ℚ)) x.v12
    push_cast at eq
    linear_combination -eq
  have f : F^3-E^3=(A+u)^3-A^3 := by
    rw [left,right]
    dsimp [A,C,u,v,α,β]
    field_simp [Vp.ne']
    have ff := congrArg (fun z : ℤ => (z:ℚ)) x.d.f
    push_cast at ff
    linear_combination -ff
  obtain ⟨hor,vu⟩ := signed_horizontal ap ac up vp o h
  have vert := signed_vertical ap ac up vp.le vu ep left right f
  have sh : (S:ℚ)/(H:ℚ)=1+|s|+|t| := by
    dsimp [S,s,t]
    push_cast
    rw [abs_div,abs_div,abs_of_pos Hp,add_div,add_div,div_self Hp.ne']
  have hor' : A*(H:ℚ)^2*|(x.d.p:ℚ)-x.d.r| ≤2*(S:ℚ)^3*u := by
    rw [←sh, show s-t=((x.d.p:ℚ)-x.d.r)/(H:ℚ) by dsimp [s,t]; rw [sub_div],
      abs_div,abs_of_pos Hp] at hor
    have lhs : A*(H:ℚ)^2*|(x.d.p:ℚ)-x.d.r| =
        (A*(|(x.d.p:ℚ)-x.d.r| / (H:ℚ)))*(H:ℚ)^3 := by
      field_simp [Hp.ne']
    have rhs : 2*(S:ℚ)^3*u = (2*((S:ℚ)/(H:ℚ))^3*u)*(H:ℚ)^3 := by
      field_simp [Hp.ne']
    rw [lhs,rhs]
    exact mul_le_mul_of_nonneg_right hor (show 0≤(H:ℚ)^3 by positivity)
  have vert' : |(x.d.a:ℚ)-x.d.c| *(C-A)≤(V:ℚ)*A+(T:ℚ)*u := by
    rw [show α-β=((x.d.a:ℚ)-x.d.c)/(V:ℚ) by dsimp [α,β]; rw [sub_div],
      abs_div,abs_div,abs_of_pos Vp] at vert
    have hv : |(x.d.a:ℚ)-x.d.c| *(C-A)≤(V:ℚ)*A+((V:ℚ)+|(x.d.c:ℚ)|)*u := by
      have lhs : |(x.d.a:ℚ)-x.d.c| *(C-A) =
          (V:ℚ)*(|(x.d.a:ℚ)-x.d.c| / (V:ℚ)*(C-A)) := by
        field_simp [Vp.ne']
      have rhs : (V:ℚ)*A+((V:ℚ)+|(x.d.c:ℚ)|)*u =
          (V:ℚ)*(A+(1+|(x.d.c:ℚ)| / (V:ℚ))*u) := by
        field_simp [Vp.ne']
      rw [lhs,rhs]
      exact mul_le_mul_of_nonneg_left vert Vp.le
    apply hv.trans
    have e : (V:ℚ)+|(x.d.c:ℚ)| ≤ (T:ℚ) := by
      dsimp [T]; push_cast
      linarith only [abs_nonneg (x.d.a:ℚ)]
    gcongr
  exact ⟨by dsimp [A,u] at hor'; exact_mod_cast hor',
    by dsimp [A,C,u] at vert'; exact_mod_cast vert',
    by dsimp [u,v] at vu; exact_mod_cast vu⟩

private theorem combine_directional {A C u v H V S T d t L : ℤ}
    (Hp : 0 < H) (Vp : 0 < V) (Sp : 0 < S) (Tp : 0 < T)
    (dp : 0 < d) (tp : 0 < t)
    (ub : u≤L*H^2*d*t^4)
    (hA : A*H^2*d≤2*S^3*u)
    (hC : t*(C-A)≤V*A+T*u) (hv : v≤u) :
    C+v ≤ L*(2*S^3*(t^4+V*t^3)+H^2*d*(T*t^3+t^4)) := by
  have ab : A≤2*L*S^3*t^4 := by
    apply le_of_mul_le_mul_right _ (show 0<H^2*d by positivity)
    calc
      A*(H^2*d) = A*H^2*d := by ring
      _ ≤ 2*S^3*u := hA
      _ ≤ 2*S^3*(L*H^2*d*t^4) := by gcongr
      _ = _ := by ring
  have cb : C-A≤L*(2*V*S^3*t^3+T*H^2*d*t^3) := by
    apply le_of_mul_le_mul_left _ tp
    calc
      t*(C-A) ≤ V*A+T*u := hC
      _ ≤ V*(2*L*S^3*t^4)+T*(L*H^2*d*t^4) := by gcongr
      _ = _ := by ring
  have vb := hv.trans ub
  linear_combination ab+cb+vb

set_option maxHeartbeats 1000000 in
theorem directional_corner {g : Grid ℤ} {e f : Axis} (hg : SortedRootGrid g) (x : Frame g e f) :
    x.d.C+x.d.v ≤ directionalCost g e f := by
  let H : ℤ := hDen g e f
  let V : ℤ := vDen g e f
  let S := H+|x.d.p|+|x.d.r|
  let T := V+|x.d.a|+|x.d.c|
  let d := |x.d.p-x.d.r|
  let t := |x.d.a-x.d.c|
  have Hp : 0<H := by
    change (0:ℤ)<(hDen g e f:ℤ)
    exact_mod_cast hDen_pos g e f
  have Vp : 0<V := by
    change (0:ℤ)<(vDen g e f:ℤ)
    exact_mod_cast vDen_pos g e f
  obtain ⟨rS,rHS,dS,HS⟩ := abs_bounds H x.d.p x.d.r Hp.le
  obtain ⟨cT,cVT,tT,VT⟩ := abs_bounds V x.d.a x.d.c Vp.le
  have Sp := Hp.trans_le HS
  have Tp := Vp.trans_le VT
  have dp : 0<d := abs_pos.mpr (sub_ne_zero.mpr x.pr)
  have tp : 0<t := abs_pos.mpr (sub_ne_zero.mpr x.ac)
  have ati : |x.d.a|≤T := by dsimp [T]; linarith only [Vp,abs_nonneg x.d.c]
  have avt : |V-x.d.a|≤T := by
    have h := abs_sub V x.d.a
    rw [abs_of_pos Vp] at h
    dsimp [T]; linarith only [h,abs_nonneg x.d.c]
  have cvt : |V-x.d.c|≤T := by rwa [abs_sub_comm]
  have lqp : 0<LQ V x.d.a x.d.c := quad_pos (by intro h; apply x.ac; linarith only [h])
  have rqp : 0<RQ x.d.a x.d.c := quad_pos x.ac
  have lqb : LQ V x.d.a x.d.c≤3*T^2 := quad_le Tp.le avt cvt
  have rqb : RQ x.d.a x.d.c≤3*T^2 := quad_le Tp.le ati cT
  have qkp : 0<x.d.r^2-x.d.r*H+H^2 := by
    nlinarith only [sq_nonneg (x.d.r-H),sq_nonneg x.d.r,sq_pos_of_ne_zero Hp.ne']
  have k1z : K1 H x.d.r≠0 := by
    unfold K1 sideFactor
    exact mul_ne_zero x.r0 (mul_ne_zero (sub_ne_zero.mpr x.rh) qkp.ne')
  have k1b : |K1 H x.d.r|≤S^4 := by
    have h : (H+|x.d.r|)^2≤S^2 := by
      apply pow_le_pow_left₀ (by positivity)
      dsimp [S]; linarith only [abs_nonneg x.d.p]
    have q : x.d.r^2-x.d.r*H+H^2≤S^2 := by
      rcases le_total 0 x.d.r with rp|rn
      · rw [abs_of_nonneg rp] at h
        nlinarith only [h,mul_nonneg rp Hp.le]
      · rw [abs_of_nonpos rn] at h
        nlinarith only [h,mul_nonneg (neg_nonneg.mpr rn) Hp.le]
    unfold K1 sideFactor
    rw [abs_mul,abs_mul,abs_of_pos qkp]
    calc
      _ ≤ S*(S*S^2) := by gcongr
      _ = S^4 := by ring
  have k2 : |K2 H x.d.p x.d.r|=9*H^2*d := by
    unfold K2
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤9*H^2)]
  have k2z : K2 H x.d.p x.d.r≠0 := by
    unfold K2
    exact mul_ne_zero (mul_ne_zero (by decide) (pow_ne_zero _ Hp.ne')) (sub_ne_zero.mpr x.pr)
  let L := 6561*S^4*T^12
  have Lp : 0<L := by dsimp [L]; positivity
  have UB : x.d.u≤L*H^2*d*t^4 := by
    let B := sharpBudget H V x.d.p x.d.r x.d.a x.d.c
    have Bz : B≠0 :=
      mul_ne_zero (mul_ne_zero
        (mul_ne_zero (mul_ne_zero k1z k2z) (pow_ne_zero 4 (sub_ne_zero.mpr x.ac)))
        (pow_ne_zero 4 lqp.ne')) (pow_ne_zero 2 rqp.ne')
    have h := Int.natAbs_le_of_dvd_ne_zero
      (signed_sharp_dvd x.d (sub_ne_zero.mpr x.ac) k1z k2z lqp.ne' rqp.ne') Bz
    have v : (x.d.u.natAbs:ℤ)≤(B.natAbs:ℤ) := by exact_mod_cast h
    rw [Int.natAbs_of_nonneg x.d.upos.le,Int.natCast_natAbs] at v
    refine v.trans ?_
    dsimp [B]
    unfold sharpBudget
    simp only [abs_mul,abs_pow,k2,abs_of_pos lqp,abs_of_pos rqp]
    change |K1 H x.d.r| *(9*H^2*d)*t^4*(LQ V x.d.a x.d.c)^4*(RQ x.d.a x.d.c)^2 ≤ _
    calc
      _ ≤ S^4*(9*H^2*d)*t^4*(3*T^2)^4*(3*T^2)^2 := by gcongr
      _ = _ := by dsimp [L]; ring
  obtain ⟨hA,hC,hv⟩ := archimedean hg x
  have eq : directionalCost g e f =
      L*(2*S^3*(t^4+V*t^3)+H^2*d*(T*t^3+t^4)) := by
    dsimp [directionalCost,L,S,T,H,V,d,t,hCost,vCost,hDelta,vDelta]
    rw [x.p0,x.p2,x.a0,x.a2]
  rw [eq]
  exact combine_directional Hp Vp Sp Tp dp tp UB hA hC hv

theorem hCost_pos (g : Grid ℤ) (e f : Axis) : 0 < hCost g e f := by
  have h : (0:ℤ)<(hDen g e f:ℤ) := by exact_mod_cast hDen_pos g e f
  unfold hCost
  positivity

theorem vCost_pos (g : Grid ℤ) (e f : Axis) : 0 < vCost g e f := by
  have h : (0:ℤ)<(vDen g e f:ℤ) := by exact_mod_cast vDen_pos g e f
  unfold vCost
  positivity

theorem directionalCost_delta_le (g : Grid ℤ) (e f : Axis) :
    directionalCost g e f ≤ 39366*hCost g e f^7*vCost g e f^13*vDelta g e f^3 := by
  let H : ℤ := hDen g e f
  let V : ℤ := vDen g e f
  let S := hCost g e f
  let T := vCost g e f
  let d := hDelta g e f
  let t := vDelta g e f
  have Hp : 0≤H := Int.natCast_nonneg _
  have Vp : 0≤V := Int.natCast_nonneg _
  obtain ⟨_,_,hd,hH⟩ := abs_bounds H (hNum g e f 0) (hNum g e f 2) Hp
  obtain ⟨_,_,ht,hV⟩ := abs_bounds V (vNum g e f 0) (vNum g e f 2) Vp
  have dS : d≤S := hd
  have HS : H≤S := hH
  have tT : t≤T := ht
  have VT : V≤T := hV
  have d0 : 0≤d := abs_nonneg _
  have t0 : 0≤t := abs_nonneg _
  have S0 : 0≤S := Hp.trans HS
  have T0 : 0≤T := Vp.trans VT
  change 6561*S^4*T^12*(2*S^3*(t^4+V*t^3)+H^2*d*(T*t^3+t^4))≤39366*S^7*T^13*t^3
  calc
    _ = 6561*S^4*T^12*t^3*(2*S^3*(t+V)+H^2*d*(T+t)) := by ring
    _ ≤ 6561*S^4*T^12*t^3*(2*S^3*(T+T)+S^2*S*(T+T)) := by gcongr
    _ = _ := by ring

theorem directionalCost_le (g : Grid ℤ) (e f : Axis) :
    directionalCost g e f ≤ 39366*hCost g e f^7*vCost g e f^16 := by
  have Vp : (0:ℤ)≤vDen g e f := Int.natCast_nonneg _
  have h : vDelta g e f≤vCost g e f :=
    (abs_bounds _ (vNum g e f 0) (vNum g e f 2) Vp).2.2.1
  have t : 0≤vDelta g e f := abs_nonneg _
  have S := hCost_pos g e f
  have T := vCost_pos g e f
  calc
    _ ≤ 39366*hCost g e f^7*vCost g e f^13*vDelta g e f^3 := directionalCost_delta_le g e f
    _ ≤ 39366*hCost g e f^7*vCost g e f^13*vCost g e f^3 := by gcongr
    _ = _ := by ring

/-- The slopes in the two directions are exchanged by transposition. -/
def transpose (g : Grid ℤ) : Grid ℤ := fun i j => g j i

private theorem mass_transpose (g : Grid ℤ) (e f : Axis) :
    mass (transpose g) f e=mass g e f := by
  have dv (q : Grid ℤ) (i j : Fin 3) : content (transpose q) j i ∣ content q i j := by
    unfold content
    apply Finset.dvd_gcd
    rintro ⟨i',j'⟩ ij
    have mem := (Finset.mem_filter.mp ij).2
    exact Int.natCast_dvd.mp (content_dvd (transpose q) mem.2 mem.1)
  have eql : content (transpose g) (f 1) (e 1)=content g (e 1) (f 1) :=
    Nat.dvd_antisymm (dv g _ _) (dv (transpose g) _ _)
  simp only [mass,eql]

private theorem corner_exact {g : Grid ℤ} (hg : SortedRootGrid g) {e f : Axis}
    (he : Valid e) (hf : Valid f) :
    g (e 2) (f 2) ≤ mass g e f*directionalCost g e f := by
  obtain ⟨x⟩ := signed_frame hg he hf
  rw [←x.c22]
  exact mul_le_mul_of_nonneg_left (directional_corner hg x) x.mp.le

theorem corner_joint {g : Grid ℤ} (hg : SortedRootGrid g) {e f : Axis}
    (he : Valid e) (hf : Valid f) :
    (g (e 2) (f 2))^2≤(mass g e f)^2*
      (directionalCost g e f*directionalCost (transpose g) f e) := by
  have h := corner_exact hg he hf
  have t := corner_exact (AxialSearch.transpose_grid hg) hf he
  change g (e 2) (f 2) ≤ mass (transpose g) f e*directionalCost (transpose g) f e at t
  rw [mass_transpose g] at t
  have k := (hg.2.1 (e 2) (f 2)).le
  have p := mul_le_mul h t k (k.trans h)
  linear_combination p

def exactJointBudget (g : Grid ℤ) : ℤ :=
  (directionalCost g low low*directionalCost (transpose g) low low)*
    (directionalCost g high high*directionalCost (transpose g) high high)

/-- The upper chart bounds the shared ninth root, its actual largest corner.
Multiplication with the lower chart preserves the unused part of the ninth root. -/
theorem whole_grid_exact_quotient {g : Grid ℤ} (hg : SortedRootGrid g) (hp : Primitive g) :
    ∃ q : ℤ, 0<q ∧ g 1 1=mass g low low*mass g high high*q ∧
      (g 2 2)^2*q^2≤exactJointBudget g := by
  let m := mass g low low*mass g high high
  have dv : m∣g 1 1 := by
    dsimp [m,mass]
    rw [low1,high1,←Nat.cast_mul]
    exact Int.natCast_dvd.mpr (ninth_product hg hp)
  obtain ⟨q,hq⟩ := dv
  have ep : 0 < m*q := hq ▸ hg.2.1 1 1
  have m0 : 0 ≤ m := by unfold m mass; positivity
  have qp : 0<q := pos_of_mul_pos_right ep m0
  have mp : 0 < m := pos_of_mul_pos_left ep qp.le
  refine ⟨q,qp,hq,?_⟩
  have h := corner_joint hg (e:=low) (f:=low) (Or.inl rfl) (Or.inl rfl)
  have t := corner_joint hg (e:=high) (f:=high) (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl))
  simp only [low2] at h
  simp only [high2] at t
  have r := mul_le_mul h t (sq_nonneg _) ((sq_nonneg _).trans h)
  apply le_of_mul_le_mul_left _ (pow_pos mp 2)
  calc
    m^2*((g 2 2)^2*q^2) = (g 2 2)^2*(g 1 1)^2 := by rw [hq]; ring
    _ ≤ m^2*exactJointBudget g := by
      unfold m exactJointBudget
      linear_combination r

theorem whole_grid_exact_product {g : Grid ℤ} (hg : SortedRootGrid g) (hp : Primitive g) :
    (g 2 2)^2≤exactJointBudget g := by
  obtain ⟨q,qp,_,h⟩ := whole_grid_exact_quotient hg hp
  have one : 1≤q^2 := by nlinarith only [sq_nonneg (q-1),show 1≤q by omega]
  have e : (g 2 2)^2≤(g 2 2)^2*q^2 := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left one (sq_nonneg (g 2 2))
  exact e.trans h

/-- Using the ninth root as the corner bound eliminates the extrapolation factor. -/
theorem whole_grid_shared_corner_height {g : Grid ℤ} (hg : SortedRootGrid g) (hp : Primitive g) :
    (g 2 2)^2≤(39366:ℤ)^4*(chartBudget g low low)^23*(chartBudget g high high)^23 := by
  let S := hCost g low low
  let T := vCost g low low
  let U := hCost g high high
  let V := vCost g high high
  have S0 : 0<S := hCost_pos g low low
  have T0 : 0<T := vCost_pos g low low
  have U0 : 0<U := hCost_pos g high high
  have V0 : 0<V := vCost_pos g high high
  have h0 := directionalCost_le g low low
  have h0' := directionalCost_le (transpose g) low low
  have h2 := directionalCost_le g high high
  have h2' := directionalCost_le (transpose g) high high
  change directionalCost g low low≤39366*S^7*T^16 at h0
  change directionalCost (transpose g) low low≤39366*T^7*S^16 at h0'
  change directionalCost g high high≤39366*U^7*V^16 at h2
  change directionalCost (transpose g) high high≤39366*V^7*U^16 at h2'
  have cost_nonneg (q : Grid ℤ) (e f : Axis) : 0≤directionalCost q e f := by
    have h := hCost_pos q e f
    have v := vCost_pos q e f
    unfold directionalCost hDelta vDelta
    positivity
  calc
    _ ≤ exactJointBudget g := whole_grid_exact_product hg hp
    _ ≤ (39366*S^7*T^16*(39366*T^7*S^16))*(39366*U^7*V^16*(39366*V^7*U^16)) := by
      unfold exactJointBudget
      have := cost_nonneg g low low
      have := cost_nonneg g high high
      have := cost_nonneg (transpose g) low low
      have := cost_nonneg (transpose g) high high
      gcongr
    _ = _ := by change _=(39366:ℤ)^4*(S*T)^23*(U*V)^23; ring

/-- Requested uniform coefficient exponents for the two signed orderings. -/
theorem whole_grid_signed_height {g : Grid ℤ} (hg : SortedRootGrid g) (hp : Primitive g) :
    (g 2 2)^2≤(39366*157464:ℤ)^2*(chartBudget g low low)^23*
      (chartBudget g high high)^25 := by
  have h : 0<chartBudget g low low := mul_pos (hCost_pos g low low) (vCost_pos g low low)
  have k : 0<chartBudget g high high := mul_pos (hCost_pos g high high) (vCost_pos g high high)
  have k1 : 1≤chartBudget g high high := by omega
  calc
    _ ≤ (39366:ℤ)^4*(chartBudget g low low)^23*(chartBudget g high high)^23 :=
      whole_grid_shared_corner_height hg hp
    _ ≤ _ := by
      have a : (39366:ℤ)^4≤(39366*157464:ℤ)^2 := by decide
      have b : (chartBudget g high high)^23≤(chartBudget g high high)^25 :=
        pow_le_pow_right₀ k1 (by decide)
      gcongr

theorem height_of_exact_product_cap {g : Grid ℤ} (hg : SortedRootGrid g) (hp : Primitive g)
    {K : ℤ} (cap : exactJointBudget g≤K*g 2 2) : g 2 2≤K := by
  apply le_of_mul_le_mul_right _ (hg.2.1 2 2)
  calc
    g 2 2*g 2 2 = (g 2 2)^2 := by ring
    _ ≤ _ := (whole_grid_exact_product hg hp).trans cap

theorem height_of_exact_quotient_cap {g : Grid ℤ} (hg : SortedRootGrid g) (hp : Primitive g)
    {q K : ℤ} (hq : g 1 1=mass g low low*mass g high high*q)
    (cap : exactJointBudget g≤K*g 2 2*q^2) : g 2 2≤K := by
  obtain ⟨r,rp,hr,bound⟩ := whole_grid_exact_quotient hg hp
  have mn : mass g low low*mass g high high≠0 := by
    intro eq
    rw [eq,zero_mul] at hr
    exact (hg.2.1 1 1).ne' hr
  have same := mul_left_cancel₀ mn (hr.symm.trans hq)
  subst r
  apply le_of_mul_le_mul_right _ (mul_pos (hg.2.1 2 2) (pow_pos rp 2))
  calc
    g 2 2*(g 2 2*q^2) = (g 2 2)^2*q^2 := by ring
    _ ≤ _ := bound.trans cap
    _ = _ := by ring

#print axioms corner_joint
#print axioms directional_corner
#print axioms directionalCost_delta_le
#print axioms directionalCost_le
#print axioms whole_grid_exact_quotient
#print axioms whole_grid_exact_product
#print axioms whole_grid_shared_corner_height
#print axioms whole_grid_signed_height
#print axioms height_of_exact_product_cap
#print axioms height_of_exact_quotient_cap

end OMA.SemiMagicCubes.WholeSquareOuterSlopeSignedBound
