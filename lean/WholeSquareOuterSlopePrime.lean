import WholeSquareOuterSlopeGrid

/-! Prime-by-prime improvement of the primitive horizontal span bound. -/
namespace OMA.SemiMagicCubes.WholeSquareOuterSlopePrime

open WholeSquareOuterSlopeCertificate WholeSquareOuterSlopeGrid

/-- The arithmetic equations with arbitrary signed ordinary slope numerators. -/
structure SignedPerimeter (H V : ℤ) where
  A : ℤ
  C : ℤ
  u : ℤ
  v : ℤ
  p : ℤ
  r : ℤ
  a : ℤ
  c : ℤ
  Apos : 0 < A
  AC : A < C
  upos : 0 < u
  vpos : 0 < v
  prim : ∃ w x y z : ℤ, w*A+x*C+y*(A+u)+z*(C+v)=1
  o : outer A C u v=0
  h : p*u*scaledQuad p H A u-r*v*scaledQuad r H C v=0
  f : ((V-a)*A+a*C)^3-((V-c)*(A+u)+c*(C+v))^3 +
    V^3*((A+u)^3-A^3)=0

def ofPerimeter {H V N Z : ℤ} (g : Perimeter H V N Z) : SignedPerimeter H V :=
  ⟨g.A,g.C,g.u,g.v,g.p,g.r,g.a,g.c,g.Apos,g.AC,g.upos,g.vpos,g.prim,g.o,g.h,g.f⟩

def K1 (H r : ℤ) := r*sideFactor r H
def K2 (H p r : ℤ) := 9*H^2*(p-r)
def LQ (V a c : ℤ) := (V-a)^2+(V-a)*(V-c)+(V-c)^2
def RQ (a c : ℤ) := a^2+a*c+c^2

private theorem cast_zero {p j : ℕ} {a : ℤ} (h : (p:ℤ)^j∣a) :
    (a : ZMod (p^j))=0 :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by exact_mod_cast h)

private theorem dvd_of_cast_zero {p j : ℕ} {a : ℤ} (h : (a : ZMod (p^j))=0) :
    (p:ℤ)^j∣a := by
  exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h

private theorem horizontal_dvd {H V : ℤ} (g : SignedPerimeter H V) :
    g.u∣K1 H g.r*g.v^4 := by
  let m := g.u.toNat
  have em : (m:ℤ)=g.u := Int.toNat_of_nonneg g.upos.le
  have uz : (g.u : ZMod m)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (em ▸ dvd_rfl)
  have f := congrArg (fun z : ℤ => (z:ZMod m)) g.o
  have h := congrArg (fun z : ℤ => (z:ZMod m)) g.h
  have e := annihilate_span (g.r:ZMod m) (g.r:ZMod m) (H:ZMod m) (g.C:ZMod m) (g.v:ZMod m)
    (by simpa [outer,quad,uz] using f) (by simpa [scaledQuad,uz] using h)
  have z : ((K1 H g.r*g.v^4 : ℤ) : ZMod m)=0 := by
    simpa [K1,sideFactor] using e
  simpa only [em] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp z

private theorem horizontal_cancel {H V : ℤ} (g : SignedPerimeter H V) :
    g.p*scaledQuad g.p H g.A g.u*quad g.C g.v-
    g.r*scaledQuad g.r H g.C g.v*quad g.A g.u=0 := by
  apply (mul_eq_zero.mp ?_).resolve_left g.upos.ne'
  have o := g.o
  unfold outer at o
  linear_combination quad g.C g.v*g.h-g.r*scaledQuad g.r H g.C g.v*o

private theorem boundary {H V : ℤ} (g : SignedPerimeter H V) {p m : ℕ}
    (hu : (p:ℤ)^m∣g.u) (hv : (p:ℤ)^m∣g.v) :
    (p:ℤ)^m∣K2 H g.p g.r*g.A^2*g.C^2 := by
  have uz := cast_zero hu
  have vz := cast_zero hv
  have e := congrArg (fun z : ℤ => (z : ZMod (p^m))) (horizontal_cancel g)
  apply dvd_of_cast_zero
  push_cast
  unfold K2
  push_cast
  simp [quad,scaledQuad,uz,vz] at e
  linear_combination e

private theorem boundary_left {H V : ℤ} (g : SignedPerimeter H V) {p m : ℕ}
    (hu : (p:ℤ)^m∣g.u) (hv : (p:ℤ)^m∣g.v) (hc : (p:ℤ)^m∣g.C) :
    (p:ℤ)^m∣((g.a-g.c)*LQ V g.a g.c)*g.A^3 := by
  have e := congrArg (fun z : ℤ => (z : ZMod (p^m))) g.f
  simp [cast_zero hu,cast_zero hv,cast_zero hc] at e
  apply dvd_of_cast_zero
  unfold LQ
  push_cast
  linear_combination -e

private theorem boundary_right {H V : ℤ} (g : SignedPerimeter H V) {p m : ℕ}
    (hu : (p:ℤ)^m∣g.u) (hv : (p:ℤ)^m∣g.v) (ha : (p:ℤ)^m∣g.A) :
    (p:ℤ)^m∣((g.a-g.c)*RQ g.a g.c)*g.C^3 := by
  have e := congrArg (fun z : ℤ => (z : ZMod (p^m))) g.f
  simp [cast_zero hu,cast_zero hv,cast_zero ha] at e
  apply dvd_of_cast_zero
  unfold RQ
  push_cast
  linear_combination e

section Prime
variable {ℓ : ℕ} [Fact ℓ.Prime]
local notation "ν" => padicValInt ℓ

private theorem val_dvd {m : ℕ} {x : ℤ} (h : m≤ν x) : (ℓ:ℤ)^m∣x :=
  (padicValInt_dvd_iff _ _).mpr (Or.inr h)

private theorem le_val {m : ℕ} {x : ℤ} (h : (ℓ:ℤ)^m∣x) (nz : x≠0) : m≤ν x :=
  ((padicValInt_dvd_iff _ _).mp h).resolve_left nz

private theorem vp (x : ℤ) (n : ℕ) : ν (x^n)=n*ν x := by
  have e := (padicValRat.pow (p:=ℓ) (x:ℚ) (k:=n))
  rw [← Int.cast_pow,padicValRat.of_int,padicValRat.of_int,← Nat.cast_mul] at e
  exact_mod_cast e

private theorem val_three : ν 3≤1 := by
  by_contra! h
  have d : (ℓ:ℤ)^2∣3 := val_dvd (by omega)
  have le := Int.le_of_dvd (by decide : 0<(3:ℤ)) d
  have two : (2:ℤ)≤ℓ := by exact_mod_cast (Fact.out : ℓ.Prime).two_le
  nlinarith only [le,two,mul_nonneg (show 0≤(ℓ:ℤ)-2 by omega) (show 0≤(ℓ:ℤ)+2 by omega)]

private theorem val_add_lt {x y : ℤ} (hx : 0<x) (hy : 0<y) (lt : ν x<ν y) :
    ν (x+y)=ν x := by
  have xz : (x:ℚ)≠0 := by exact_mod_cast hx.ne'
  have yz : (y:ℚ)≠0 := by exact_mod_cast hy.ne'
  have sm : (x:ℚ)+(y:ℚ)≠0 := by positivity
  have lt' : padicValRat ℓ (x:ℚ)<padicValRat ℓ (y:ℚ) := by
    rw [padicValRat.of_int,padicValRat.of_int]
    exact_mod_cast lt
  have e := padicValRat.add_eq_min sm xz yz lt'.ne
  rw [min_eq_left lt'.le,←Int.cast_add,padicValRat.of_int,padicValRat.of_int] at e
  exact_mod_cast e

private theorem val_quad_lt {X T : ℤ} (Xpos : 0<X) (Tpos : 0<T) (lt : ν X<ν T) :
    ν (quad X T)=ν 3+2*ν X := by
  have p1 : 0<(3:ℤ)*X^2 := by positivity
  have p2 : 0<(3:ℤ)*X*T := by positivity
  have p3 : 0<T^2 := by positivity
  have v1 : ν (3*X^2)=ν 3+2*ν X := by
    rw [padicValInt.mul (by decide) (pow_ne_zero _ Xpos.ne'),vp]
  have v2 : ν (3*X*T)=ν 3+ν X+ν T := by
    rw [padicValInt.mul (mul_ne_zero (by decide) Xpos.ne') Tpos.ne',
      padicValInt.mul (by decide) Xpos.ne']
  have v12 := val_add_lt p1 p2 (by rw [v1,v2]; omega)
  have v123 := val_add_lt (add_pos p1 p2) p3
    (by rw [v12,v1,vp]; have := (val_three (ℓ:=ℓ)); omega)
  simpa only [quad,v12,v1] using v123

private theorem val_quad_ge {X T : ℤ} (Xpos : 0<X) (Tpos : 0<T) (t : 0<ν T) :
    ν 3≤ν (quad X T) := by
  have dp : (ℓ:ℤ)^ν 3∣3 := padicValInt_dvd _
  have tp : (ℓ:ℤ)^ν 3∣T^2 :=
    val_dvd (by rw [vp]; have := (val_three (ℓ:=ℓ)); omega)
  unfold quad
  exact le_val (dvd_add (dvd_add (dp.mul_right _) ((dp.mul_right _).mul_right _)) tp)
    (by positivity)

private theorem no_all_divide {H V : ℤ} (g : SignedPerimeter H V)
    (eu : 0<ν g.u) (fv : 0<ν g.v) : ν g.A=0 ∨ ν g.C=0 := by
  by_contra! t
  have a : (ℓ:ℤ)∣g.A := by simpa using val_dvd (show 1≤ν g.A by omega)
  have c : (ℓ:ℤ)∣g.C := by simpa using val_dvd (show 1≤ν g.C by omega)
  have u : (ℓ:ℤ)∣g.u := by simpa using val_dvd (show 1≤ν g.u by omega)
  have v : (ℓ:ℤ)∣g.v := by simpa using val_dvd (show 1≤ν g.v by omega)
  obtain ⟨i,j,k,l,e⟩ := g.prim
  have d : (ℓ:ℤ)∣1 := e ▸ dvd_add (dvd_add (dvd_add (a.mul_left _) (c.mul_left _))
    ((dvd_add a u).mul_left _)) ((dvd_add c v).mul_left _)
  have size := Int.le_of_dvd (by decide : 0<(1:ℤ)) d
  exact (not_le_of_gt (by exact_mod_cast (Fact.out : ℓ.Prime).one_lt)) size

theorem signed_span_valuation {H V : ℤ} (g : SignedPerimeter H V) (dp : g.a-g.c≠0)
    (k1 : K1 H g.r≠0) (k2 : K2 H g.p g.r≠0)
    (l : LQ V g.a g.c≠0) (r : RQ g.a g.c≠0) :
    ν g.u ≤ ν (K1 H g.r)+ν (K2 H g.p g.r)+
      4*ν (g.a-g.c)+4*ν (LQ V g.a g.c)+2*ν (RQ g.a g.c) := by
  have cp := g.Apos.trans g.AC
  have ap := g.Apos
  have up := g.upos
  have vp0 := g.vpos
  have o : g.u*quad g.A g.u=g.v*quad g.C g.v := sub_eq_zero.mp g.o
  have o' := congrArg ν o
  rw [padicValInt.mul g.upos.ne' (by unfold quad; positivity),
    padicValInt.mul g.vpos.ne' (by unfold quad; positivity)] at o'
  have top := le_val (ℓ:=ℓ) ((padicValInt_dvd g.u).trans (horizontal_dvd g))
    (mul_ne_zero k1 (pow_ne_zero _ g.vpos.ne'))
  rw [padicValInt.mul k1 (pow_ne_zero _ g.vpos.ne'),vp] at top
  have minv := le_val (boundary g (val_dvd (min_le_left (ν g.u) (ν g.v)))
      (val_dvd (min_le_right (ν g.u) (ν g.v))))
      (mul_ne_zero (mul_ne_zero k2 (pow_ne_zero _ g.Apos.ne')) (pow_ne_zero _ cp.ne'))
  rw [padicValInt.mul (mul_ne_zero k2 (pow_ne_zero _ g.Apos.ne')) (pow_ne_zero _ cp.ne'),
    padicValInt.mul k2 (pow_ne_zero _ g.Apos.ne'),vp,vp] at minv
  have left (hA : ν g.A=0) :
      min (min (ν g.u) (ν g.v)) (ν g.C) ≤ ν (g.a-g.c)+ν (LQ V g.a g.c) := by
    let m := min (min (ν g.u) (ν g.v)) (ν g.C)
    have h := le_val (ℓ:=ℓ) (boundary_left g (val_dvd (show m≤ν g.u by omega))
      (val_dvd (show m≤ν g.v by omega)) (val_dvd (show m≤ν g.C by omega)))
      (mul_ne_zero (mul_ne_zero dp l) (pow_ne_zero _ g.Apos.ne'))
    rw [padicValInt.mul (mul_ne_zero dp l) (pow_ne_zero _ g.Apos.ne'),
      padicValInt.mul dp l,vp,hA] at h
    simpa [m] using h
  have right (hC : ν g.C=0) :
      min (min (ν g.u) (ν g.v)) (ν g.A) ≤ ν (g.a-g.c)+ν (RQ g.a g.c) := by
    let m := min (min (ν g.u) (ν g.v)) (ν g.A)
    have h := le_val (ℓ:=ℓ) (boundary_right g (val_dvd (show m≤ν g.u by omega))
      (val_dvd (show m≤ν g.v by omega)) (val_dvd (show m≤ν g.A by omega)))
      (mul_ne_zero (mul_ne_zero dp r) (pow_ne_zero _ cp.ne'))
    rw [padicValInt.mul (mul_ne_zero dp r) (pow_ne_zero _ cp.ne'),
      padicValInt.mul dp r,vp,hC] at h
    simpa [m] using h
  by_cases e : ν g.u=0
  · omega
  by_cases f : ν g.v=0
  · omega
  have ep : 0<ν g.u := by omega
  have fp : 0<ν g.v := by omega
  rcases no_all_divide g ep fp with hA|hC
  · have ou := val_quad_lt g.Apos g.upos (by omega : ν g.A<ν g.u)
    have ov := val_quad_ge cp g.vpos fp
    have le : ν g.v≤ν g.u := by omega
    have lb := left hA
    rw [min_eq_right le,hA] at minv
    rw [min_eq_right le] at lb
    by_cases deep : ν g.C<ν g.v
    · have eq := val_quad_lt cp g.vpos deep
      rw [min_eq_right deep.le] at lb
      omega
    · rw [min_eq_left (by omega : ν g.v≤ν g.C)] at lb
      omega
  · have ov := val_quad_lt cp g.vpos (by omega : ν g.C<ν g.v)
    have ou := val_quad_ge g.Apos g.upos ep
    have le : ν g.u≤ν g.v := by omega
    have rb := right hC
    rw [min_eq_left le,hC] at minv
    rw [min_eq_left le] at rb
    by_cases deep : ν g.A<ν g.u
    · rw [min_eq_right deep.le] at rb
      omega
    · rw [min_eq_left (by omega : ν g.u≤ν g.A)] at rb
      omega

theorem span_valuation {H V N Z : ℤ} (g : Perimeter H V N Z)
    (k1 : K1 H g.r≠0) (k2 : K2 H g.p g.r≠0)
    (l : LQ V g.a g.c≠0) (r : RQ g.a g.c≠0) :
    ν g.u ≤ ν (K1 H g.r)+ν (K2 H g.p g.r)+
      4*ν (g.a-g.c)+4*ν (LQ V g.a g.c)+2*ν (RQ g.a g.c) :=
  signed_span_valuation (ofPerimeter g) (sub_ne_zero.mpr g.vert.2.1.ne') k1 k2 l r

end Prime

def sharpBudget (H V p r a c : ℤ) : ℤ :=
  K1 H r*K2 H p r*(a-c)^4*(LQ V a c)^4*(RQ a c)^2

theorem signed_sharp_dvd {H V : ℤ} (g : SignedPerimeter H V) (dp : g.a-g.c≠0)
    (k1 : K1 H g.r≠0) (k2 : K2 H g.p g.r≠0)
    (l : LQ V g.a g.c≠0) (r : RQ g.a g.c≠0) :
    g.u∣sharpBudget H V g.p g.r g.a g.c := by
  have e1 := mul_ne_zero k1 k2
  have e2 := mul_ne_zero e1 (pow_ne_zero 4 dp)
  have e3 := mul_ne_zero e2 (pow_ne_zero 4 l)
  have nz : sharpBudget H V g.p g.r g.a g.c≠0 := mul_ne_zero e3 (pow_ne_zero 2 r)
  apply Int.natAbs_dvd_natAbs.mp
  apply (Nat.factorization_le_iff_dvd (Int.natAbs_ne_zero.mpr g.upos.ne')
    (Int.natAbs_ne_zero.mpr nz)).mp
  intro ℓ
  by_cases hp : ℓ.Prime
  · have : Fact ℓ.Prime := ⟨hp⟩
    simp only [Nat.factorization_def _ hp]
    change padicValInt ℓ g.u ≤ padicValInt ℓ (sharpBudget H V g.p g.r g.a g.c)
    unfold sharpBudget
    rw [padicValInt.mul e3 (pow_ne_zero 2 r),padicValInt.mul e2 (pow_ne_zero 4 l),
      padicValInt.mul e1 (pow_ne_zero 4 dp),padicValInt.mul k1 k2,vp,vp,vp]
    exact signed_span_valuation g dp k1 k2 l r
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

theorem sharp_dvd {H V N Z : ℤ} (g : Perimeter H V N Z)
    (k1 : K1 H g.r≠0) (k2 : K2 H g.p g.r≠0)
    (l : LQ V g.a g.c≠0) (r : RQ g.a g.c≠0) :
    g.u∣sharpBudget H V g.p g.r g.a g.c :=
  signed_sharp_dvd (ofPerimeter g) (sub_ne_zero.mpr g.vert.2.1.ne') k1 k2 l r

#print axioms signed_span_valuation
#print axioms signed_sharp_dvd
#print axioms span_valuation
#print axioms sharp_dvd

end OMA.SemiMagicCubes.WholeSquareOuterSlopePrime
