import WholeSquareOuterSlopeCertificate

/-! Archimedean bounds for the primitive corner certified by the outer cubics. -/
namespace OMA.SemiMagicCubes.WholeSquareOuterSlopeCertifiedHeight

open WholeSquareOuterSlopeCertificate

private theorem quad_pos {a u : ℚ} (ha : 0<a) (hu : 0≤u) : 0<quad a u := by
  unfold quad
  positivity

private theorem quad_le {a c u v : ℚ} (ha : 0≤a) (hu : 0≤u) (hac : a≤c) (huv : u≤v) :
    quad a u≤quad c v := by
  unfold quad
  nlinarith only [mul_le_mul hac huv hu (ha.trans hac),
    pow_le_pow_left₀ ha hac 2, pow_le_pow_left₀ hu huv 2]

/-- At fixed outer slopes, the horizontal corner span controls both axes at once. -/
theorem corner_inequalities {A C u v s t α β : ℚ}
    (hA : 0<A) (hAC : A<C) (hu : 0<u) (hv : 0<v)
    (ht : 0<t) (hts : t<s) (hs : s<1) (hβ : 0<β)
    (o : u*quad A u=v*quad C v)
    (h : s*u*quad A (s*u)=t*v*quad C (t*v))
    (f : (A+α*(C-A))^3-A^3 =
      (A+u+β*(C+v-(A+u)))^3-(A+u)^3) :
    4*(s-t)*A≤u ∧ (α-β)*(C-A)≤u ∧ v≤u := by
  have hC := hA.trans hAC
  have hpos := ht.trans hts
  have qp := quad_pos hA hu.le
  have vlo : v≤u := by
    by_contra! uv
    have e := lt_of_lt_of_le (mul_lt_mul_of_pos_right uv qp)
      (mul_le_mul_of_nonneg_left (quad_le hA.le hu.le hAC.le uv.le) hv.le)
    exact (ne_of_lt e) o
  have cmono : quad C (t*v)≤quad C v :=
    quad_le hC.le (mul_nonneg ht.le hv.le) le_rfl
      (by simpa using mul_le_mul_of_nonneg_right (hts.trans hs).le hv.le)
  have L : s*quad A (s*u)≤t*quad A u := by
    apply le_of_mul_le_mul_left _ hu
    calc u*(s*quad A (s*u)) = t*v*quad C (t*v) := by linear_combination h
      _ ≤ t*v*quad C v := mul_le_mul_of_nonneg_left cmono (by positivity)
      _ = u*(t*quad A u) := by linear_combination -t*o
  have upper : (s-t)*quad A u≤s*(quad A u-quad A (s*u)) := by
    nlinarith only [L]
  have sq : 4*s*(1-s)≤1 := by nlinarith only [sq_nonneg (2*s-1)]
  have qbound : A*(3*A+(1+s)*u)≤quad A u := by
    unfold quad
    nlinarith only [mul_nonneg (mul_nonneg hA.le hu.le) (show 0≤2-s by linarith),
      sq_nonneg u]
  have xbound : 4*(s-t)*A≤u := by
    apply le_of_mul_le_mul_right _ qp
    calc (4*(s-t)*A)*quad A u = 4*A*((s-t)*quad A u) := by ring
      _ ≤ 4*A*(s*(quad A u-quad A (s*u))) :=
        mul_le_mul_of_nonneg_left upper (by positivity)
      _ = (4*s*(1-s))*(u*(A*(3*A+(1+s)*u))) := by unfold quad; ring
      _ ≤ 1*(u*quad A u) := mul_le_mul sq (mul_le_mul_of_nonneg_left qbound hu.le)
        (by positivity) zero_le_one
      _ = _ := one_mul _
  have sCube := (Odd.strictMono_pow (R := ℚ) (by decide : Odd 3))
  have g : A+α*(C-A) < A+u+β*(C+v-(A+u)) := by
    apply sCube.lt_iff_lt.mp
    linarith only [f, sCube (show A<A+u by linarith)]
  have ybound : (α-β)*(C-A)≤u := by
    nlinarith only [g, mul_nonneg hβ.le (sub_nonneg.mpr vlo)]
  exact ⟨xbound,ybound,vlo⟩

private theorem cleared_horizontal {p q r n A C u v : ℤ} (hq : q≠0) (hn : n≠0)
    (h : horizontal p q r n A C u v=0) :
    ((p:ℚ)/q)*u*quad (A:ℚ) (((p:ℚ)/q)*u) =
      ((r:ℚ)/n)*v*quad (C:ℚ) (((r:ℚ)/n)*v) := by
  have hq' : (q:ℚ)≠0 := by exact_mod_cast hq
  have hn' : (n:ℚ)≠0 := by exact_mod_cast hn
  have hh := congrArg (fun z : ℤ => (z:ℚ)) h
  simp [horizontal, scaledQuad] at hh
  unfold quad
  field_simp [hq', hn']
  linear_combination hh

private theorem cleared_vertical {a b c d A C u v : ℤ} (hb : b≠0) (hd : d≠0)
    (f : vertical a b c d A C u v=0) :
    ((A:ℚ)+((a:ℚ)/b)*(C-A))^3-(A:ℚ)^3 =
      ((A:ℚ)+u+((c:ℚ)/d)*((C:ℚ)+v-((A:ℚ)+u)))^3-((A:ℚ)+u)^3 := by
  have hb' : (b:ℚ)≠0 := by exact_mod_cast hb
  have hd' : (d:ℚ)≠0 := by exact_mod_cast hd
  have ff := congrArg (fun z : ℤ => (z:ℚ)) f
  simp only [vertical, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_zero] at ff
  field_simp [hb', hd']
  linear_combination ff

private theorem cross_weight {a b c d : ℤ} (hb : b≠0) (hd : d≠0) :
    (b:ℚ)*d*((a:ℚ)/b-(c:ℚ)/d)=((a*d-b*c : ℤ):ℚ) := by
  have hb' : (b:ℚ)≠0 := by exact_mod_cast hb
  have hd' : (d:ℚ)≠0 := by exact_mod_cast hd
  push_cast
  field_simp [hb',hd']

/-- Fully integral height bound for every primitive corner vector of an ordered positive perimeter. -/
theorem primitive_corner_height {p q r n a b c d A C u v : ℤ}
    (hA : 0<A) (hAC : A<C) (hu : 0<u) (hv : 0<v)
    (hr : 0<r) (hq : 0<q) (hrn : r<n) (hpq : p<q) (hs : r*q<p*n)
    (hc : 0<c) (hb : 0<b) (hcd : c<d) (ht : b*c<a*d)
    (prim : ∃ w x y z : ℤ, w*A+x*C+y*(A+u)+z*(C+v)=1)
    (o : outer A C u v=0) (h : horizontal p q r n A C u v=0)
    (f : vertical a b c d A C u v=0) :
    4*(C+v)≤(q*n+4*b*d+4)*(budget p q r n a b c d).natAbs := by
  have hn := hr.trans hrn
  have hd := hc.trans hcd
  have hq' : (0:ℚ)<q := by exact_mod_cast hq
  have hn' : (0:ℚ)<n := by exact_mod_cast hn
  have hb' : (0:ℚ)<b := by exact_mod_cast hb
  have hd' : (0:ℚ)<d := by exact_mod_cast hd
  have rq : (0:ℚ)<(r:ℚ)/n := div_pos (by exact_mod_cast hr) hn'
  have cq : (0:ℚ)<(c:ℚ)/d := div_pos (by exact_mod_cast hc) hd'
  have hs' : (r:ℚ)/n<(p:ℚ)/q := (div_lt_div_iff₀ hn' hq').mpr (by exact_mod_cast hs)
  have hpq' : (p:ℚ)/q<1 := (div_lt_one hq').mpr (by exact_mod_cast hpq)
  have Apos : (0:ℚ)<A := by exact_mod_cast hA
  have ACpos : (A:ℚ)<C := by exact_mod_cast hAC
  have upos : (0:ℚ)<u := by exact_mod_cast hu
  have vpos : (0:ℚ)<v := by exact_mod_cast hv
  have oo : (u:ℚ)*quad (A:ℚ) u=(v:ℚ)*quad (C:ℚ) v := by
    have ee := congrArg (fun z : ℤ => (z:ℚ)) o
    simpa [outer,quad,sub_eq_zero] using ee
  obtain ⟨x,y,z⟩ := corner_inequalities Apos ACpos upos vpos rq hs' hpq' cq oo
    (cleared_horizontal hq.ne' hn.ne' h) (cleared_vertical hb.ne' hd.ne' f)
  have sx : (1:ℚ)≤(q:ℚ)*n*((p:ℚ)/q-(r:ℚ)/n) := by
    rw [cross_weight hq.ne' hn.ne']
    exact_mod_cast (show 1≤p*n-q*r by nlinarith only [hs])
  have tx : (1:ℚ)≤(b:ℚ)*d*((a:ℚ)/b-(c:ℚ)/d) := by
    rw [cross_weight hb.ne' hd.ne']
    exact_mod_cast (show 1≤a*d-b*c by omega)
  have smallA : 4*(A:ℚ)≤(q:ℚ)*n*u := calc
    4*(A:ℚ) ≤ (4*(A:ℚ))*((q:ℚ)*n*((p:ℚ)/q-(r:ℚ)/n)) :=
      le_mul_of_one_le_right (by positivity) sx
    _ = ((q:ℚ)*n)*(4*((p:ℚ)/q-(r:ℚ)/n)*A) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left x (by positivity)
  have smallC : (C:ℚ)-A≤(b:ℚ)*d*u := calc
    (C:ℚ)-A ≤ ((C:ℚ)-A)*((b:ℚ)*d*((a:ℚ)/b-(c:ℚ)/d)) :=
      le_mul_of_one_le_right (sub_nonneg.mpr ACpos.le) tx
    _ = ((b:ℚ)*d)*(((a:ℚ)/b-(c:ℚ)/d)*((C:ℚ)-A)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left y (by positivity)
  have cap : 4*(C+v)≤(q*n+4*b*d+4)*u := by
    exact_mod_cast (show 4*((C:ℚ)+v)≤((q:ℚ)*n+4*(b:ℚ)*d+4)*u by
      nlinarith only [smallA,smallC,z])
  have ud := primitive_span_dvd hu prim o h f
  have bd := Int.natAbs_le_of_dvd_ne_zero ud (budget_ne_zero hr hq hrn hs ht)
  have spanle : (u.natAbs:ℤ)≤((budget p q r n a b c d).natAbs:ℤ) := by exact_mod_cast bd
  rw [Int.natAbs_of_nonneg hu.le] at spanle
  exact cap.trans (mul_le_mul_of_nonneg_left spanle (by positivity))

#print axioms corner_inequalities
#print axioms primitive_corner_height

end OMA.SemiMagicCubes.WholeSquareOuterSlopeCertifiedHeight
