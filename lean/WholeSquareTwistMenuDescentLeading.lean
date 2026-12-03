import WholeSquareTwistMenuDescentSupport

/-! Common noncubical prime support of both axis products forces a simple
local root of the primitive integral two-division cubic, even at nonunit cells. -/
namespace OMA.SemiMagicCubes.WholeSquareTwistMenuDescentLeading
open ResearchClaims WholeSquareTwistMenuDescent WholeSquareTwistMenuDescentSupport
open WholeSquareTwistMenuDescentHesse
variable {p : ℕ} [hp : Fact p.Prime]

def unitPart (p : ℕ) (z : ℤ) := z/(p:ℤ)^padicValInt p z
def cls (p : ℕ) (z : ℤ) := (padicValInt p z, (unitPart p z : ZMod p)^3)

theorem decomp {z : ℤ} (nz : z≠0) :
    z=(p:ℤ)^padicValInt p z*unitPart p z ∧ ¬(p:ℤ) ∣ unitPart p z := by
  obtain ⟨u,hu⟩ : (p:ℤ)^padicValInt p z ∣ z := by exact_mod_cast padicValInt_dvd (p:=p) z
  have pn : (p:ℤ)≠0 := by exact_mod_cast hp.out.ne_zero
  have eu : unitPart p z=u := Int.ediv_eq_of_eq_mul_right (pow_ne_zero _ pn) hu
  rw [eu]; refine ⟨hu,fun ⟨t,ht⟩ => ?_⟩
  set n := padicValInt p z with hn
  have dv : (p:ℤ)^(n+1) ∣ z := ⟨t,by rw [hu,ht,pow_succ]; ring⟩
  have := (padicValInt_dvd_iff (p:=p) (n+1) z).mp (by exact_mod_cast dv)
  omega

theorem unit_mul {x y : ℤ} (xn : x≠0) (yn : y≠0) :
    unitPart p (x*y)=unitPart p x*unitPart p y := by
  have pn : (p:ℤ)≠0 := by exact_mod_cast hp.out.ne_zero
  apply Int.ediv_eq_of_eq_mul_right (pow_ne_zero _ pn)
  rw [padicValInt.mul xn yn,pow_add]
  linear_combination y*(decomp (p:=p) xn).1 + ((p:ℤ)^padicValInt p x*unitPart p x)*(decomp (p:=p) yn).1

theorem edge_class {x y : ℤ} (xn : x≠0) (yn : y≠0) (dn : y^3-x^3≠0)
    (digit : padicValInt p (y^3-x^3)%3≠0) : cls p x=cls p y := by
  have ov : padicValInt p x=padicValInt p y := by
    by_contra e
    have eq := WholeSquareTwistCoupling.unequal_gap (p:=p) (a:=(x:ℚ)) (b:=(y:ℚ))
      (by exact_mod_cast xn) (by exact_mod_cast yn) (by exact_mod_cast dn) (by simpa using e)
    have cast : (y:ℚ)^3-(x:ℚ)^3=((y^3-x^3:ℤ):ℚ) := by push_cast; rfl
    rw [cast,padicValRat.of_int,padicValRat.of_int,padicValRat.of_int] at eq
    omega
  apply Prod.ext
  · exact ov
  change (unitPart p x : ZMod p)^3=(unitPart p y : ZMod p)^3
  have f : y^3-x^3=((p:ℤ)^padicValInt p x)^3*(unitPart p y^3-unitPart p x^3) := by
    conv_lhs => rw [(decomp (p:=p) yn).1,(decomp (p:=p) xn).1]
    rw [←ov];ring
  have pn : (p:ℤ)≠0 := by exact_mod_cast hp.out.ne_zero
  by_contra e
  have nd : ¬ (p:ℤ) ∣ (unitPart p y^3-unitPart p x^3) := by
    intro d
    have m := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 d
    push_cast at m; exact e (sub_eq_zero.mp m).symm
  have nz : unitPart p y^3-unitPart p x^3≠0 := fun h => nd (h ▸ dvd_zero _)
  rw [f,padicValInt.mul (pow_ne_zero _ (pow_ne_zero _ pn)) nz,padicValInt.eq_zero_of_not_dvd nd] at digit
  have v3 : padicValInt p (((p:ℤ)^padicValInt p x)^3)=3*padicValInt p ((p:ℤ)^padicValInt p x) := by
    let w : ℤ := (p:ℤ)^padicValInt p x
    have wn : w≠0 := pow_ne_zero _ pn
    change padicValInt p (w^3)=3*padicValInt p w
    rw [show w^3=w*w*w by ring,padicValInt.mul (mul_ne_zero wn wn) wn,padicValInt.mul wn wn]
    omega
  omega

theorem transversal_class {g : Grid ℤ} (nz : ∀ i j,g i j≠0)
    (rows : ∀ j,cls p (g 1 j)=cls p (g 2 j)) (cols : ∀ i,cls p (g i 1)=cls p (g i 2)) :
    cls p (evenP g 1)=cls p (evenP g 2) := by
  have mid := (rows 2).trans (cols 2).symm
  have m1 := congrArg Prod.fst (cols 0)
  have m2 := congrArg Prod.fst mid
  have m3 := congrArg Prod.fst (rows 0)
  have u1 := congrArg Prod.snd (cols 0)
  have u2 := congrArg Prod.snd mid
  have u3 := congrArg Prod.snd (rows 0)
  dsimp [cls] at m1 m2 m3 u1 u2 u3
  apply Prod.ext
  · change padicValInt p (g 0 1*g 1 2*g 2 0)=padicValInt p (g 0 2*g 1 0*g 2 1)
    simp only [padicValInt.mul (mul_ne_zero (nz _ _) (nz _ _)) (nz _ _),padicValInt.mul (nz _ _) (nz _ _)]
    omega
  · change (unitPart p (g 0 1*g 1 2*g 2 0) : ZMod p)^3=(unitPart p (g 0 2*g 1 0*g 2 1) : ZMod p)^3
    simp only [unit_mul (mul_ne_zero (nz _ _) (nz _ _)) (nz _ _),unit_mul (nz _ _) (nz _ _),Int.cast_mul,mul_pow]
    rw [u1,u2,←u3];ring

theorem after_scaling {d y z : ℤ} (dn : d≠0) (yn : y≠0) (zn : z≠0)
    (e : cls p (d*y)=cls p (d*z)) : (y:ZMod p)^3=(z:ZMod p)^3 := by
  have n := congrArg Prod.fst e
  have u := congrArg Prod.snd e
  dsimp [cls] at n u
  rw [padicValInt.mul dn yn,padicValInt.mul dn zn] at n
  have h : padicValInt p y=padicValInt p z := by omega
  simp only [unit_mul dn yn,unit_mul dn zn,Int.cast_mul,mul_pow] at u
  have un : (unitPart p d : ZMod p)≠0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).not.mpr (decomp dn).2
  have q := mul_left_cancel₀ (pow_ne_zero 3 un) u
  conv_lhs => rw [(decomp (p:=p) yn).1]
  conv_rhs => rw [(decomp (p:=p) zn).1]
  push_cast
  rw [mul_pow,mul_pow,q,h]

/-- A repeated pair in primitive projective coordinates forces a simple
root, including when the Hesse parameter has a pole or bad reduction. -/
theorem simple_root {F : Type} [Field F] {x y z : F} (two : (2:F)≠0) (three : (3:F)≠0)
    (prim : x≠0 ∨ y≠0 ∨ z≠0) (rep : y^3=z^3) :
    let t := x*y*z
    let s := x^3+y^3+z^3
    ∃ k:F, t*k^3-s*k+2*t=0 ∧ 3*t*k^2-s≠0 := by
  dsimp only
  by_cases tn : x*y*z=0
  · have sn : x^3+y^3+z^3≠0 := by
      by_cases yn : y=0
      · subst y
        have zz : z=0 := by simpa using rep.symm
        subst z; simpa using (pow_ne_zero 3 (show x≠0 by simpa using prim))
      · have zn : z≠0 := fun h => (pow_ne_zero 3 yn) (by simpa [h] using rep)
        have xn : x=0 := ((mul_eq_zero.mp ((mul_eq_zero.mp tn).resolve_right zn)).resolve_right yn)
        subst x; intro eq
        have eq' : y^3+y^3=0 := by simpa [←rep] using eq
        exact (mul_ne_zero two (pow_ne_zero 3 yn)) (by linear_combination eq')
    exact ⟨0,by simp [tn],fun e => sn (by linear_combination -e)⟩
  · have hn := mul_ne_zero_iff.mp tn
    obtain ⟨xn,yn⟩ := mul_ne_zero_iff.mp hn.1
    let t := x*y*z
    let s := x^3+y^3+z^3
    let k := t/y^3
    have eq := division_value xn yn hn.2
    change k^3-s/t*k+2=_ at eq
    rw [←rep,sub_self,mul_zero,zero_div] at eq
    have e : t*k^3-s*k+2*t=0 := by field_simp [t,tn] at eq; linear_combination eq
    by_cases der : 3*t*k^2-s=0
    · refine ⟨-2*k,by change t*(-2*k)^3-s*(-2*k)+2*t=0; linear_combination e-3*k*der,?_⟩
      change 3*t*(-2*k)^2-s≠0
      have kn : k≠0 := div_ne_zero tn (pow_ne_zero 3 yn)
      intro he
      exact (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 three) tn) (pow_ne_zero 2 kn))
        (by linear_combination he-der)
    · exact ⟨k,e,der⟩


theorem picked {g : Grid ℤ} (hg : SortedRootGrid g) (noncube : padicValInt p (axisD g)%3≠0) :
    ∃ j : I, ∀ i, cls p (g i (j+1))=cls p (g i (j+2)) := by
  let mono := Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)
  have nz (i j : I) := (hg.2.1 i j).ne'
  have ordered (i j k : I) (lt : j<k) : g i k^3-g i j^3≠0 := sub_ne_zero.mpr (mono (hg.2.2.1 i lt)).ne'
  have rel (i j k : I) : g i k^3-g i j^3=g 0 k^3-g 0 j^3 := by linear_combination (hg.2.2.2.2 i k)-(hg.2.2.2.2 i j)
  have take (j k : I) (lt : j<k) (hv : padicValInt p (g 0 k^3-g 0 j^3)%3≠0) (i : I) :
      cls p (g i j)=cls p (g i k) := edge_class (nz _ _) (nz _ _) (ordered _ _ _ lt) (by rw [rel]; exact hv)
  unfold axisD at noncube
  rw [padicValInt.mul (mul_ne_zero (ordered 0 0 1 (by decide)) (ordered 0 1 2 (by decide))) (ordered 0 0 2 (by decide)),
    padicValInt.mul (ordered 0 0 1 (by decide)) (ordered 0 1 2 (by decide))] at noncube
  by_cases a : padicValInt p (g 0 1^3-g 0 0^3)%3=0
  · by_cases b : padicValInt p (g 0 2^3-g 0 1^3)%3=0
    · exact ⟨1,fun i => (take 0 2 (by decide) (by omega) i).symm⟩
    · exact ⟨0,take 1 2 (by decide) b⟩
  · exact ⟨2,take 0 1 (by decide) a⟩

theorem primitive_triple (p : ℕ) [hp : Fact p.Prime] (f : I → ℤ) (nz : ∀ i,f i≠0) :
    ∃ d : ℤ, ∃ a : I → ℤ, d≠0 ∧ (∀ i,f i=d*a i) ∧ (∃ i,(a i : ZMod p)≠0) := by
  let w (i : I) := padicValInt p (f i)
  obtain ⟨m,_,min⟩ := Finset.exists_min_image (Finset.univ : Finset I) w Finset.univ_nonempty
  have pm (i : I) : w m≤w i := min _ (Finset.mem_univ _)
  let a (i : I) := (p:ℤ)^(w i-w m)*unitPart p (f i)
  have pn : (p:ℤ)≠0 := by exact_mod_cast hp.out.ne_zero
  refine ⟨(p:ℤ)^w m,a,pow_ne_zero _ pn,?_,m,?_⟩
  · intro i
    change f i=(p:ℤ)^w m*((p:ℤ)^(w i-w m)*unitPart p (f i))
    rw [←mul_assoc,←pow_add,Nat.add_sub_of_le (pm i)]
    exact (decomp (nz i)).1
  · simpa [a] using ((ZMod.intCast_zmod_eq_zero_iff_dvd (unitPart p (f m)) p).not.mpr (decomp (nz m)).2)

theorem proportional_simple {F : Type} [Field F] {v u t s : F} (ratio : s*v=t*u)
    (cop : v≠0 ∨ u≠0) {k : F} (root : t*k^3-s*k+2*t=0) (der : 3*t*k^2-s≠0) :
    ∃ w : F, v*w^3-u*w+2*v=0 ∧ 3*v*w^2-u≠0 := by
  by_cases tn : t=0
  · subst t; simp at der; simp [der] at ratio; subst v; refine ⟨0,by simp,?_⟩; simpa using (show u≠0 by simpa using cop)
  · have vn : v≠0 := by rintro rfl; simp [tn] at ratio; simp [ratio] at cop
    refine ⟨k,?_,?_⟩
    · apply (mul_eq_zero.mp (show t*(v*k^3-u*k+2*v)=0 by linear_combination v*root+k*ratio)).resolve_left tn
    · intro dn
      exact (mul_ne_zero vn der) (by linear_combination t*dn-ratio)

theorem all_common_primes {g : Grid ℤ} (hg : SortedRootGrid g) (big : 5≤p)
    (hd : padicValInt p (axisD g)%3≠0) (vd : padicValInt p (axisD (transpose g))%3≠0)
    (u v : ℤ) (ratio : S g*v=T g*u) (cop : (v:ZMod p)≠0 ∨ (u:ZMod p)≠0) :
    ∃ k : ZMod p, v*k^3-u*k+2*v=0 ∧ 3*v*k^2-u≠0 := by
  obtain ⟨j,hj⟩ := picked hg hd
  obtain ⟨i,hi⟩ := picked (g:=transpose g) (AxialSearch.transpose_grid hg) vd
  let b := rot g i j
  have ncell (m n : I) : b m n≠0 := (hg.2.1 _ _).ne'
  have en (m : I) : evenP b m≠0 := mul_ne_zero (mul_ne_zero (ncell _ _) (ncell _ _)) (ncell _ _)
  obtain ⟨d,a,dn,eq,pm⟩ := primitive_triple p (evenP b) en
  have an (m : I) : a m≠0 := by intro z; exact en m (by rw [eq,z,mul_zero])
  have cl := transversal_class (p:=p) ncell (fun l => hi (j+l)) (fun k => hj (i+k))
  rw [eq 1,eq 2] at cl
  have rep := after_scaling dn (an 1) (an 2) cl
  obtain ⟨m,pm⟩ := pm
  have prim : (a 0 : ZMod p)≠0 ∨ (a 1 : ZMod p)≠0 ∨ (a 2 : ZMod p)≠0 := by
    fin_cases m <;> first | exact Or.inl pm | exact Or.inr (Or.inl pm) | exact Or.inr (Or.inr pm)
  have nn (n : ℕ) (one : 0<n) (small : n<p) : (n : ZMod p)≠0 := by
    intro e
    have d := (ZMod.natCast_eq_zero_iff n p).1 e
    exact (not_le_of_gt small) (Nat.le_of_dvd one d)
  obtain ⟨k,kr,kd⟩ := simple_root (F:=ZMod p) (two:=nn 2 (by decide) (by omega))
    (three:=nn 3 (by decide) (by omega)) prim rep
  have eqr := invariant g i j
  have r : sc a*v=pr a*u := by
    rw [←eqr.1,←eqr.2] at ratio
    change sc (evenP b)*v=pr (evenP b)*u at ratio
    dsimp [sc,pr] at ratio ⊢; rw [eq 0,eq 1,eq 2] at ratio
    apply sub_eq_zero.mp
    exact (mul_eq_zero.mp (show d^3*((a 0^3+a 1^3+a 2^3)*v-(a 0*a 1*a 2)*u)=0 by linear_combination ratio)).resolve_left (pow_ne_zero _ dn)
  apply proportional_simple (k:=k) _ cop kr kd
  dsimp [sc,pr] at r
  simpa using congrArg (Int.castRingHom (ZMod p)) r

theorem hensel_cubic (u v : ℤ) {k : ZMod p}
    (kr : v*k^3-u*k+2*v=0) (kd : 3*v*k^2-u≠0) :
    ∃ z : ℤ_[p], v*z^3-u*z+2*v=0 := by
  let R := PadicInt.toZMod (p:=p)
  let a : ℤ_[p] := k.val
  have ra : R a=k := by simp [a,R]
  let f : Polynomial ℤ_[p] := Polynomial.C (v:ℤ_[p])*Polynomial.X^3-
    Polynomial.C (u:ℤ_[p])*Polynomial.X+Polynomial.C (2*(v:ℤ_[p]))
  have val (x : ℤ_[p]) : f.aeval x=v*x^3-u*x+2*v := by simp [f]
  have der (x : ℤ_[p]) : f.derivative.aeval x=3*v*x^2-u := by simp [f];ring
  have small (z : ℤ_[p]) : ‖z‖<1 ↔ R z=0 := by
    rw [←RingHom.mem_ker,PadicInt.ker_toZMod,IsLocalRing.mem_maximalIdeal,PadicInt.mem_nonunits]
  have ev : R (f.aeval a)=0 := by rw [val]; simpa only [map_add,map_sub,map_mul,map_pow,map_intCast,map_ofNat,ra] using kr
  have ed : R (f.derivative.aeval a)≠0 := by rw [der]; simpa only [map_sub,map_mul,map_pow,map_intCast,map_ofNat,ra] using kd
  have one : ‖f.derivative.aeval a‖=1 := le_antisymm (PadicInt.norm_le_one _) (not_lt.mp fun n => ed ((small _).1 n))
  obtain ⟨z,hz,_⟩ := hensels_lemma (F:=f) (a:=a) (by rw [one,one_pow]; exact (small _).2 ev)
  exact ⟨z,val z ▸ hz⟩

theorem common_local_root {g : Grid ℤ} (hg : SortedRootGrid g) (big : 5≤p)
    (hd : padicValInt p (axisD g)%3≠0) (vd : padicValInt p (axisD (transpose g))%3≠0)
    (u v : ℤ) (ratio : S g*v=T g*u) (cop : (v:ZMod p)≠0 ∨ (u:ZMod p)≠0) :
    ∃ z : ℤ_[p], v*z^3-u*z+2*v=0 := by
  obtain ⟨k,kr,kd⟩ := all_common_primes hg big hd vd u v ratio cop
  exact hensel_cubic u v kr kd

#print axioms common_local_root
#print axioms hensel_cubic
#print axioms picked
#print axioms primitive_triple
#print axioms proportional_simple
#print axioms all_common_primes
#print axioms decomp
#print axioms unit_mul
#print axioms edge_class
#print axioms transversal_class
#print axioms after_scaling
#print axioms simple_root
end OMA.SemiMagicCubes.WholeSquareTwistMenuDescentLeading
