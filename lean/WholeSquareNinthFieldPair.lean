import WholeSquareShiftNinthTrace
import Mathlib.FieldTheory.IntermediateField.Algebraic

/-! Intersections of the actual positive abscissa fields at the missing cell. -/
namespace OMA.SemiMagicCubes.WholeSquareNinthFieldPair
open IntermediateField Module CubeProgressions WholeSquareShiftNinthTrace
open scoped IntermediateField

/-- Only the three exterior corners are rational roots. -/
theorem corner_noncube {m h v w x y : ℚ} (mp : 0 < m) (hp : 0<h) (vp : 0<v)
    (wp : 0<w) (wx : w^3=m-h-v) (xx : x^3=m-h) (yy : y^3=m-v) :
    ¬ CubeValue (m*h*v) := by
  have det : (x*y)^3-w^3*m=h*v := by rw [mul_pow,xx,yy,wx]; ring
  have low := mul_pos (pow_pos wp 3) mp
  have high : w^3*m < (x*y)^3 := by linarith only [det,mul_pos hp vp]
  rintro ⟨a,ha⟩
  apply WholeSquareGenusTen.gap_triple_product_noncube low high
  refine ⟨w*(x*y)*a,?_⟩
  rw [det,mul_pow,mul_pow,ha]; ring

/-- The projective inverse alternative would make the forbidden corner product a cube. -/
theorem no_inverse {m h v : ℚ} (mp : m≠0) (hn : h≠0) (vn : v≠0)
    (non : ¬CubeValue (m*h*v)) : ¬ CubeValue ((m/h)*(m/v)) := by
  rintro ⟨b,hb⟩
  have bn : b≠0 := by
    intro z
    rw [z,zero_pow (by decide : 3≠0)] at hb
    exact (mul_ne_zero (div_ne_zero mp hn) (div_ne_zero mp vn)) hb.symm
  apply non
  refine ⟨m/b,?_⟩
  rw [div_pow,div_eq_iff (pow_ne_zero _ bn),hb]
  field_simp [hn,vn]

theorem radical_bot {q : ℚ} {t : ℝ} (ht : t^3=(q:ℝ)) :
    ℚ⟮t⟯=⊥ ↔ CubeValue q := by
  constructor
  · intro h
    obtain ⟨a,ha⟩ := IntermediateField.mem_bot.mp (h ▸ mem_adjoin_simple_self ℚ t)
    refine ⟨a,?_⟩
    exact_mod_cast (show (a:ℝ)^3=(q:ℝ) by rw [show (a:ℝ)=t from ha,ht])
  · rintro ⟨a,ha⟩
    have e : (a:ℝ)=t := (Odd.strictMono_pow (R:=ℝ) (by decide : Odd 3)).injective
      (by rw [ht]; exact_mod_cast ha)
    exact bot_unique (adjoin_simple_le_iff.mpr (e ▸ (⊥ : IntermediateField ℚ ℝ).algebraMap_mem a))

theorem radical_degree {q : ℚ} {t : ℝ} (ht : t^3=(q:ℝ)) (non : ¬ CubeValue q) :
    finrank ℚ ℚ⟮t⟯=3 := by
  obtain ⟨B,_⟩ := cubic_basis non ht
  simpa using finrank_eq_card_basis B

theorem trivial_or_all {K : IntermediateField ℚ ℝ} (deg : finrank ℚ K=3)
    {I : IntermediateField ℚ ℝ} (le : I≤K) : I=⊥ ∨ I=K := by
  let _ : FiniteDimensional ℚ K := Module.finite_of_finrank_pos (by omega)
  have dv := finrank_dvd_of_le_right le
  rw [deg] at dv
  rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp dv with a|b
  · exact Or.inl (IntermediateField.finrank_eq_one_iff.mp a)
  · exact Or.inr (eq_of_le_of_finrank_eq le (by omega))

theorem rational_scale {u v : ℝ} {a : ℚ} (an : a≠0) (eq : v=(a:ℝ)*u) :
    ℚ⟮u⟯=ℚ⟮v⟯ := by
  have an' : (a:ℝ)≠0 := by exact_mod_cast an
  have rev : u=v/a := by rw [eq]; field_simp [an']
  apply le_antisymm
  · apply adjoin_simple_le_iff.mpr
    rw [rev]
    exact div_mem (mem_adjoin_simple_self ℚ v) ((ℚ⟮v⟯).algebraMap_mem a)
  · apply adjoin_simple_le_iff.mpr
    rw [eq]
    exact mul_mem ((ℚ⟮u⟯).algebraMap_mem a) (mem_adjoin_simple_self ℚ u)

/-- For nonzero normalized radicands A,B with AB a noncube, the cubic fields
coincide exactly if their oriented characters agree. -/
theorem radical_pair {a b : ℚ} (an : a≠0) (bn : b≠0)
    (prod : ¬ CubeValue (a*b)) {u v : ℝ} (hu : u^3=(a:ℝ)) (hv : v^3=(b:ℝ)) :
    (ℚ⟮u⟯=ℚ⟮v⟯ ↔ CubeValue (b/a)) ∧
    (ℚ⟮u⟯⊓ℚ⟮v⟯=⊥ ↔ ¬ CubeValue (b/a)) := by
  have equal : ℚ⟮u⟯=ℚ⟮v⟯ ↔ CubeValue (b/a) := by
    constructor
    · intro eq
      have nc : ¬CubeValue a := by
        intro ca
        have cb := (radical_bot hv).mp (eq ▸ (radical_bot hu).mpr ca)
        obtain ⟨r,rr⟩ := ca
        obtain ⟨s,ss⟩ := cb
        exact prod ⟨r*s,by rw [mul_pow,rr,ss]⟩
      have inside : v∈ℚ⟮u⟯ := eq ▸ mem_adjoin_simple_self ℚ v
      rcases pure_radicals nc an hu hv inside with ⟨r,rv⟩|⟨r,rv⟩|⟨r,rv⟩
      · obtain ⟨s,ss⟩ := (radical_bot hu).mp (eq.trans ((radical_bot hv).mpr
          ⟨r,by exact_mod_cast (show (r:ℝ)^3=(b:ℝ) by rw [←rv,hv])⟩))
        exact (nc ⟨s,ss⟩).elim
      · refine ⟨r,(eq_div_iff an).mpr ?_⟩
        exact_mod_cast (show (r:ℝ)^3*(a:ℝ)=(b:ℝ) by rw [←hu,←mul_pow,←rv,hv])
      · exfalso
        apply prod
        refine ⟨r*a,?_⟩
        have z : ((r:ℝ)*(a:ℝ))^3 = (a:ℝ)*(b:ℝ) := by rw [←hv,rv,←hu]; ring
        exact_mod_cast z
    · rintro ⟨r,rr⟩
      have val := (eq_div_iff an).mp rr
      have rn : r≠0 := by
        intro rz
        rw [rz,zero_pow (by decide : 3≠0),zero_mul] at val
        exact bn val.symm
      apply rational_scale rn
      apply (Odd.strictMono_pow (R:=ℝ) (by decide : Odd 3)).injective
      change v^3=((r:ℝ)*u)^3
      rw [mul_pow,hu,hv]; exact_mod_cast val.symm
  refine ⟨equal,?_⟩
  constructor
  · intro meet c
    have eq := equal.mpr c
    rw [←eq,inf_idem] at meet
    obtain ⟨r,rr⟩ := (radical_bot hu).mp meet
    obtain ⟨s,ss⟩ := (radical_bot hv).mp (eq ▸ meet)
    exact prod ⟨r*s,by rw [mul_pow,rr,ss]⟩
  · intro ne
    by_cases ca : CubeValue a
    · simp [(radical_bot hu).mpr ca]
    by_cases cb : CubeValue b
    · simp [(radical_bot hv).mpr cb]
    let I := ℚ⟮u⟯⊓ℚ⟮v⟯
    rcases trivial_or_all (radical_degree hu ca) (show I≤ℚ⟮u⟯ from inf_le_left) with z|l
    · exact z
    rcases trivial_or_all (radical_degree hv cb) (show I≤ℚ⟮v⟯ from inf_le_right) with z|r
    · exact z
    exact (ne (equal.mp (l.symm.trans r))).elim

/-- On the two actual middle elliptic abscissas the intersection test
involves only the ratio of the two gaps. The rational chart multipliers
can be removed by rational_scale. -/
theorem observed_pair {m h v : ℚ} (mn : m≠0) (hn : h≠0) (vn : v≠0)
    (non : ¬CubeValue (m*h*v)) {u w : ℝ} (hu : u^3=((m/h:ℚ):ℝ)) (hw : w^3=((m/v:ℚ):ℝ))
    {a b : ℚ} (an : a≠0) (bn : b≠0) (up : 0<u) (wp : 0<w) :
    (ℚ⟮abscissa a u⟯=ℚ⟮abscissa b w⟯ ↔ CubeValue (h/v)) ∧
    (ℚ⟮abscissa a u⟯⊓ℚ⟮abscissa b w⟯=⊥ ↔ ¬ CubeValue (h/v)) := by
  rw [coordinate_field an up hu,coordinate_field bn wp hw]
  have ratio : (m/v)/(m/h)=h/v := by field_simp [mn,hn,vn]
  simpa only [ratio] using radical_pair (div_ne_zero mn hn) (div_ne_zero mn vn)
    (no_inverse mn hn vn non) hu hw

/-- The two weak membership tests suffice as neither observed field can be
simultaneously rational with the other. Each equality test alone is exact. -/
theorem weak_tests {K L F G : IntermediateField ℚ ℝ} {honest : Prop}
    (f : finrank ℚ F=3) (g : finrank ℚ G=3) (one : honest ↔ K=F) (two : honest ↔ L=G)
    (cant : ¬(K=⊥ ∧ L=⊥)) : honest ↔ K≤F ∧ L≤G := by
  constructor
  · intro h; exact ⟨(one.mp h).le,(two.mp h).le⟩
  · rintro ⟨a,b⟩
    rcases trivial_or_all f a with k|k
    · rcases trivial_or_all g b with l|l
      · exact (cant ⟨k,l⟩).elim
      · exact two.mpr l
    · exact one.mpr k

theorem not_both_rational {a b : ℚ} (non : ¬CubeValue (a*b)) {u v : ℝ}
    (hu : u^3=(a:ℝ)) (hv : v^3=(b:ℝ)) : ¬(ℚ⟮u⟯=⊥ ∧ ℚ⟮v⟯=⊥) := by
  rintro ⟨x,y⟩
  obtain ⟨r,rr⟩ := (radical_bot hu).mp x
  obtain ⟨s,ss⟩ := (radical_bot hv).mp y
  exact non ⟨r*s,by rw [mul_pow,rr,ss]⟩

/-- Retain both actual rational chart factors of the two elliptic maps. -/
theorem scaled_coordinate {m d k : ℚ} (dp : 0<d) (kn : k≠0) {u : ℝ} (up : 0<u)
    (hu : u^3=(m:ℝ)) : ℚ⟮abscissa k ((d:ℝ)*u)⟯=ℚ⟮u⟯ := by
  have du : ((d:ℝ)*u)^3=((d^3*m:ℚ):ℝ) := by rw [mul_pow,hu]; push_cast; rfl
  rw [coordinate_field kn (mul_pos (by exact_mod_cast dp) up) du]
  exact (rational_scale dp.ne' rfl).symm

/-- Two actual abscissa memberships, with neither a trace condition nor
a demand that either one generate the expected field, decide the center. -/
theorem actual_weak {m h v x y w d f k l : ℚ} (mp : 0 < m) (hp : 0<h) (vp : 0<v)
    (xp : 0<x) (yp : 0<y) (wp : 0<w) (hx : h=m-x^3) (vy : v=m-y^3)
    (ww : w^3=m-h-v) (nh : ¬CubeValue h) (nv : ¬CubeValue v)
    (dp : 0<d) (fp : 0<f) (kn : k≠0) (ln : l≠0)
    {e a b : ℝ} (ep : 0<e) (ap : 0<a) (bp : 0<b)
    (em : e^3=(m:ℝ)) (ah : a^3=(h:ℝ)) (bv : b^3=(v:ℝ)) :
    (∃ q : ℚ, e=(q:ℝ)) ↔
      abscissa k ((d:ℝ)*(e/a)) ∈ ℚ⟮a⟯ ∧ abscissa l ((f:ℝ)*(e/b)) ∈ ℚ⟮b⟯ := by
  have ua : (e/a)^3=((m/h:ℚ):ℝ) := by rw [div_pow,em,ah]; push_cast; rfl
  have ub : (e/b)^3=((m/v:ℚ):ℝ) := by rw [div_pow,em,bv]; push_cast; rfl
  have forbidden := corner_noncube mp hp vp wp ww (by linarith : x^3=m-h) (by linarith : y^3=m-v)
  have no := not_both_rational (no_inverse mp.ne' hp.ne' vp.ne' forbidden) ua ub
  have dh := ninth_iff xp hp hx nh kn dp ap ep ah em
    (show (d:ℝ)*(e/a)=(d:ℝ)*e/a by ring)
  have dv := ninth_iff yp vp vy nv ln fp bp ep bv em
    (show (f:ℝ)*(e/b)=(f:ℝ)*e/b by ring)
  rw [←adjoin_simple_le_iff,←adjoin_simple_le_iff]
  apply weak_tests (radical_degree ah nh) (radical_degree bv nv) dh dv
  rwa [scaled_coordinate dp kn (div_pos ep ap) ua,scaled_coordinate fp ln (div_pos ep bp) ub]

/-- Trace determinant of (1,α,α²/b) when α³=a*b².
The maximal-order correction at three is explained in the report. -/
theorem order_discriminant (a b : ℤ) :
    Matrix.det (!![3,0,0; 0,0,3*a*b; 0,3*a*b,0] : Matrix (Fin 3) (Fin 3) ℤ)
      = -27*(a*b)^2 := by rw [Matrix.det_fin_three]; simp; ring

/-- The factor nine in the discriminant occurs precisely when the
3-adic unit radicand ab² is a cube. -/
theorem tame_at_three : ∀ a b : ZMod 9, a.val%3≠0 → b.val%3≠0 →
    (a^2=b^2 ↔ a*b^2=1 ∨ a*b^2= -1) := by
  decide +kernel

#print axioms scaled_coordinate
#print axioms actual_weak
#print axioms not_both_rational
#print axioms order_discriminant
#print axioms tame_at_three
#print axioms corner_noncube
#print axioms no_inverse
#print axioms radical_bot
#print axioms radical_degree
#print axioms trivial_or_all
#print axioms rational_scale
#print axioms radical_pair
#print axioms observed_pair
#print axioms weak_tests
end OMA.SemiMagicCubes.WholeSquareNinthFieldPair

