import WholeSquareParityCubeSum
import WholeSquareParityTieAlbanese
import WholeSquareShiftFinitenessBridge
import CubeProgressions

/-! Shifted rational scores on the ordinary tied chart. -/
namespace OMA.SemiMagicCubes.WholeSquareParityShiftedScores

def normalized (P : ℚ) := (P+2)/(P-1)

theorem shifted_sum {P Q R : ℚ} (p : P≠1) (q : Q≠1) (r : R≠1)
    (balance : P+Q+R=2+P*Q*R) : normalized P+normalized Q+normalized R=0 := by
  unfold normalized
  field_simp [sub_ne_zero.mpr p,sub_ne_zero.mpr q,sub_ne_zero.mpr r]
  linear_combination -3*balance

theorem harmonic_labels {x y z : ℚ} (x0 : x≠0) (y0 : y≠0) (z0 : z≠0) (yz : y-z≠0) :
    let l := (y-x)/(y-z)
    let P := WholeSquareParityTieAlbanese.value x y z
    let Q := WholeSquareParityTieAlbanese.value y z x
    let R := WholeSquareParityTieAlbanese.value z x y
    (l+1)*(y-z)=y*(Q+2) ∧ (2*l-1)*(y-z)= -x*(P+2) ∧
      (2-l)*(y-z)= -z*(R+2) := by
  dsimp [WholeSquareParityTieAlbanese.value]
  refine ⟨?_,?_,?_⟩ <;> field_simp [x0,y0,z0,yz] <;> ring

theorem normalized_ratio {P Q l : ℚ} (p : P≠1) (q : Q≠1)
    (eq : l*(2-P-P*Q)=Q-P) :
    (1+l)*normalized P=(1-2*l)*normalized Q := by
  unfold normalized
  field_simp [sub_ne_zero.mpr p,sub_ne_zero.mpr q]
  linear_combination -3*eq

theorem swapped_products {P Q R : ℚ} (h : P+Q+R=2+P*Q*R) :
    (1-P*Q)*(1-Q*R)=(1-Q)^2 ∧
    (P+2)*(R+2)+(2*Q+1)*(1-P*R)=9 ∧
    (2*P+1)*(2*R+1)+2*(Q+2)*(1-P*R)=9 := by
  exact ⟨by linear_combination -Q*h,by linear_combination 2*h,by linear_combination 2*h⟩

theorem square_mark {d q w : ℚ} (h : q^3+2=d*w^2) :
    (d^2*w)^2=(d*q)^3+2*d^3 := by linear_combination -(d^3)*h

theorem cube_mark {d q w : ℚ} (h : q^3+2=d*w^3) :
    (d*(q^3+1))^2=(d*q*w)^3+d^2 := by linear_combination d^2*q^3*h

theorem square_isogeny_exception {k d t : ℚ} (dn : d≠0)
    (h : 2*d^3=k^2*t^6) : k=4*(k*t^2/(2*d))^3 := by
  field_simp [dn]
  linear_combination 4*k*h

theorem no_square_exception {k d t X Y : ℚ} (dn : d≠0) (kn : k≠0)
    (xp : 0<X) (eq : Y^2=X^3+k^2) : 2*d^3≠k^2*t^6 := by
  intro h
  obtain hk := square_isogeny_exception dn h
  apply WholeSquareParityCubeSum.no_four_cube_class (D:=k/4) (X:=X) (Y:=Y) (div_ne_zero kn (by norm_num)) xp
    (by linear_combination eq)
  exact ⟨k*t^2/(2*d),(div_eq_iff (by norm_num)).mpr (by linear_combination hk)⟩

theorem two_square_excluded {q w : ℚ} (p : 0<q) : q^3+2≠2*w^2 := by
  intro h
  exact WholeSquareParityCubeSum.no_four_point (X:=2*q) (Y:=4*w)
    (by linarith) (by linear_combination -8*h)

theorem unit_cube_excluded {q w : ℚ} (p : 0<q) : q^3+2≠w^3 := by
  intro h
  rcases CubeProgressions.rational_cube_progression.mp
    (show w^3+(-q)^3=2*(1:ℚ)^3 by linear_combination -h) with h|h <;> linarith [h.1,h.2]

theorem cube_ne_two (q : ℚ) : q^3≠2 := by
  intro h
  rcases CubeProgressions.rational_cube_progression.mp
    (show q^3+(0:ℚ)^3=2*(1:ℚ)^3 by linear_combination h) with h|h <;> norm_num at h

/-- u and v are the repeated and singleton readings in the frame (P,Q,R).
The variable Q is the cubed score at the middle frame label. -/
def incidence (u v Q : ℚ) : Prop :=
  v*(1-u-u*Q)^2*(2*u-Q)=u*(u-Q-1)^2*(2-u*Q)

theorem frame_incidence {u v t Q : ℚ} (nz : Q+2≠0) (score : (Q+2)*(t+1)=1+u)
    (mark : v*(t+1-u)^2*(2*t+1)=u*t^2*(2*t+2-u)) : incidence u v Q := by
  have ht : t=(u-Q-1)/(Q+2) := (eq_div_iff nz).mpr (by linear_combination score)
  rw [ht] at mark
  field_simp [nz] at mark
  unfold incidence
  linear_combination mark

theorem score_chart {t u Q : ℚ} (h : (t+1)*Q= -(2*t+1-u)) :
    (Q+2)*(t+1)=1+u := by linear_combination h

theorem incidence_finite {u v : ℚ} (hn : u≠ -1) (hv : v≠u) :
    {Q : ℚ | incidence u v Q}.Finite := by
  let U := Polynomial.C u
  let V := Polynomial.C v
  let X := (Polynomial.X : Polynomial ℚ)
  let f := V*(1-U-U*X)^2*(2*U-X)-U*(U-X-1)^2*(2-U*X)
  have ev (q : ℚ) : f.eval q=v*(1-u-u*q)^2*(2*u-q)-u*(u-q-1)^2*(2-u*q) := by
    simp [f,U,V,X]
  have fn : f≠0 := by
    intro z
    have e := ev (-2)
    rw [z,Polynomial.eval_zero] at e
    have ex : 2*(v-u)*(1+u)^3=0 := by linear_combination -e
    exact (mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hv))
      (pow_ne_zero 3 (by intro eq; apply hn; linarith))) ex
  apply (Polynomial.finite_setOfPred_isRoot fn).subset
  intro q h
  change f.eval q=0
  rw [ev]; exact sub_eq_zero.mpr h

/-- One finite collection of Cartesian Mordell–Lang pieces on the ordinary
ordinate graph. Pieces may also contain points outside the physical image. -/
theorem finite_shifted_scores {A : Type*} (S : Set A) (u v Q : A → ℚ)
    (pieces : Set (Set (ℚ×ℚ) × Set ℚ)) (finite : pieces.Finite)
    (cover : ∀ a∈S,∃ B∈pieces,(u a,v a)∈B.1 ∧ Q a∈B.2)
    (graph : ∀ B∈pieces,∀ z∈B.1,∀ s∈B.2,incidence z.1 z.2 s)
    (ordinary : ∀ a∈S,u a≠ -1 ∧ v a≠u a) : (Q '' S).Finite := by
  classical
  let active := {B∈pieces | ∃ a∈S,(u a,v a)∈B.1}
  have fa : active.Finite := finite.subset fun _ h => h.1
  apply (fa.biUnion (fun B hB => show B.2.Finite from by
    obtain ⟨a,ha,mem⟩ := hB.2
    exact (incidence_finite (ordinary a ha).1 (ordinary a ha).2).subset
      fun _ hs => graph B hB.1 _ mem _ hs)).subset
  rintro _ ⟨a,ha,rfl⟩
  obtain ⟨B,hB,hu,hq⟩ := cover a ha
  exact Set.mem_iUnion₂.mpr ⟨B,⟨hB,a,ha,hu⟩,hq⟩

open WholeSquareShiftFinitenessBridge (points SmoothSexticFiniteness no_multiple_root)

theorem fixed_score_profiles (F : SmoothSexticFiniteness) {q : ℚ}
    (qp : 0<q) (ordinary : q^3≠1) :
    {z : ℚ×ℚ | 0<z.1 ∧ 0<z.2 ∧ z.1^3+q^3+z.2^3=2+z.1^3*q^3*z.2^3}.Finite := by
  let Q := q^3
  let L := (1-Q)^2
  have no1 : Q≠1 := ordinary
  have no2 : Q≠2 := cube_ne_two _
  have no0 : Q≠0 := (pow_pos qp _).ne'
  have l0 : L≠0 := pow_ne_zero 2 (sub_ne_zero.mpr (Ne.symm no1))
  have l1 : L≠1 := by
    intro e
    have z : Q*(Q-2)=0 := by dsimp [L] at e; linear_combination e
    exact (mul_ne_zero no0 (sub_ne_zero.mpr no2)) z
  have disc : (4*L-2)^2≠4*(1:ℚ) := by
    intro e
    have zz : 16*L*(L-1)=0 := by linear_combination e
    exact (mul_ne_zero (mul_ne_zero (by norm_num) l0) (sub_ne_zero.mpr l1)) zz
  have fs := F (4*L-2) 1 (no_multiple_root (by norm_num) (by exact_mod_cast disc))
  let recover := fun z : ℚ×ℚ => ((z.2+z.1^3+1)/(2*Q),(z.2+z.1^3+1)/(2*Q*z.1^3))
  let project := fun z : ℚ×ℚ => (z.1^3,z.2^3)
  apply Set.Finite.of_injOn (f:=project) (ht:=fs.image recover)
  · rintro ⟨p,r⟩ ⟨pp,rp,h⟩
    let t := p/r
    have tn : t≠0 := div_ne_zero pp.ne' rp.ne'
    have tr : t*r=p := div_mul_cancel₀ _ rp.ne'
    have bal : p^3+Q+r^3=2+p^3*Q*r^3 := h
    let y := 2*Q*p^3-(t^3+1)
    refine ⟨(t,y),?_,?_⟩
    · change y^2=t^6+(4*L-2)*t^3+1
      dsimp [y,L]
      rw [←tr] at bal ⊢
      linear_combination -4*Q*t^3*bal
    · dsimp [recover, project,y]
      refine Prod.ext ((div_eq_iff (mul_ne_zero (by norm_num) no0)).mpr (by ring)) ?_
      apply (div_eq_iff (mul_ne_zero (mul_ne_zero (by norm_num) no0) (pow_ne_zero 3 tn))).mpr
      rw [←tr]; ring
  · intro a _ b _ eq
    exact Prod.ext ((Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).injective
      (congrArg Prod.fst eq)) ((Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).injective
      (congrArg Prod.snd eq))

theorem finite_full_lifts {A : Type*} (F : SmoothSexticFiniteness) (S : Set A)
    (p q r : A → ℚ) (scores : (q '' S).Finite)
    (physical : ∀ a∈S, 0<p a ∧ 0<q a ∧ 0<r a ∧ (q a)^3≠1 ∧
      (p a)^3+(q a)^3+(r a)^3=2+(p a)^3*(q a)^3*(r a)^3)
    (full : ∀ i j k : ℚ,{a∈S | p a=i ∧ q a=j ∧ r a=k}.Finite) : S.Finite := by
  apply (scores.biUnion (fun j hj => show {a∈S | q a=j}.Finite from by
    obtain ⟨a,ha,rfl⟩ := hj
    have h := physical a ha
    apply ((fixed_score_profiles F h.2.1 h.2.2.2.1).biUnion (fun z _ =>
      full z.1 (q a) z.2)).subset
    rintro b ⟨hb,eq⟩
    obtain ⟨pb,_,rb,_,bal⟩ := physical b hb
    exact Set.mem_iUnion₂.mpr ⟨(p b,r b),⟨pb,rb,eq ▸ bal⟩,hb,rfl,eq,rfl⟩)).subset
  intro a ha
  exact Set.mem_iUnion₂.mpr ⟨q a,⟨a,ha,rfl⟩,ha,rfl⟩

/-- On a real elliptic direction, conjugating an equation for a pole
removes its real translation. -/
theorem conjugate_pole {G : Type*} [AddCommGroup G] (c : G →+ G) (m : ℤ)
    (z a b : G) (real : c a=a) (atPole : m • z+a=b) :
    m • (z-c z)=b-c b := by
  have e := congrArg c atPole
  rw [map_add,map_zsmul,real] at e
  rw [smul_sub,eq_sub_of_add_eq atPole,eq_sub_of_add_eq e]
  abel

/-- Divide the sum of principal parts by the common nonzero residue scale.
After conjugation locking, its coefficients are 0, ζ, and −conj(ζ), with
positive imaginary part in both nonzero cases. -/
theorem residues_cannot_cancel {i j k t : ℝ} (tp : 0<t)
    (hi : i=0 ∨ i=t) (hj : j=0 ∨ j=t) (hk : k=0 ∨ k=t)
    (used : i=t ∨ j=t ∨ k=t) : i+j+k≠0 := by
  rcases hi with h|h <;> rcases hj with g|g <;> rcases hk with f|f <;> grind

/-- The extra ordinary ramification of the companion cubic gives the
ordinate of the negative double on the normalized curve y²=x³+1. -/
def phi {F : Type*} [Field F] (u : F) := -u*(u-2)^3/(2*u-1)^3

theorem duplication_numerator {F : Type*} [Field F] {x y : F} (curve : x^3=y^2-1) :
    8*y^3*(1+y)-36*x^3*y^2+27*(x^3)^2= -(y+1)*(y-3)^3 := by rw [curve]; ring

theorem chord_numerator {F : Type*} [Field F] [CharZero F] {x y : F} (yn : y≠0) :
    let m := 3*x^2/(2*y)
    8*y^3*(1+y-m*(3*x-m^2))=8*y^3*(1+y)-36*x^3*y^2+27*(x^3)^2 := by
  dsimp; field_simp [yn]; ring

theorem duplication_read {F : Type*} [Field F] [CharZero F] {x y : F}
    (yn : y≠0) (curve : x^3=y^2-1) :
    let m := 3*x^2/(2*y)
    (1+y-m*(3*x-m^2))/2=phi ((y+1)/2) := by
  dsimp only
  have e := (chord_numerator (x:=x) yn).trans (duplication_numerator curve)
  let s := 1+y-3*x^2/(2*y)*(3*x-(3*x^2/(2*y))^2)
  change s/2=phi ((y+1)/2)
  change 8*y^3*s= -(y+1)*(y-3)^3 at e
  calc s/2 = (8*y^3*s)/(16*y^3) := by field_simp [yn]; ring
       _ = _ := by
         rw [e]; unfold phi
         rw [show 2*((y+1)/2)-1=y by ring]
         field_simp [yn]; ring

theorem contact_factor {F : Type*} [CommRing F] (u Q : F) :
    (u-2)^3*(1-u-u*Q)^2*(2*u-Q)+(2*u-1)^3*(u-Q-1)^2*(2-u*Q)=
    (u-1)*(u+1)^3*(Q-1)^2*(2*(u-1)^2-u*Q) := by ring

/-- This numerator identity also gives equality of the two first jets
in any local ring at an ordinary point of Q=1. -/
theorem contact_identity {F : Type*} [CommRing F] {u v Q : F}
    (graph : v*(1-u-u*Q)^2*(2*u-Q)=u*(u-Q-1)^2*(2-u*Q)) :
    ((2*u-1)^3*v+u*(u-2)^3)*(1-u-u*Q)^2*(2*u-Q)=
      u*(u-1)*(u+1)^3*(Q-1)^2*(2*(u-1)^2-u*Q) := by
  linear_combination (2*u-1)^3*graph + u*contact_factor u Q

theorem contact_unit {F : Type*} [CommRing F] (u : F) :
    (1-u-u*1)^2*(2*u-1)=(2*u-1)^3 ∧ (2*u-1)^3+u*(u-2)^3=(u-1)*(u+1)^3 := by
  constructor <;> ring

theorem residual_score {u v Q : ℚ} (graph : incidence u v Q)
    (doubling : (2*u-1)^3*v= -u*(u-2)^3)
    (u0 : u≠0) (u1 : u≠1) (hm : u≠ -1) (q1 : Q≠1) :
    u*Q=2*(u-1)^2 := by
  have e := contact_identity graph
  rw [doubling,neg_mul,neg_add_cancel,zero_mul,zero_mul] at e
  have nz : u*(u-1)*(u+1)^3*(Q-1)^2≠0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero u0 (sub_ne_zero.mpr u1))
      (pow_ne_zero 3 (by intro h; apply hm; linarith))) (pow_ne_zero 2 (sub_ne_zero.mpr q1))
  exact (sub_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_left nz)).symm

theorem residual_twist_cube {u q k w : ℚ} (u0 : u≠0) (w0 : w≠0) (q0 : q≠0)
    (mark : 4*u*(1-u)=k*w^3) (score : u*q^3=2*(u-1)^2) :
    ∃ t : ℚ,k=t^3 := by
  have square : k^2=(2*u*q/w^2)^3 := by
    apply mul_right_cancel₀ (pow_ne_zero 6 w0)
    calc
      k^2*w^6 = (k*w^3)^2 := by ring
      _ = (4*u*(1-u))^2 := by rw [mark]
      _ = 8*u^3*q^3 := by linear_combination -8*u^2*score
      _ = (2*u*q/w^2)^3*w^6 := by field_simp [w0]; ring
  let b := 2*u*q/w^2
  have bn : b≠0 := div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) u0) q0) (pow_ne_zero 2 w0)
  refine ⟨k/b,?_⟩
  rw [div_pow]
  apply (eq_div_iff (pow_ne_zero 3 bn)).mpr
  change k^2=b^3 at square
  rw [←square]; ring

theorem no_physical_doubling {u v q k w : ℚ} (graph : incidence u v (q^3))
    (u0 : u≠0) (u1 : u≠1) (hm : u≠ -1) (q1 : q^3≠1) (q0 : q≠0) (w0 : w≠0)
    (mark : 4*u*(1-u)=k*w^3) (nc : ¬∃ t : ℚ,k=t^3) :
    (2*u-1)^3*v≠ -u*(u-2)^3 := by
  intro e
  exact nc (residual_twist_cube u0 w0 q0 mark (residual_score graph e u0 u1 hm q1))

theorem ordinary_after_double {F : Type*} [Field F] {u : F} (a : u≠0)
    (b : u≠2) (c : 2*u-1≠0) (d : u≠1) (e : u+1≠0) :
    phi u≠0 ∧ phi u≠1 := by
  have p := pow_ne_zero 3 c
  refine ⟨div_ne_zero (mul_ne_zero (neg_ne_zero.mpr a) (pow_ne_zero 3 (sub_ne_zero.mpr b))) p,?_⟩
  intro eq
  have h := (div_eq_iff p).mp eq
  have z : (u-1)*(u+1)^3=0 := by linear_combination (contact_unit u).2.symm-h
  exact (mul_ne_zero (sub_ne_zero.mpr d) (pow_ne_zero 3 e)) z

theorem affine_agreement {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    {f g : G →+ H} {a b : H} (slope : f=g) {z : G} (touch : f z+a=g z+b) :
    ∀ x : G,f x+a=g x+b := by
  subst g
  have e := add_left_cancel touch
  intro x; rw [e]


theorem shifted_companions {F : Type*} [CommRing F] {l P Q R : F}
    (q : (1+l*P)*Q=2*l+(1-l)*P) (r : (1+(1-l)*P)*R=2*(1-l)+l*P) :
    (1+l*P)*(Q+2)=(1+l)*(P+2) ∧ (1+(1-l)*P)*(R+2)=(2-l)*(P+2) := by
  exact ⟨by linear_combination q, by linear_combination r⟩

theorem pole_control :
    let P : ℚ := -2
    let Q : ℚ := -2
    let R : ℚ := -2
    let T := (1-Q)/(P-1)
    let L := (P-1)^2/(1-P*Q)
    let X : ℚ := 2
    T= -1 ∧ L= -3 ∧ 1-X= -1 ∧ 1-T*X=3 ∧ 1-L/X=5/2 ∧ 1-T*L/X= -1/2 ∧
      1-P*Q= -3 ∧ 1-Q*R= -3 ∧ 1-R*P= -3 := by norm_num

theorem common_shift_depth {p : ℕ} [Fact p.Prime] {a b u v : ℚ} (an : a≠0)
    (bn : b≠0) (un : u≠0) (vn : v≠0) (eq : a*u=b*v)
    (au : padicValRat p a=0) (bu : padicValRat p b=0) :
    padicValRat p u=padicValRat p v := by
  have e := congrArg (padicValRat p) eq
  rwa [padicValRat.mul an un,padicValRat.mul bn vn,au,bu,zero_add,zero_add] at e

/-- At fixed square or cube representative the splitting or contact argument
supplies finitely many cubed-score readings. The remaining inputs are the
usual smooth-sextic finiteness and fixed full-profile fibres. -/
theorem finite_from_readings {A : Type*} (F : SmoothSexticFiniteness) (S : Set A)
    (p q r : A → ℚ) (readings : ((fun a => (q a)^3) '' S).Finite)
    (physical : ∀ a∈S, 0<p a ∧ 0<q a ∧ 0<r a ∧ (q a)^3≠1 ∧
      (p a)^3+(q a)^3+(r a)^3=2+(p a)^3*(q a)^3*(r a)^3)
    (full : ∀ i j k : ℚ,{a∈S | p a=i ∧ q a=j ∧ r a=k}.Finite) : S.Finite := by
  apply finite_full_lifts F S p q r _ physical full
  apply Set.Finite.of_injOn (f:=fun a : ℚ => a^3) (ht:=readings)
  · rintro _ ⟨a,ha,rfl⟩
    exact ⟨a,ha,rfl⟩
  · exact (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).injective.injOn


/-- A nonzero integer multiple of an angular difference of infinite order
cannot be torsion. This covers the other moving projection at the chosen pole. -/
theorem angular_order {G : Type*} [AddCommGroup G] {D z : G} {m n h : ℤ}
    (infinite : Function.Injective (fun a : ℤ => a • D)) (base : m • z=D)
    (nn : n≠0) (hn : h≠0) : h • (n • z)≠0 := by
  intro zero
  have eh : (h*n) • D=(0:ℤ) • D := by
    calc (h*n) • D = m • (h • (n • z)) := by
           rw [←base,←mul_smul,←mul_smul,←mul_smul]
           congr 1; ring
         _ = (0:ℤ) • D := by rw [zero,smul_zero,zero_smul]
  exact (mul_ne_zero hn nn) (infinite eh)

/-- The first-jet calculation applies in the local ring modulo the square
of its maximal ideal. Ordinary at Q=1 makes the cancelled factor a unit. -/
theorem identical_first_jet {F : Type*} [CommRing F] {u v Q : F}
    (graph : v*(1-u-u*Q)^2*(2*u-Q)=u*(u-Q-1)^2*(2-u*Q))
    (near : (Q-1)^2=0) (ordinary : IsUnit ((1-u-u*Q)^2*(2*u-Q))) :
    (2*u-1)^3*v= -u*(u-2)^3 := by
  have e := contact_identity graph
  rw [near,mul_zero,zero_mul] at e
  rw [mul_assoc] at e
  have z := ordinary.mul_left_inj.mp (show
    ((2*u-1)^3*v+u*(u-2)^3)*((1-u-u*Q)^2*(2*u-Q))=
    0*((1-u-u*Q)^2*(2*u-Q)) by simpa using e)
  linear_combination z

/-- Each nonconstant score projection on a resonant Mordell–Lang piece
would give contact at a nonreal pole, hence affine agreement on a direction
through its physical base. The latter is the explicit geometric input. -/
theorem finite_resonant_readings {A : Type*} (S : Set A) (u v q w : A → ℚ) (k : ℚ)
    (nc : ¬∃ t : ℚ,k=t^3) (pieces : Set (Set A)) (fp : pieces.Finite)
    (cover : ∀ a∈S, ∃ B∈pieces,a∈B)
    (physical : ∀ a∈S, u a≠0 ∧ u a≠1 ∧ u a≠ -1 ∧ (q a)^3≠1 ∧ q a≠0 ∧ w a≠0 ∧
      4*u a*(1-u a)=k*(w a)^3 ∧ incidence (u a) (v a) ((q a)^3))
    (contact : ∀ B∈pieces,∀ a∈S,a∈B → ¬(q '' (B∩S)).Subsingleton →
      (2*u a-1)^3*v a= -(u a)*(u a-2)^3) : (q '' S).Finite := by
  classical
  have single (B) (hB : B∈pieces) : (q '' (B∩S)).Subsingleton := by
    by_contra hn
    by_cases nonempty : (B∩S).Nonempty
    · obtain ⟨a,ha,hs⟩ := nonempty
      obtain ⟨a0,a1,am,q1,q0,w0,mark,graph⟩ := physical a hs
      exact no_physical_doubling graph a0 a1 am q1 q0 w0 mark nc (contact B hB a hs ha hn)
    · rw [Set.not_nonempty_iff_eq_empty.mp nonempty,Set.image_empty] at hn
      exact hn Set.subsingleton_empty
  apply (fp.biUnion (fun B hB => (single B hB).finite)).subset
  rintro _ ⟨a,ha,rfl⟩
  obtain ⟨B,hB,mem⟩ := cover a ha
  exact Set.mem_iUnion₂.mpr ⟨B,hB,a,⟨mem,ha⟩,rfl⟩


/-- The projective determinant test still works when the harmonic parameter
has a pole. The two shifted numerators then reduce to units. -/
theorem ordinary_shift_units {F : Type*} [Field F] {a b P : F} (atPole : P= -2)
    (out : (a+b)*(2*a-b)*(a-2*b)≠0) :
    b+a*P≠0 ∧ b+(b-a)*P≠0 ∧ a+b≠0 ∧ 2*b-a≠0 := by
  rcases mul_ne_zero_iff.mp out with ⟨hit,last⟩
  rcases mul_ne_zero_iff.mp hit with ⟨first,middle⟩
  subst P
  refine ⟨?_,?_,first,?_⟩ <;> intro z
  · apply middle; linear_combination -z
  · apply middle; linear_combination z
  · apply last; linear_combination -z

theorem aligned_shift_product {l P Q r T A C : ℚ} (pn : P+2≠0)
    (a : A*(Q+2)=(1+l)*(P+2)) (c : C*(r^3+2)=(2-l)*(P+2))
    (t : A*T=2*l-1) (t1 : A*(T-1)= -r^3*C) :
    (4*T*(T-1))*(P+2)*(Q+2)*(r^3+2)*(1+l)^2=
      -4*r^3*(2*l-1)*(2-l)*(Q+2)^3 := by
  have one : T*((1+l)*(P+2))=(2*l-1)*(Q+2) := by
    rw [←a,←t]; ring
  have two : (T-1)*((1+l)*(r^3+2))= -r^3*(2-l)*(Q+2) := by
    apply mul_right_cancel₀ pn
    calc _ = (A*(T-1))*(Q+2)*(r^3+2) := by rw [show (T-1)*((1+l)*(r^3+2))*(P+2)=(T-1)*((1+l)*(P+2))*(r^3+2) by ring,←a]; ring
         _ = -r^3*(2-l)*(Q+2)*(P+2) := by
           rw [t1]; linear_combination -r^3*(Q+2)*c
  have e := congrArg₂ (fun x y : ℚ => x*y) one two
  linear_combination 4*(Q+2)*e

theorem aligned_shift_class {l P Q r T : ℚ} (ln : 1+l≠0)
    (id : (4*T*(T-1))*(P+2)*(Q+2)*(r^3+2)*(1+l)^2=
      -4*r^3*(2*l-1)*(2-l)*(Q+2)^3) :
    (4*T*(T-1))*(P+2)*(Q+2)*(r^3+2)=
      (4*(2*l-1)*(2-l)*(1+l))*(-r*(Q+2)/(1+l))^3 := by
  calc _ = (-4*r^3*(2*l-1)*(2-l)*(Q+2)^3)/(1+l)^2 :=
         (eq_div_iff (pow_ne_zero 2 ln)).mpr id
       _ = _ := by field_simp [ln]


/-- Retains the sign of the individual pole together with its multiplier. -/
theorem signed_multiplier {G : Type*} [AddCommGroup G] {D z : G} {m n j : ℤ}
    (infinite : Function.Injective (fun a : ℤ => a • D)) (base : m • z=D)
    (hit : n • z=j • D) : n=j*m := by
  apply infinite
  calc n • D = (n*m) • z := by rw [←base,mul_smul]
       _ = (j*m) • D := by rw [mul_comm n m,mul_smul,hit,mul_comm j m,mul_smul]

theorem residue_phase {s : ℂ} (root : s^2+s+1=0) : (-s^2).im=s.im := by
  have e : -s^2=s+1 := by linear_combination -root
  simp [e]

def shiftedClass (n : ℕ) (d q : ℚ) : Prop := ∃ w : ℚ,q^3+2=d*w^n

theorem finite_iff_shift_menu {A : Type*} (S : Set A) (q : A → Fin 3 → ℚ)
    (square : ∀ i d,{a∈S | shiftedClass 2 d (q a i)}.Finite)
    (cube : ∀ i d,{a∈S | shiftedClass 3 d (q a i)}.Finite) :
    S.Finite ↔ ∃ D : Set ℚ,D.Finite ∧ ∀ a∈S,∃ i,∃ d∈D,
      shiftedClass 2 d (q a i) ∨ shiftedClass 3 d (q a i) := by
  constructor
  · intro fs
    refine ⟨(fun a => (q a 0)^3+2) '' S,fs.image _,?_⟩
    intro a ha
    exact ⟨0,_,⟨a,ha,rfl⟩,Or.inl ⟨1,by simp⟩⟩
  · rintro ⟨D,fd,hit⟩
    let V := fun i d => {a∈S | shiftedClass 2 d (q a i)} ∪ {a∈S | shiftedClass 3 d (q a i)}
    have fm : (⋃ i : Fin 3,⋃ d∈D,V i d).Finite :=
      Set.finite_iUnion (fun i => fd.biUnion (fun d _ => (square i d).union (cube i d)))
    apply fm.subset
    intro a ha
    obtain ⟨i,d,hd,z⟩ := hit a ha
    exact Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion₂.mpr ⟨d,hd,z.elim (fun h => Or.inl ⟨ha,h⟩)
      (fun h => Or.inr ⟨ha,h⟩)⟩⟩

/-- The nonconstant-direction hypothesis records the three normalized
imaginary residues and their required cancellation on the elliptic source. -/
theorem three_cubic_profiles {A M : Type*} (S : Set A) (profile : A → M)
    (pieces : Set (Set M)) (fp : pieces.Finite)
    (cover : ∀ a∈S,∃ B∈pieces,profile a∈B)
    (direction : ∀ B∈pieces,¬(B∩(profile '' S)).Subsingleton →
      ∃ i j k t : ℝ,0<t ∧ (i=0 ∨ i=t) ∧ (j=0 ∨ j=t) ∧
        (k=0 ∨ k=t) ∧ (i=t ∨ j=t ∨ k=t) ∧ i+j+k=0)
    (fibres : ∀ m,{a∈S | profile a=m}.Finite) : S.Finite := by
  have fm : (profile '' S).Finite := by
    apply (fp.biUnion (fun B hB => show (B∩(profile '' S)).Finite from by
      suffices h : (B∩(profile '' S)).Subsingleton from h.finite
      by_contra hn
      obtain ⟨i,j,k,t,tp,hi,hj,hk,hit,e⟩ := direction B hB hn
      exact residues_cannot_cancel tp hi hj hk hit e)).subset
    rintro m ⟨a,ha,rfl⟩
    obtain ⟨B,hB,mem⟩ := cover a ha
    exact Set.mem_iUnion₂.mpr ⟨B,hB,mem,a,ha,rfl⟩
  apply (fm.biUnion (fun m _ => fibres m)).subset
  intro a ha
  exact Set.mem_iUnion₂.mpr ⟨profile a,⟨a,ha,rfl⟩,ha,rfl⟩


/-- The two pairs of rational axial roots give the same shifted middle
score, and all three numerators lie in the two aligned score parameters. -/
theorem four_arms {P Q R T X Z a b c d : ℚ}
    (ax : a^3=1-X) (atx : b^3=1-T*X) (az : c^3=1-Z) (atz : d^3=1-T*Z)
    (mid : R=1-T*X*Z) (pr : P*R=1-X*Z) (qr : Q*R=1-T^2*X*Z) :
    R+2=3-(1-a^3)*(1-d^3) ∧ R+2=3-(1-b^3)*(1-c^3) ∧
    (P+2)*R=3-(1+2*T)*X*Z ∧ (Q+2)*R=3-(T^2+2*T)*X*Z := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [ax,atz,mid]; ring
  · rw [atx,az,mid]; ring
  · linear_combination pr+2*mid
  · linear_combination qr+2*mid


/-- Extends equality of the two first jets to the physical base.
At the ordinary value, étaleness supplies the same value of the two
deck-aligned lifts and equality of their tangent maps. In characteristic
zero differentiation is injective on the elliptic homomorphisms. -/
theorem doubling_from_ordinary_contact {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    {J : Type*} [CommRing J] {L : Type*} {U V Q : J}
    (graph : V*(1-U-U*Q)^2*(2*U-Q)=U*(U-Q-1)^2*(2-U*Q))
    (near : (Q-1)^2=0) (unit : IsUnit ((1-U-U*Q)^2*(2*U-Q)))
    (f g : G →+ H) (a b : H) (pole base : G)
    (diff : (G →+ H) → L) (faithful : Function.Injective diff)
    (deck : (2*U-1)^3*V= -U*(U-2)^3 → f pole+a=g pole+b ∧ diff f=diff g)
    {u v : ℚ} (read : f base+a=g base+b → (2*u-1)^3*v= -u*(u-2)^3) :
    (2*u-1)^3*v= -u*(u-2)^3 := by
  obtain ⟨hit,slope⟩ := deck (identical_first_jet graph near unit)
  exact read (affine_agreement (faithful slope) hit base)

theorem nonzero_digit_positive {p : ℕ} [Fact p.Prime] {q : ℚ} (qp : 0<q)
    (two : padicValRat p (2:ℚ)=0) (digit : padicValRat p (q^3+2)%3≠0) :
    0<padicValRat p (q^3+2) := by
  have nz : q^3+2≠0 := by positivity
  by_cases neg : padicValRat p (q^3)<padicValRat p (2:ℚ)
  · have eq := padicValRat.add_eq_of_lt nz (pow_ne_zero 3 qp.ne') (by norm_num) neg
    rw [eq,padicValRat.pow] at digit
    omega
  · have e := padicValRat.min_le_padicValRat_add (p:=p) nz
    rw [min_eq_right (not_lt.mp neg),two] at e
    omega


/-- The companion pencil has critical values 0,1,∞ and Phi(u).
The fourth critical point is the score Q=1. -/
theorem companion_derivative {F : Type*} [CommRing F] (u t : F) :
    (2*u*t*(2*t+2-u)+2*u*t^2)*((t+1-u)^2*(2*t+1))-
      (u*t^2*(2*t+2-u))*(2*(t+1-u)*(2*t+1)+2*(t+1-u)^2)=
      -2*u*(u-1)*t*(t+1-u)*(t+1)*(3*t+2-u) ∧
    u*t^2*(2*t+2-u)-(t+1-u)^2*(2*t+1)=(u-1)*(t+1)^2*(2*t+1-u) := by
  constructor <;> ring

theorem opponent_parameter {F : Type*} [CommRing F] {t u P : F}
    (score : t*P= -(2*t+2-u)) : (P+2)*t=u-2 := by linear_combination score

theorem fourth_critical {F : Type*} [Field F] [CharZero F] {t u v : F}
    (critical : 3*t+2-u=0) (graph : v*(t+1-u)^2*(2*t+1)=u*t^2*(2*t+2-u)) :
    (2*u-1)^3*v= -u*(u-2)^3 := by
  have ht : t=(u-2)/3 := by linear_combination critical/3
  rw [ht] at graph
  linear_combination 27*graph

/-- CRT preserves previous finite reduction conditions while prescribing
the valuation of the integer multiplier at a fresh prime. -/
theorem tune_multiple (L p n : ℕ) (co : L.Coprime (p^(n+1))) :
    ∃ m : ℕ,m≡1 [MOD L] ∧ m≡p^n [MOD p^(n+1)] :=
  ⟨_,(Nat.chineseRemainder co 1 (p^n)).property⟩

theorem tune_depth (e : ℕ) : (e+(1+6-(e%6))%6)%6=1 := by omega


/-- With the repeated reading reducing to -1, this companion identity
measures the depth of the singleton flex without an assumption on c. -/
theorem singleton_gap {F : Type*} [CommRing F] {u v Q : F}
    (graph : v*(1-u-u*Q)^2*(2*u-Q)=u*(u-Q-1)^2*(2-u*Q)) :
    (v-1)*(1-u-u*Q)^2*(2*u-Q)=(1-u)*Q*(1+u)^3 := by linear_combination graph

theorem harmonic_forms {F : Type*} [CommRing F] (u Q : F) :
    1-u-u*Q=(Q+2)-(u+1)*(Q+1) ∧ 2*u-Q= -(Q+2)+2*(u+1) ∧
    1-(-1 : F)-(-1)*Q=Q+2 ∧ 2*(-1 : F)-Q= -(Q+2) ∧
    (1-u)*0-u= -u ∧ 2*u*0-1= -1 := by exact ⟨by ring,by ring,by ring,by ring,by ring,by ring⟩

theorem local_gap_depth {p : ℕ} [Fact p.Prime] {a b q v u : ℚ}
    (an : a≠0) (bn : b≠0) (qn : q≠0) (vn : v-1≠0) (un : 1+u≠0) (um : 1-u≠0)
    (unit : padicValRat p (1-u)=0)
    (relation : (v-1)*a^2*b=(1-u)*q^3*(1+u)^3) :
    padicValRat p (v-1)+2*padicValRat p a+padicValRat p b=
      3*padicValRat p q+3*padicValRat p (1+u) := by
  have e := congrArg (padicValRat p) relation
  rw [padicValRat.mul (mul_ne_zero vn (pow_ne_zero 2 an)) bn,
      padicValRat.mul vn (pow_ne_zero 2 an),padicValRat.pow,
      padicValRat.mul (mul_ne_zero um (pow_ne_zero 3 qn)) (pow_ne_zero 3 un),
      padicValRat.mul um (pow_ne_zero 3 qn),padicValRat.pow,padicValRat.pow,unit] at e
  omega

theorem depth_away_from_shift {n e t a b : ℤ}
    (balance : n+2*a+b=3*t+3*e)
    (unitA : a=min 0 (3*t)) (unitB : b=min 0 (3*t)) :
    n=3*(e+t-3*min 0 t) ∧ 3*e≤n := by omega

theorem lost_depth {n e d a b : ℤ} (balance : n+2*a+b=3*e)
    (forms : d<e → a=d ∧ b=d) :
    3*e≤3*max 0 d+max 0 n := by
  by_cases small : d<e
  · obtain ⟨_,_⟩ := forms small
    omega
  · omega

theorem two_at_61 : (2 : ZMod 61)^20=47 ∧ ¬∃ t : ZMod 61,t^3=2 := by decide


theorem double_at_61 :
    let s : ZMod 61 := 35
    let x := s^2-2*12
    (2*48)*s=3*12^2 ∧ x≠0 ∧ s*(12-x)-48=0 := by decide

/-- On the explicit subgroup at k=24, n=2 mod 4 forces m=0 mod 4.
The reduction input says that a harmonic repeated mark has singleton at a flex. -/
theorem four_period_sieve {G : Type*} [AddCommGroup G] {g t : G} {n m a b : ℤ}
    (order : ∀ i : ℤ,i • g=0 ↔ 4∣i) (flex : (3:ℤ) • t=0) (hit : n%4=2)
    (reduction : (∃ j : ℤ,(-2:ℤ) • (n • g+a • t)=j • t) →
      (3:ℤ) • (n • g+a • t)≠0 → (3:ℤ) • (m • g+b • t)=0) : 4∣m := by
  have clear (i j : ℤ) : (3:ℤ) • (i • g+j • t)=(3*i) • g := by
    rw [smul_add,smul_comm (3:ℤ) j t,flex,smul_zero,add_zero,mul_smul]
  have first : (-2*n) • g=0 := (order _).mpr (by omega)
  have ex : ∃ j : ℤ,(-2:ℤ) • (n • g+a • t)=j • t := by
    refine ⟨-2*a,?_⟩
    rw [smul_add,←mul_smul,←mul_smul,first,zero_add]
  have active : (3:ℤ) • (n • g+a • t)≠0 := by
    rw [clear,ne_eq,order]
    omega
  have out := reduction ex active
  rw [clear,order] at out
  omega


#print axioms double_at_61
#print axioms four_period_sieve
#print axioms singleton_gap
#print axioms harmonic_forms
#print axioms local_gap_depth
#print axioms depth_away_from_shift
#print axioms lost_depth
#print axioms two_at_61
#print axioms companion_derivative
#print axioms opponent_parameter
#print axioms fourth_critical
#print axioms tune_multiple
#print axioms tune_depth
#print axioms doubling_from_ordinary_contact
#print axioms nonzero_digit_positive
#print axioms four_arms
#print axioms signed_multiplier
#print axioms residue_phase
#print axioms finite_iff_shift_menu
#print axioms three_cubic_profiles
#print axioms ordinary_shift_units
#print axioms aligned_shift_product
#print axioms aligned_shift_class
#print axioms angular_order
#print axioms identical_first_jet
#print axioms finite_resonant_readings
#print axioms shifted_companions
#print axioms pole_control
#print axioms common_shift_depth
#print axioms finite_from_readings
#print axioms duplication_numerator
#print axioms chord_numerator
#print axioms duplication_read
#print axioms contact_factor
#print axioms contact_identity
#print axioms contact_unit
#print axioms residual_score
#print axioms residual_twist_cube
#print axioms no_physical_doubling
#print axioms ordinary_after_double
#print axioms affine_agreement
#print axioms shifted_sum
#print axioms harmonic_labels
#print axioms normalized_ratio
#print axioms swapped_products
#print axioms square_mark
#print axioms cube_mark
#print axioms square_isogeny_exception
#print axioms no_square_exception
#print axioms two_square_excluded
#print axioms unit_cube_excluded
#print axioms cube_ne_two
#print axioms frame_incidence
#print axioms score_chart
#print axioms incidence_finite
#print axioms finite_shifted_scores
#print axioms fixed_score_profiles
#print axioms finite_full_lifts
#print axioms conjugate_pole
#print axioms residues_cannot_cancel

end OMA.SemiMagicCubes.WholeSquareParityShiftedScores
