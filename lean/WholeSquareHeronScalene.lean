import CubeProgressions
import WholeSquareHeronSixShapes
import WholeSquareRarityCornerProduct
import Mathlib.Algebra.QuadraticAlgebra.Basic

/-! At least five scalene physical Heron coefficient triples. -/
namespace OMA.SemiMagicCubes.WholeSquareHeronScalene

open WholeSquareUnitaryCubes
open WholeSquareUnitaryMordellLedger (transpose trace_transpose disc_transpose)
open WholeSquareHeronSixShapes (Index packet shape shape_injective signedHeron)

def Tied {α : Type*} (a b c : α) : Prop := a = b ∨ a = c ∨ b = c

private theorem tied_swap {α : Type*} {a b c : α} : Tied a b c ↔ Tied b a c := by
  unfold Tied
  tauto

private theorem tied_iff {α : Type*} (p : I → α) :
    Tied (p 0) (p 1) (p 2) ↔ ¬ Function.Injective p := by
  constructor
  · intro ht hi
    rcases ht with e | e | e
    · exact (by decide : (0 : I) ≠ 1) (hi e)
    · exact (by decide : (0 : I) ≠ 2) (hi e)
    · exact (by decide : (1 : I) ≠ 2) (hi e)
  · intro h
    by_contra ht
    apply h
    intro i j eq
    fin_cases i <;> fin_cases j
    all_goals first | rfl | exact (ht (Or.inl eq)).elim | exact (ht (Or.inl eq.symm)).elim |
      exact (ht (Or.inr (Or.inl eq))).elim | exact (ht (Or.inr (Or.inl eq.symm))).elim |
      exact (ht (Or.inr (Or.inr eq))).elim | exact (ht (Or.inr (Or.inr eq.symm))).elim

private theorem tied_at {α : Type*} (p : I → α) :
    (¬ Function.Injective p) ↔ ∃ k : I, p (first k) = p (second k) := by
  rw [← tied_iff]
  constructor
  · rintro (e | e | e)
    · exact ⟨0,e⟩
    · exact ⟨1,e⟩
    · exact ⟨2,e⟩
  · rintro ⟨k,e⟩
    fin_cases k
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr e)

private theorem positioned_tie {α : Type*} (p : I → α) (k : I) :
    Tied (p (first k)) (p (second k)) (p (third k)) ↔ ¬ Function.Injective p := by
  rw [← tied_iff]
  fin_cases k <;> simp only [first, second, third, Tied] <;> tauto

private theorem cube_mono : StrictMono (fun x : ℚ => x^3) :=
  Odd.strictMono_pow (by decide : Odd 3)

private theorem mixed_ordered {x X y Y c d : ℚ}
    (xp : 0 < x) (yp : 0 < y)
    (hx : x < X) (hy : y < Y)
    (balance : (x*y)^3+(X*Y)^3-c^3 = (x*Y)^3+(X*y)^3-d^3)
    (left : Tied (x*y) (X*Y) c) (right : Tied (x*Y) (X*y) d) : False := by
  have Xp := xp.trans hx
  have Yp := yp.trans hy
  have lo₁ : x*y < x*Y := mul_lt_mul_of_pos_left hy xp
  have lo₂ : x*y < X*y := mul_lt_mul_of_pos_right hx yp
  have hi₁ : x*Y < X*Y := mul_lt_mul_of_pos_right hx Yp
  have hi₂ : X*y < X*Y := mul_lt_mul_of_pos_left hy Xp
  have extreme : (x*y)^3+(X*Y)^3-c^3 = (x*y)^3 ∨
      (x*y)^3+(X*Y)^3-c^3 = (X*Y)^3 := by
    rcases left with e | e | e
    · exact ((lo₁.trans hi₁).ne e).elim
    · right
      rw [← e]
      ring
    · left
      rw [← e]
      ring
  rcases right with e | e | e
  · have h (z : ℚ) (hz : z < x*Y ∨ x*Y < z)
        (eq : (x*y)^3+(X*Y)^3-c^3 = z^3) : False := by
      have ap : d^3+z^3 = 2*(x*Y)^3 := by
        rw [← e] at balance
        linarith only [balance,eq]
      rcases CubeProgressions.rational_cube_progression.mp ap with ⟨_,u⟩ | ⟨u,_⟩
      · exact hz.elim (fun lt => lt.ne u.symm) (fun lt => lt.ne u)
      · exact (mul_pos xp Yp).ne' u
    exact extreme.elim (h (x*y) (Or.inl lo₁)) (h (X*Y) (Or.inr hi₁))
  · rw [← e] at balance
    rcases extreme with eq | eq
    · linarith only [eq,balance,cube_mono lo₂]
    · linarith only [eq,balance,cube_mono hi₂]
  · rw [← e] at balance
    rcases extreme with eq | eq
    · linarith only [eq,balance,cube_mono lo₁]
    · linarith only [eq,balance,cube_mono hi₁]

private theorem mixed_any {x X y Y c d : ℚ}
    (xp : 0 < x) (Xp : 0 < X) (yp : 0 < y) (Yp : 0 < Y)
    (hx : x ≠ X) (hy : y ≠ Y)
    (balance : (x*y)^3+(X*Y)^3-c^3 = (x*Y)^3+(X*y)^3-d^3)
    (left : Tied (x*y) (X*Y) c) (right : Tied (x*Y) (X*y) d) : False := by
  rcases lt_or_gt_of_ne hx with xl | xl <;> rcases lt_or_gt_of_ne hy with yl | yl
  · exact mixed_ordered xp yp xl yl balance left right
  · exact mixed_ordered xp Yp xl yl balance.symm right left
  · apply mixed_ordered Xp yp xl yl _ (tied_swap.mp right) (tied_swap.mp left)
    linarith only [balance]
  · apply mixed_ordered Xp Yp xl yl _ (tied_swap.mp left) (tied_swap.mp right)
    linarith only [balance]

private theorem product_cube (v : Table) (r j : I) :
    pairProduct (cubes v) r j = (pairProduct v r j)^3 := by
  unfold pairProduct cubes
  ring

theorem opposite_no_ties (v : Table) (S : ℚ) (pos : ∀ i j, 0 < v i j)
    (distinct : Function.Injective2 v) (rows : ∀ i, ∑ j, cubes v i j = S)
    (cols : ∀ j, ∑ i, cubes v i j = S) (r c : I)
    (hr : ¬ Function.Injective (packet v (.inl r)))
    (hc : ¬ Function.Injective (packet v (.inr c))) : False := by
  have er : first r ≠ second r := by fin_cases r <;> decide
  have tr := (trace_transpose (cubes v) S rows cols r c).symm
  have h := (positioned_tie (packet v (.inl r)) c).mpr hr
  have k := (positioned_tie (packet v (.inr c)) r).mpr hc
  change Tied (pairProduct v r (first c)) (pairProduct v r (second c)) _ at h
  change Tied (pairProduct (transpose v) c (first r))
    (pairProduct (transpose v) c (second r)) _ at k
  change traceTerm (cubes v) r c = traceTerm (cubes (transpose v)) c r at tr
  unfold traceTerm at tr
  simp only [product_cube] at tr
  simp only [packet, pairProduct, transpose] at h k tr
  exact mixed_any (pos (first r) (first c)) (pos (second r) (second c))
    (pos (second r) (first c)) (pos (first r) (second c))
    (fun eq => er (distinct eq).1) (fun eq => er (distinct eq).1.symm)
    (by simpa only [mul_comm (v (second r) (second c))] using tr)
    (by simpa only [mul_comm (v (second r) (second c))] using h)
    (by simpa only [mul_comm (v (second r) (second c))] using k)

/-- All three parallel packets cannot tie even when the value entries
are arbitrary positive rationals. -/
private theorem positioned_three {a b c d e f g h i : ℚ}
    (ap : 0 < a) (bp : 0 < b) (cp : 0 < c) (fp : 0 < f) (ne : e ≠ a)
    (yd : d+e+f = a+b+c) (c₀ : a+d+g = a+b+c)
    (c₁ : b+e+h = a+b+c)
    (tie₀ : a*d=b*e) (tie₁ : a*g=c*i) (tie₂ : e*h=f*i) : False := by
  let t := (e-a)/c
  have et : e = a+c*t := by dsimp [t]; field_simp [cp.ne']; ring
  have it : i = a-b*t := by
    apply (mul_left_cancel₀ cp.ne')
    linear_combination a*c₀ - tie₀ - tie₁ - b*et
  have ht : h = c*(1-t) := by linear_combination c₁-et
  have ft : a*f = c*(a-(a+b)*t) := by
    linear_combination a*yd - tie₀ - (a+b)*et
  have tc : t ≠ 0 := by intro z; exact ne (by simpa [z] using et)
  have factor : (c*t)*(a*(c+2*b)-(a*c+b*(a+b))*t)=0 := by
    linear_combination a*tie₂ - a*h*et - a*(a+c*t)*ht + i*ft +
      c*(a-(a+b)*t)*it
  have eq := (mul_eq_zero.mp factor).resolve_left (mul_ne_zero cp.ne' tc)
  have cap : 0 < a-(a+b)*t := by
    have := mul_pos ap fp
    exact pos_of_mul_pos_right (ft ▸ this) cp.le
  have coef : 0 < a*c+b*(a+b) := by positivity
  have slack : 0 < a*b*(a+b+c) := by positivity
  have contradiction : (a*c+b*(a+b))*(a-(a+b)*t) = -(a*b*(a+b+c)) := by
    linear_combination (a+b)*eq
  linarith only [mul_pos coef cap, contradiction, slack]

private theorem col_split (p : I → ℚ) (k : I) :
    ∑ j, p j = p (first k)+p (second k)+p (third k) := by
  rw [Fin.sum_univ_three]
  fin_cases k <;> simp [first,second,third] <;> ring

private theorem no_shared_gap {X Y Z : I → ℚ} {S : ℚ}
    (sum : ∑ j, X j = S) (cols : ∀ j, X j+Y j+Z j = S)
    (nz : ∀ j, X j ≠ 0) (inj : Function.Injective X) (k : I)
    (left : X (first k)*Y (first k) = X (second k)*Y (second k))
    (right : X (first k)*Z (first k) = X (second k)*Z (second k)) : False := by
  have eq : (X (first k)-X (second k))*X (third k)=0 := by
    linear_combination (X (first k)-X (second k))*(sum-col_split X k) +
      (- X (first k))*cols (first k) + X (second k)*cols (second k) + left + right
  have e := inj (sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right (nz _)))
  exact (show first k ≠ second k by fin_cases k <;> decide) e

private def reads (σ : Equiv.Perm I) (k j l : I) : Prop :=
  (first k = σ j ∧ second k = σ l) ∨ (first k = σ l ∧ second k = σ j)

private instance (σ : Equiv.Perm I) (k j l : I) : Decidable (reads σ k j l) :=
  inferInstanceAs (Decidable ((_ ∧ _) ∨ (_ ∧ _)))

private theorem layouts : ∀ k l n : I, k ≠ l → k ≠ n → l ≠ n →
    ∃ σ : Equiv.Perm I, reads σ k 0 1 ∧ reads σ l 0 2 ∧ reads σ n 1 2 := by decide

private theorem read_eq {σ : Equiv.Perm I} {k j l : I} (p : I → ℚ)
    (r : reads σ k j l) (e : p (first k) = p (second k)) :
    p (σ j) = p (σ l) := by
  rcases r with ⟨u,v⟩ | ⟨u,v⟩
  · simpa only [u,v] using e
  · simpa only [u,v] using e.symm

theorem some_row_scalene (m : Table) (S : ℚ) (pos : ∀ i j, 0 < m i j)
    (distinct : Function.Injective2 m) (rows : ∀ i, ∑ j, m i j = S)
    (cols : ∀ j, ∑ i, m i j = S) : ∃ r : I, Function.Injective (pairProduct m r) := by
  by_contra! h
  obtain ⟨k,hk⟩ := (tied_at _).mp (h 0)
  obtain ⟨l,hl⟩ := (tied_at _).mp (h 1)
  obtain ⟨n,hn⟩ := (tied_at _).mp (h 2)
  change m 0 (first k)*m 1 (first k) = m 0 (second k)*m 1 (second k) at hk
  change m 0 (first l)*m 2 (first l) = m 0 (second l)*m 2 (second l) at hl
  change m 1 (first n)*m 2 (first n) = m 1 (second n)*m 2 (second n) at hn
  have cc (j : I) : m 0 j+m 1 j+m 2 j = S := by simpa [Fin.sum_univ_three] using cols j
  have nx (i : I) (j : I) : m i j ≠ 0 := (pos i j).ne'
  have ij (i : I) : Function.Injective (m i) := fun _ _ e => (distinct e).2
  have kl : k ≠ l := by
    rintro rfl
    exact no_shared_gap (rows 0) cc (nx 0) (ij 0) k hk hl
  have kn : k ≠ n := by
    rintro rfl
    exact no_shared_gap (Y:=m 0) (Z:=m 2) (rows 1)
      (fun j => by linarith only [cc j]) (nx 1) (ij 1) k
      (by simpa only [mul_comm] using hk) hn
  have ln : l ≠ n := by
    rintro rfl
    exact no_shared_gap (Y:=m 0) (Z:=m 1) (rows 2)
      (fun j => by linarith only [cc j]) (nx 2) (ij 2) l
      (by simpa only [mul_comm] using hl) (by simpa only [mul_comm] using hn)
  obtain ⟨σ,r,s,t⟩ := layouts k l n kl kn ln
  have rs (j : I) : m j (σ 0)+m j (σ 1)+m j (σ 2) = S := by
    simpa [Fin.sum_univ_three] using (Equiv.sum_comp σ (m j)).trans (rows j)
  exact positioned_three (a:=m 0 (σ 0)) (b:=m 0 (σ 1)) (c:=m 0 (σ 2))
    (d:=m 1 (σ 0)) (e:=m 1 (σ 1)) (f:=m 1 (σ 2))
    (g:=m 2 (σ 0)) (h:=m 2 (σ 1)) (i:=m 2 (σ 2))
    (pos _ _) (pos _ _) (pos _ _) (pos _ _)
    (fun eq => (by decide : (1 : I) ≠ 0) (distinct eq).1)
    (by linarith only [rs 0,rs 1]) (by linarith only [cc (σ 0),rs 0])
    (by linarith only [cc (σ 1),rs 0])
    (read_eq (fun j => m 0 j*m 1 j) r hk) (read_eq (fun j => m 0 j*m 2 j) s hl)
    (read_eq (fun j => m 1 j*m 2 j) t hn)


private abbrev K (D : ℚ) := QuadraticAlgebra ℚ D 0
private abbrev Q (D : ℚ) := algebraMap ℚ (K D)

private def q (D t : ℚ) : K D := ⟨t/2,1/2⟩

private theorem qnorm (D t : ℚ) : (q D t).norm = (t^2-D)/4 := by
  simp [QuadraticAlgebra.norm_def,q]
  ring

private theorem tri_prod {D a b c : ℚ} (hd : D = (a^3+b^3-c^3)^2-4*a^3*b^3) :
    q D (a^3-b^3-c^3) * q D (b^3-a^3-c^3) * q D (c^3-a^3-b^3) =
      Q D (a*b*c)^3 := by
  subst D
  apply QuadraticAlgebra.ext <;> simp [q, ← QuadraticAlgebra.C_eq_algebraMap,pow_succ] <;> ring

/-- The arithmetic line criterion, valid in the split or nonsplit quadratic algebra. -/
theorem fermat_line_of_cube {D a b c : ℚ}
    (hd : D = (a^3+b^3-c^3)^2-4*a^3*b^3)
    (cn : c ≠ 0)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) {z : K D}
    (hz : z^3 = q D (c^3-a^3-b^3) * star (q D (a^3-b^3-c^3))) : False := by
  let n := a*b^2*c
  let T := b^3*(a^3+c^3)-(a^3-c^3)^2
  let t := 2*z.re
  have na : (q D (a^3-b^3-c^3)).norm = (b*c)^3 := by
    rw [qnorm,hd]
    ring
  have nc : (q D (c^3-a^3-b^3)).norm = (a*b)^3 := by
    rw [qnorm,hd]
    ring
  have hn := congrArg QuadraticAlgebra.norm hz
  simp only [map_pow, map_mul, QuadraticAlgebra.norm_star,na,nc] at hn
  have nz : z.norm = n := by
    apply cube_mono.injective
    dsimp [n]
    linear_combination hn
  have trace_cube : QuadraticAlgebra.trace (z^3) = t^3-3*z.norm*t := by
    simp [t, pow_succ, QuadraticAlgebra.trace_def, QuadraticAlgebra.norm_def]
    ring
  have trace_right :
      QuadraticAlgebra.trace (q D (c^3-a^3-b^3) * star (q D (a^3-b^3-c^3))) = T := by
    simp [T,q,QuadraticAlgebra.trace_def,hd]
    ring
  have ht := congrArg QuadraticAlgebra.trace hz
  rw [trace_cube,trace_right,nz] at ht
  let E := c^3-a^3
  have En : E ≠ 0 := sub_ne_zero.mpr (fun e => ac (cube_mono.injective e).symm)
  let x := (c*t+a^2*b)/E
  have ct : E*x-a^2*b = c*t := by
    dsimp only [x]
    field_simp [En]
    ring
  have identity :
      (E*x-a^2*b)^3 - 3*n*(E*x-a^2*b)*c^2 - T*c^3 =
        E^2*(c^3*(x^3+1)-(a*x+b)^3) := by
    dsimp only [E,n,T]
    ring
  rw [ct] at identity
  have product : E^2*(c^3*(x^3+1)-(a*x+b)^3) = 0 := by
    linear_combination -identity+c^3*ht
  have f := sub_eq_zero.mp ((mul_eq_zero.mp product).resolve_left (pow_ne_zero _ En))
  have xn : x ≠ 0 := by
    intro e
    apply bc
    apply cube_mono.injective
    simpa [e] using f.symm
  have yn : a*x+b ≠ 0 := by
    intro e
    have root : x^3+1 = 0 := (mul_eq_zero.mp (by simpa [e] using f)).resolve_left
      (pow_ne_zero 3 cn)
    have xm : x = -1 := cube_mono.injective (by norm_num; linarith only [root])
    apply ab
    rw [xm] at e
    linarith only [e]
  apply (fermatLastTheoremFor_iff_rat.mp fermatLastTheoremThree)
    (c*x) c (a*x+b) (mul_ne_zero cn xn) cn yn
  linear_combination f

private def mark (v : Table) (r c : I) : K (-disc (cubes v)) :=
  q _ (-traceTerm (cubes v) r c)

private theorem mark_norm (v : Table) (S : ℚ)
    (rows : ∀ i, ∑ j, cubes v i j = S) (cols : ∀ j, ∑ i, cubes v i j = S)
    (r c : I) :
    (mark v r c).norm = (pairProduct v r (first c)*pairProduct v r (second c))^3 := by
  have h := common_discriminant (cubes v) S rows cols r c
  simp only [rectangle,product_cube,← mul_pow] at h
  unfold mark
  rw [qnorm]
  linear_combination h/4

private def cubeSubgroup (D : ℚ) : Subgroup (K D)ˣ := (powMonoidHom 3).range

private abbrev Class (D : ℚ) := (K D)ˣ ⧸ cubeSubgroup D

private def cclass {D : ℚ} : (K D)ˣ →* Class D := QuotientGroup.mk' _

private noncomputable def markUnit (v : Table) (S : ℚ)
    (nz : ∀ i j, v i j ≠ 0)
    (rows : ∀ i, ∑ j, cubes v i j = S) (cols : ∀ j, ∑ i, cubes v i j = S)
    (r c : I) : (K (-disc (cubes v)))ˣ :=
  ((QuadraticAlgebra.isUnit_iff_norm_isUnit).mpr
    (by rw [mark_norm v S rows cols r c]; exact
      (pow_ne_zero 3 (mul_ne_zero (mul_ne_zero (nz _ _) (nz _ _)) (mul_ne_zero (nz _ _) (nz _ _)))).isUnit)).unit

@[simp] private theorem markUnit_val (v : Table) (S : ℚ)
    (nz : ∀ i j, v i j ≠ 0)
    (rows : ∀ i, ∑ j, cubes v i j = S) (cols : ∀ j, ∑ i, cubes v i j = S)
    (r c : I) : (markUnit v S nz rows cols r c).val = mark v r c :=
  by unfold markUnit; exact IsUnit.unit_spec _

private theorem row_disc (v : Table) (S : ℚ)
    (rows : ∀ i, ∑ j, cubes v i j = S) (cols : ∀ j, ∑ i, cubes v i j = S) (r : I) :
    -disc (cubes v) = (pairProduct v r 0^3+pairProduct v r 1^3-pairProduct v r 2^3)^2 -
      4*pairProduct v r 0^3*pairProduct v r 1^3 := by
  have h := common_discriminant (cubes v) S rows cols r 0
  simp only [traceTerm,rectangle,product_cube] at h
  change (pairProduct v r 0 ^ 3+pairProduct v r 1 ^ 3-pairProduct v r 2 ^ 3)^2+
    disc (cubes v) = 4*(pairProduct v r 0 ^ 3*pairProduct v r 1 ^ 3) at h
  linear_combination -h

private theorem q_row_product (v : Table) (S D : ℚ) (hd : D = -disc (cubes v))
    (rows : ∀ i, ∑ j, cubes v i j = S) (cols : ∀ j, ∑ i, cubes v i j = S) (r : I) :
    q D (-traceTerm (cubes v) r 0) * q D (-traceTerm (cubes v) r 1) *
      q D (-traceTerm (cubes v) r 2) = Q D (∏ j, pairProduct v r j)^3 := by
  let a := pairProduct v r 0
  let b := pairProduct v r 1
  let c := pairProduct v r 2
  rw [Fin.prod_univ_three]
  simp only [traceTerm,product_cube]
  change q D (-(a^3+b^3-c^3))*q D (-(a^3+c^3-b^3))*q D (-(b^3+c^3-a^3)) =
    Q D (a*b*c)^3
  rw [show -(a^3+b^3-c^3)=c^3-a^3-b^3 by ring,
    show -(a^3+c^3-b^3)=b^3-a^3-c^3 by ring,
    show -(b^3+c^3-a^3)=a^3-b^3-c^3 by ring]
  calc
    _ = q D (a^3-b^3-c^3)*q D (b^3-a^3-c^3)*q D (c^3-a^3-b^3) := by ac_rfl
    _ = _ := tri_prod (hd.trans (row_disc v S rows cols r))

private theorem class_prod_eq_one {D t : ℚ} {u v w : (K D)ˣ}
    (tn : t ≠ 0) (e : u.val * v.val * w.val = Q D t^3) :
    cclass u * cclass v * cclass w = 1 := by
  rw [← map_mul, ← map_mul]
  change ((u*v*w : (K D)ˣ) : Class D) = 1
  apply (QuotientGroup.eq_one_iff _).mpr
  let unit : (K D)ˣ := (Units.mk0 t tn).map (Q D).toMonoidHom
  refine ⟨unit,?_⟩
  apply Units.ext
  simpa [unit] using e.symm

private theorem companion_class {G : Type*} [CommGroup G] {a b c : G}
    (prod : a*b*c = 1) (cube : ∀ x : G, x^3=1)
    (tie : Tied a b c) : a=b ∧ b=c := by
  have h {x y : G} (e : x*x*y = 1) : x=y := by
    apply mul_left_cancel (a:=x*x)
    rw [e, ← pow_two, ← pow_succ, cube]
  rcases tie with rfl | rfl | rfl
  · exact ⟨rfl,h prod⟩
  · rw [mul_right_comm] at prod
    exact ⟨h prod,(h prod).symm⟩
  · rw [mul_rotate] at prod
    exact ⟨(h prod).symm,rfl⟩

private theorem class_cube (D : ℚ) (x : Class D) : x^3 = 1 := by
  obtain ⟨u,rfl⟩ := QuotientGroup.mk_surjective x
  change cclass u ^3 = 1
  rw [← map_pow]
  exact (QuotientGroup.eq_one_iff _).mpr ⟨u,rfl⟩


private theorem mark_read (v : Table) (r j : I) :
    mark v r j = q _ (2*(pairProduct v r (third j))^3 - ∑ k, (pairProduct v r k)^3) := by
  rw [col_split (fun k => (pairProduct v r k)^3) j]
  simp only [mark,traceTerm,product_cube]
  congr 1
  ring

private theorem mark_extreme (v : Table) (r : I) :
    mark v r 0 = q _ (pairProduct v r 2^3-pairProduct v r 0^3-pairProduct v r 1^3) ∧
    mark v r 2 = q _ (pairProduct v r 0^3-pairProduct v r 1^3-pairProduct v r 2^3) := by
  rw [mark_read v r 0,mark_read v r 2]
  simp only [Fin.sum_univ_three, show third 0 = 2 from rfl, show third 2 = 0 from rfl]
  constructor <;> congr 1 <;> ring

private theorem marks_equal_class {D : ℚ} {u v : (K D)ˣ} (e : cclass u = cclass v)
    {t : ℚ} (h : v.val.norm = t^3) : ∃ z : K D, z^3 = u.val * star v.val := by
  have he : (u/v) ∈ cubeSubgroup D := QuotientGroup.eq_iff_div_mem.mp e
  obtain ⟨z,hz⟩ := he
  have eu : u = z^3*v := div_eq_iff_eq_mul.mp hz.symm
  have eu' := congrArg Units.val eu
  simp only [Units.val_mul,Units.val_pow_eq_pow_val] at eu'
  refine ⟨z.val*Q D t,?_⟩
  rw [eu',mul_assoc, ← QuadraticAlgebra.algebraMap_norm_eq_mul_star,h,map_pow,mul_pow]

private theorem remaining_index : ∀ i r p s : I,
    p ≠ s → r ≠ p → r ≠ s → i ≠ r → i=p ∨ i=s := by decide

private theorem parallel_const {G : Type*} [CommGroup G] (k : I → I → G)
    (prod : ∀ j, k 0 j*k 1 j*k 2 j = 1) (p s : I) (ne : p ≠ s)
    (hp : ∀ j, k p j = k p 0) (hs : ∀ j, k s j = k s 0) :
    ∀ r j, k r j = k r 0 := by
  intro r j
  by_cases rp : r=p
  · exact rp ▸ hp j
  by_cases rs : r=s
  · exact rs ▸ hs j
  have rest (i : I) (ir : i ≠ r) : k i j = k i 0 := by
    have e := remaining_index i r p s ne rp rs ir
    rcases e with rfl | rfl
    · exact hp j
    · exact hs j
  have eq := (prod j).trans (prod 0).symm
  fin_cases r
  · rw [rest 1 (by decide),rest 2 (by decide)] at eq
    exact mul_right_cancel (mul_right_cancel eq)
  · rw [rest 0 (by decide),rest 2 (by decide)] at eq
    exact mul_left_cancel (mul_right_cancel eq)
  · rw [rest 0 (by decide),rest 1 (by decide)] at eq
    exact mul_left_cancel eq

theorem parallel_no_ties (v : Table) (S : ℚ) (pos : ∀ i j, 0 < v i j)
    (dist : Function.Injective2 v) (rows : ∀ i, ∑ j, cubes v i j = S)
    (cols : ∀ j, ∑ i, cubes v i j = S) (r s : I) (ne : r ≠ s)
    (hr : ¬ Function.Injective (pairProduct v r))
    (hs : ¬ Function.Injective (pairProduct v s)) : False := by
  let D := -disc (cubes v)
  have nz (i j : I) : v i j ≠ 0 := (pos _ _).ne'
  let u := markUnit v S nz rows cols
  let k (i j : I) := cclass (u i j)
  have pnz (a : Table) (an : ∀ i j, a i j ≠ 0) (i j : I) :
      pairProduct a i j ≠ 0 := mul_ne_zero (an _ _) (an _ _)
  have rowProd (i : I) : k i 0*k i 1*k i 2 = 1 := by
    apply class_prod_eq_one (Finset.prod_ne_zero_iff.mpr (fun j _ => pnz v nz i j))
    simp only [u,markUnit_val,mark]
    exact q_row_product v S D rfl rows cols i
  have transpose_rows : ∀ i, ∑ j, cubes (transpose v) i j = S := cols
  have transpose_cols : ∀ j, ∑ i, cubes (transpose v) i j = S := rows
  have columnProd (j : I) : k 0 j*k 1 j*k 2 j = 1 := by
    apply class_prod_eq_one (Finset.prod_ne_zero_iff.mpr
      (fun i _ => pnz (transpose v) (fun a b => nz b a) j i))
    simp only [u,markUnit_val,mark]
    have h := q_row_product (transpose v) S D
      (congrArg Neg.neg ((disc_transpose (cubes v) S rows cols).symm)) transpose_rows transpose_cols j
    change q D (-traceTerm (transpose (cubes v)) j 0) *
      q D (-traceTerm (transpose (cubes v)) j 1) *
      q D (-traceTerm (transpose (cubes v)) j 2) = _ at h
    simpa only [trace_transpose (cubes v) S rows cols] using h
  have tied_class (i : I) (hi : ¬ Function.Injective (pairProduct v i)) :
      ∀ j, k i j = k i 0 := by
    have aux (a b : I) (e : pairProduct v i (third a) = pairProduct v i (third b)) :
        k i a = k i b := by
      apply congrArg cclass
      apply Units.ext
      change (markUnit v S nz rows cols i a).val = (markUnit v S nz rows cols i b).val
      rw [markUnit_val,markUnit_val,mark_read,mark_read,e]
    have h : Tied (k i 0) (k i 1) (k i 2) := by
      rcases (tied_iff _).mpr hi with e | e | e
      · exact Or.inr (Or.inr (aux 1 2 e.symm))
      · exact Or.inr (Or.inl (aux 0 2 e.symm))
      · exact Or.inl (aux 0 1 e.symm)
    obtain ⟨e,f⟩ := companion_class (rowProd i) (class_cube D) h
    intro j
    fin_cases j
    · rfl
    · exact e.symm
    · exact (e.trans f).symm
  have all := parallel_const k columnProd r s ne (tied_class r hr) (tied_class s hs)
  have distm : Function.Injective2 (cubes v) := fun _ _ _ _ h => dist (cube_mono.injective h)
  obtain ⟨i,hi⟩ := some_row_scalene (cubes v) S (fun a b => pow_pos (pos a b) 3) distm rows cols
  have scale : Function.Injective (pairProduct v i) := by
    intro a b e
    apply hi
    rw [product_cube,product_cube,e]
  have equal : cclass (u i 0) = cclass (u i 2) := (all i 2).symm
  have norm : (u i 2).val.norm = (pairProduct v i 1*pairProduct v i 2)^3 := by
    simp only [u,markUnit_val]
    exact mark_norm v S rows cols i 2
  obtain ⟨z,hz⟩ := marks_equal_class equal norm
  rw [show (u i 0).val = mark v i 0 from markUnit_val ..,
    show (u i 2).val = mark v i 2 from markUnit_val ..,
    (mark_extreme v i).1, (mark_extreme v i).2] at hz
  exact fermat_line_of_cube (row_disc v S rows cols i)
    (pnz v nz i 2) (fun h => (by decide : (0:I) ≠ 1) (scale h))
    (fun h => (by decide : (0:I) ≠ 2) (scale h)) (fun h => (by decide : (1:I) ≠ 2) (scale h)) hz

/-- Two distinct packet labels cannot both have repeated coefficients. -/
theorem unique_nonscalene (v : Table) (S : ℚ) (pos : ∀ i j, 0 < v i j)
    (dist : Function.Injective2 v) (rows : ∀ i, ∑ j, cubes v i j = S)
    (cols : ∀ j, ∑ i, cubes v i j = S) (p s : Index)
    (hp : ¬ Function.Injective (packet v p)) (hs : ¬ Function.Injective (packet v s)) : p=s := by
  cases p with
  | inl r =>
    cases s with
    | inl j =>
      by_cases ne : r=j
      · rw [ne]
      · exact (parallel_no_ties v S pos dist rows cols r j ne hp hs).elim
    | inr j => exact (opposite_no_ties v S pos dist rows cols r j hp hs).elim
  | inr c =>
    cases s with
    | inl j => exact (opposite_no_ties v S pos dist rows cols j c hs hp).elim
    | inr j =>
      by_cases ne : c=j
      · rw [ne]
      · have d : Function.Injective2 (transpose v) := fun _ _ _ _ e =>
          ⟨(dist e).2,(dist e).1⟩
        exact (parallel_no_ties (transpose v) S (fun a b => pos b a) d cols rows c j ne hp hs).elim

noncomputable def scalenePackets (v : Table) : Finset Index := by
  classical
  exact Finset.univ.filter (fun i => Function.Injective (packet v i))

theorem scalene_count (v : Table) (S : ℚ) (pos : ∀ i j, 0 < v i j)
    (dist : Function.Injective2 v) (rows : ∀ i, ∑ j, cubes v i j = S)
    (cols : ∀ j, ∑ i, cubes v i j = S) : 5 ≤ (scalenePackets v).card := by
  classical
  let bad : Finset Index := Finset.univ.filter (fun i => ¬ Function.Injective (packet v i))
  have cap : bad.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro p hp s hs
    exact unique_nonscalene v S pos dist rows cols p s (Finset.mem_filter.mp hp).2
      (Finset.mem_filter.mp hs).2
  have disjoint : Disjoint (scalenePackets v) bad := by
    rw [Finset.disjoint_left]
    intro x h g
    exact (Finset.mem_filter.mp g).2 (Finset.mem_filter.mp h).2
  have union : scalenePackets v ∪ bad = Finset.univ := by
    ext x
    simp [scalenePackets,bad]
    exact em _
  have n := Finset.card_union_of_disjoint disjoint
  simp only [union,Finset.card_univ,Fintype.card_sum,Fintype.card_fin] at n
  omega

theorem physical_scalene_count {g : ResearchClaims.Grid ℤ} {S : ℤ}
    (phys : WholeSquareRarityCornerProduct.Physical g S) :
    5 ≤ (scalenePackets (fun i j => (g i j : ℚ))).card := by
  apply scalene_count _ (S : ℚ)
  · intro i j
    exact_mod_cast phys.pos i j
  · intro i j k l e
    change (g i k : ℚ) = (g j l : ℚ) at e
    exact phys.distinct (by exact_mod_cast e)
  · intro i
    simpa only [cubes,← Int.cast_pow,← Int.cast_sum] using congrArg (Int.cast : ℤ → ℚ) (phys.rows i)
  · intro j
    simpa only [cubes,← Int.cast_pow,← Int.cast_sum] using congrArg (Int.cast : ℤ → ℚ) (phys.cols j)

/-- An equal projective coefficient triple identifies the packet even on the tied locus. -/
theorem coefficient_no_repeat (v : Table) (S : ℚ) (pos : ∀ i j, 0 < v i j)
    (dist : Function.Injective2 v) (rows : ∀ i, ∑ j, cubes v i j = S)
    (cols : ∀ j, ∑ i, cubes v i j = S) (p s : Index)
    (e : shape (packet v p) = shape (packet v s)) : p = s :=
  shape_injective v S pos (fun _ _ h => Prod.ext (dist h).1 (dist h).2) rows cols e

theorem isosceles_discriminant (a b : ℚ) :
    signedHeron ![a,a,b] = b^3*(b^3-4*a^3) := by
  simp [signedHeron,Fin.sum_univ_three]
  ring

/-- The two affine intersections on the Fermat line can be rational only
when the third coefficient equals the two repeated ones. -/
theorem isosceles_split {a b s : ℚ} (an : a ≠ 0) (bn : b ≠ 0)
    (hs : s^2 = -3*signedHeron ![a,a,b]) : a=b := by
  rw [isosceles_discriminant] at hs
  let x := -3*b^3+s
  let y := -3*b^3-s
  let z := -6*a*b^2
  have f : x^3+y^3=z^3 := by
    dsimp [x,y,z]
    linear_combination -18*b^3*hs
  have zn : z ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) an) (pow_ne_zero _ bn)
  have isZero : x=0 ∨ y=0 := by
    by_contra! h
    exact (fermatLastTheoremFor_iff_rat.mp fermatLastTheoremThree) x y z h.1 h.2 zn f
  have ss : s^2 = 9*b^6 := by
    rcases isZero with e | e
    · dsimp [x] at e
      linear_combination (s+3*b^3)*e
    · dsimp [y] at e
      linear_combination -(s-3*b^3)*e
  have h : b^3*(a^3-b^3)=0 := by linear_combination (ss-hs)/12
  exact cube_mono.injective (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (pow_ne_zero _ bn)))

#print axioms CubeProgressions.rational_cube_progression
#print axioms some_row_scalene
#print axioms fermat_line_of_cube
#print axioms parallel_no_ties
#print axioms opposite_no_ties
#print axioms unique_nonscalene
#print axioms scalene_count
#print axioms physical_scalene_count
#print axioms coefficient_no_repeat
#print axioms isosceles_discriminant
#print axioms isosceles_split

end OMA.SemiMagicCubes.WholeSquareHeronScalene
