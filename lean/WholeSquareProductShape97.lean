import WholeSquareProductShape
import WitnessSearch

/-! A rational projective shape that realizes every interior cube but no rational lift. -/
namespace OMA.SemiMagicCubes.WholeSquareProductShape
open CubeProgressions
namespace Example97

def k : ℚ := 189/208
def v : ℚ := 26/27
def w : ℚ := 2248064/2248091

theorem interior_roots : (1/3:ℚ)^3=1-v ∧ (1/2:ℚ)^3=1-k*v ∧
    (3/131:ℚ)^3=1-w ∧ (59/131:ℚ)^3=1-k*w := by norm_num [k,v,w]

theorem interior : Interior k v w :=
  ⟨⟨_,interior_roots.1⟩,⟨_,interior_roots.2.2.1⟩,
   ⟨_,interior_roots.2.1⟩,⟨_,interior_roots.2.2.2⟩⟩

theorem ordered : Ordered k v w := by norm_num [Ordered,k,v,w]

local instance : Fact (Nat.Prime 97) := ⟨by decide⟩
private abbrev Z := ZMod 97
private abbrev Cube (x : Z) := ∃ r : Z, r^3=x
private abbrev Pair (H A B : Z) := Cube (A*H^2) ∧ Cube (B*H^2) ∧ Cube (A^2*B)
private abbrev Pass (n d : Z) :=
  Pair n (n-d) (n-62*d) ∧ Pair d (d-80*n) (d-20*n)

private theorem pair_scale (s : Z) {H A B : Z} (p : Pair H A B) : Pair (s*H) (s*A) (s*B) := by
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩⟩ := p
  refine ⟨⟨s*x,?_⟩,⟨s*y,?_⟩,⟨s*z,?_⟩⟩
  all_goals rw [mul_pow]
  · rw [hx]; ring
  · rw [hy]; ring
  · rw [hz]; ring

private theorem pass_scale (s : Z) {n d : Z} (h : Pass n d) : Pass (s*n) (s*d) := by
  constructor
  · convert pair_scale s h.1 using 2 <;> ring
  · convert pair_scale s h.2 using 2 <;> ring

private abbrev Allowed (a : Z) := a=0 ∨ a^32=1
private abbrev Test (H A B : Z) := Allowed (A*H^2) ∧ Allowed (B*H^2) ∧ Allowed (A^2*B)
private abbrev ProjectiveTest (n d : Z) :=
  Test n (n-d) (n-62*d) ∧ Test d (d-80*n) (d-20*n)

private theorem allowed {a : Z} (p : Cube a) : Allowed a := by
  obtain ⟨r,rfl⟩ := p
  by_cases z : r=0
  · exact Or.inl (by simp [z])
  · right
    rw [←pow_mul]
    exact ZMod.pow_card_sub_one_eq_one z

private theorem projective_test {n d : Z} (p : Pass n d) : ProjectiveTest n d :=
  ⟨⟨allowed p.1.1,allowed p.1.2.1,allowed p.1.2.2⟩,
   ⟨allowed p.2.1,allowed p.2.2.1,allowed p.2.2.2⟩⟩

/-- The two mixed products exclude the points [0:1] and [1:0], respectively. -/
theorem endpoint_mixed : ¬Allowed (-62 : ZMod 97) ∧ ¬Allowed ((-80 : ZMod 97)^2*(-20)) := by
  decide +kernel

/-- All 97 finite chart points, followed by the point at infinity. -/
theorem projective_chart : (∀ t : ZMod 97, ¬ProjectiveTest t 1) ∧ ¬ProjectiveTest 1 0 := by
  decide +kernel

private theorem no_projective {n d : Z} (p : Pass n d) : n=0 ∧ d=0 := by
  by_cases zd : d=0
  · refine ⟨?_,zd⟩
    by_contra zn
    have q := pass_scale n⁻¹ p
    rw [inv_mul_cancel₀ zn,zd,mul_zero] at q
    exact projective_chart.2 (projective_test q)
  · have q := pass_scale d⁻¹ p
    rw [inv_mul_cancel₀ zd] at q
    exact (projective_chart.1 _ (projective_test q)).elim

private theorem int_residue {M : ℤ} {r : ℚ} (e : (M:ℚ)=r^3) : Cube (M:Z) := by
  obtain ⟨z,rfl⟩ := OMA.WitnessSearch.int_cube_of_rat_cube e
  exact ⟨(z:Z),by push_cast; rfl⟩

private theorem pair_residue (H A B : ℤ) (x y : ℚ)
    (a : (A:ℚ)=(H:ℚ)*x^3) (b : (B:ℚ)=(H:ℚ)*y^3) :
    Pair (H:Z) (A:Z) (B:Z) := by
  have e₁ : ((A*H^2:ℤ):ℚ)=((H:ℚ)*x)^3 := by push_cast; rw [a]; ring
  have e₂ : ((B*H^2:ℤ):ℚ)=((H:ℚ)*y)^3 := by push_cast; rw [b]; ring
  have e₃ : ((A^2*B:ℤ):ℚ)=((H:ℚ)*x^2*y)^3 := by push_cast; rw [a,b]; ring
  exact ⟨by simpa only [Int.cast_mul,Int.cast_pow] using int_residue e₁,
    by simpa only [Int.cast_mul,Int.cast_pow] using int_residue e₂,
    by simpa only [Int.cast_mul,Int.cast_pow] using int_residue e₃⟩

private def L : ℤ := 208*27*2248091
private def K : ℤ := 189*27*2248091
private def V : ℤ := 208*26*2248091
private def W : ℤ := 208*27*2248064

theorem residues : (L:Z)≠0 ∧ (K:Z)=(L:Z)*62 ∧ (V:Z)=(L:Z)*80 ∧ (W:Z)=(L:Z)*20 := by
  decide +kernel

/-- The same 98 projective checks exclude every rational shape admitting a common
integral denominator prime to 97 and reducing to (62,80,20). -/
theorem no_lift_of_residues (l K' V' W' : ℤ) {k' v' w' : ℚ}
    (mk : (K':ℚ)=(l:ℚ)*k') (mv : (V':ℚ)=(l:ℚ)*v') (mw : (W':ℚ)=(l:ℚ)*w')
    (res : (l:ZMod 97)≠0 ∧ (K':ZMod 97)=(l:ZMod 97)*62 ∧
      (V':ZMod 97)=(l:ZMod 97)*80 ∧ (W':ZMod 97)=(l:ZMod 97)*20)
    (h : ℚ) (hn : h≠0) : ¬ Boundary k' v' w' h := by
  rintro ⟨⟨r,er⟩,⟨s,es⟩,⟨t,et⟩,⟨u,eu⟩⟩
  let n : ℤ := h.num
  let d : ℤ := h.den
  have rep : h*(d:ℚ)=(n:ℚ) := by simp [n,d,Rat.mul_den_eq_num]
  have row := pair_residue (l*n) (l*n-l*d) (l*n-K'*d) r s
    (by push_cast; rw [er,←rep]; field_simp [hn] <;> ring)
    (by push_cast; rw [es,←rep,mk]; field_simp [hn] <;> ring)
  have col := pair_residue (l*d) (l*d-V'*n) (l*d-W'*n) t u
    (by push_cast; rw [et,←rep,mv]; ring)
    (by push_cast; rw [eu,←rep,mw]; ring)
  simp only [Int.cast_mul,Int.cast_sub,res.2.1,res.2.2.1,res.2.2.2] at row col
  have p : Pass ((l:Z)*(n:Z)) ((l:Z)*(d:Z)) := by
    constructor
    · convert row using 2 <;> ring
    · convert col using 2 <;> ring
  obtain ⟨pn,pd⟩ := no_projective p
  have zn := (mul_eq_zero.mp pn).resolve_left res.1
  have zd := (mul_eq_zero.mp pd).resolve_left res.1
  obtain ⟨a,b,bez⟩ := h.isCoprime_num_den
  have e := congrArg (Int.castRingHom Z) bez
  simp only [map_add,map_mul,map_one] at e
  change (a:Z)*(n:Z)+(b:Z)*(d:Z)=1 at e
  rw [zn,zd,mul_zero,mul_zero,add_zero] at e
  exact zero_ne_one e

theorem no_lift (h : ℚ) (hn : h≠0) : ¬ Boundary k v w h :=
  no_lift_of_residues L K V W (by norm_num [K,L,k]) (by norm_num [V,L,v])
    (by norm_num [W,L,w]) residues h hn

theorem interior_without_lift :
    Ordered k v w ∧ Interior k v w ∧ ¬∃ h : ℚ, InRange v w h ∧ Boundary k v w h := by
  refine ⟨ordered,interior,?_⟩
  rintro ⟨h,hh,bd⟩
  exact no_lift h (by have := hh.1; linarith) bd

#print axioms interior_roots
#print axioms interior
#print axioms ordered
#print axioms pair_scale
#print axioms pass_scale
#print axioms allowed
#print axioms projective_test
#print axioms endpoint_mixed
#print axioms projective_chart
#print axioms no_projective
#print axioms int_residue
#print axioms pair_residue
#print axioms residues
#print axioms no_lift_of_residues
#print axioms no_lift
#print axioms interior_without_lift
end Example97
end OMA.SemiMagicCubes.WholeSquareProductShape
