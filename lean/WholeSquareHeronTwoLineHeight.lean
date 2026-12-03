import WholeSquareHeronGlobalMenu
import WholeSquareCanonicalPrimitive
import WholeSquareHeronLineScales

/-! Reconstruction and height from two parallel lines of coefficient products. -/
namespace OMA.SemiMagicCubes.WholeSquareHeronTwoLineHeight

open WholeSquareUnitaryCubes (I)
open WholeSquareUnitaryScale (ZTable)
open WholeSquareRarityCornerProduct (Physical)
open WholeSquareHeronGlobalMenu (Square)

private theorem cyclic_sum (f : I → ℤ) (j : I) :
    f j + f (j+1) + f (j+2) = ∑ k, f k := by
  rw [Fin.sum_univ_three]
  fin_cases j
  · rfl
  · change f 1+f 2+f 0=_
    ring
  · change f 2+f 0+f 1=_
    ring

def edge (g : ZTable) (j : I) := g 0 (j+1)*g 0 (j+2)
def side (a b : I → ℤ) (j : I) := a j^3+b j^3

theorem opposite_pair {g : ZTable} {S d : ℤ} (h : Physical g S)
    {a b : I → ℤ} (ha : ∀ j, g 0 j*g 1 j=d*a j)
    (hb : ∀ j, g 0 j*g 2 j=d*b j) (j : I) :
    2*edge g j^3 = d^3*(side a b (j+1)+side a b (j+2)-side a b j) := by
  have local_side (k : I) : d^3*side a b k = g 0 k^3*(S-g 0 k^3) := by
    have cols := h.cols k
    rw [Fin.sum_univ_three] at cols
    unfold side
    rw [mul_add, ←mul_pow, ←mul_pow, ←ha, ←hb]
    linear_combination (g 0 k)^3*cols
  have row := (cyclic_sum (fun k => g 0 k^3) j).trans (h.rows 0)
  rw [mul_sub,mul_add,local_side,local_side,local_side]
  unfold edge
  linear_combination (g 0 j^3-g 0 (j+1)^3-g 0 (j+2)^3)*row.symm

/-- A factor of two cannot hide a denominator in a rational cube. -/
theorem cancel_twice_cube {d n : ℤ} (dp : 0 < d) (np : 0 < n)
    (dvd : d^3 ∣ 2*n^3) : d ∣ n := by
  apply Int.natAbs_dvd_natAbs.mp
  have dn := Int.natAbs_ne_zero.mpr dp.ne'
  have nn := Int.natAbs_ne_zero.mpr np.ne'
  have dvd' : d.natAbs^3 ∣ 2*n.natAbs^3 := by
    simpa only [Int.natAbs_pow,Int.natAbs_mul,show (2:ℤ).natAbs=2 by decide]
      using Int.natAbs_dvd_natAbs.mpr dvd
  have f := (Nat.factorization_le_iff_dvd (pow_ne_zero _ dn)
    (mul_ne_zero (by decide : (2:ℕ)≠0) (pow_ne_zero _ nn))).mpr dvd'
  apply (Nat.factorization_le_iff_dvd dn nn).mp
  rw [Finsupp.le_def]
  intro p
  have e := Finsupp.le_def.mp f p
  rw [Nat.factorization_mul (by decide : (2:ℕ)≠0) (pow_ne_zero _ nn),
    Nat.factorization_pow,Nat.factorization_pow] at e
  simp only [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at e
  have small := Nat.prime_two.squarefree.natFactorization_le_one p
  omega

private theorem top_product (g : ZTable) (j : I) :
    edge g j * g 0 j = g 0 0*g 0 1*g 0 2 := by
  fin_cases j <;> dsimp [edge] <;> ring

private theorem middle_product (g : ZTable) (j : I) :
    edge g (j+1)*edge g (j+2) = (g 0 0*g 0 1*g 0 2)*g 0 j := by
  fin_cases j <;> dsimp [edge] <;> ring

/-- Two rows of products with a single common content. The bound is on
the actual primitive roots and the content is arbitrary. -/
theorem common_scale_height (s : Square) {d B : ℤ} (dp : 0 < d) (Bp : 0 < B)
    {a b : I → ℤ}
    (ha : ∀ j, s.val 0 j*s.val 1 j=d*a j) (hb : ∀ j, s.val 0 j*s.val 2 j=d*b j)
    (ab : ∀ j, 0 < a j ∧ a j ≤ B) (bb : ∀ j, 0 < b j ∧ b j ≤ B) (i j : I) :
    s.val i j^3 < 4*B^6 := by
  let g := s.val
  obtain ⟨S,h⟩ := s.property.2
  have gp (i j : I) : 0 < g i j := h.pos i j
  have ed (j : I) := opposite_pair h ha hb j
  have ep (j : I) : 0 < edge g j := mul_pos (gp 0 _) (gp 0 _)
  have dv (j : I) : d ∣ edge g j :=
    cancel_twice_cube dp (ep j) ⟨_,ed j⟩
  let e (j : I) := edge g j / d
  have ee (j : I) : edge g j = d*e j := by
    dsimp [e]; rw [mul_comm,Int.ediv_mul_cancel (dv j)]
  have en (j : I) : 0 < e j := by
    have hpos := ep j
    rw [ee j] at hpos
    exact pos_of_mul_pos_right hpos dp.le
  have eu (j : I) : (e j)^3 < 2*B^3 := by
    have red : 2*e j^3 = side a b (j+1)+side a b (j+2)-side a b j := by
      apply mul_left_cancel₀ (pow_ne_zero 3 dp.ne')
      calc
        _ = 2*edge g j^3 := by rw [ee]; ring
        _ = _ := ed j
    have bound (k : I) : side a b k ≤ 2*B^3 := by
      have ua := pow_le_pow_left₀ (ab k).1.le (ab k).2 3
      have ub := pow_le_pow_left₀ (bb k).1.le (bb k).2 3
      unfold side
      linarith only [ua,ub]
    have pos : 0 < side a b j := add_pos (pow_pos (ab j).1 _) (pow_pos (bb j).1 _)
    linarith only [red,pos,bound (j+1),bound (j+2)]
  let P := g 0 0*g 0 1*g 0 2
  let encoded (i j : I) : ℤ := ![e (j+1)*e (j+2),a j*e j,b j*e j] i
  have balance (i j : I) : d^2 * encoded i j = P*g i j := by
    fin_cases i
    · change d^2*(e (j+1)*e (j+2))=_
      calc
        _ = edge g (j+1)*edge g (j+2) := by rw [ee,ee]; ring
        _ = _ := middle_product g j
    · change d^2*(a j*e j)=_
      calc
        _ = edge g j*(g 0 j*g 1 j) := by rw [ee,ha]; ring
        _ = _ := by rw [←mul_assoc,top_product]; rfl
    · change d^2*(b j*e j)=_
      calc
        _ = edge g j*(g 0 j*g 2 j) := by rw [ee,hb]; ring
        _ = _ := by rw [←mul_assoc,top_product]; rfl
  have dvdP : d^2 ∣ P := WholeSquareCanonicalPrimitive.primitive_cancel s.property.1 gp
    (pow_pos dp 2) (fun i j => ⟨_,(balance i j).symm⟩)
  obtain ⟨k,hk⟩ := dvdP
  have pp : 0 < P := mul_pos (mul_pos (gp _ _) (gp _ _)) (gp _ _)
  have kp : 0 < k := pos_of_mul_pos_right (hk ▸ pp) (sq_nonneg d)
  have be := balance i j
  rw [hk,mul_assoc] at be
  have eb := mul_left_cancel₀ (pow_ne_zero 2 dp.ne') be
  have le : g i j ≤ encoded i j := by
    rw [eb]; exact le_mul_of_one_le_left (gp i j).le (by omega)
  apply (pow_le_pow_left₀ (gp i j).le le 3).trans_lt
  have up {u v : ℤ} (vp : 0 < v) (uu : u^3 < 2*B^3) (vv : v^3 < 2*B^3) :
      (u*v)^3 < 4*B^6 := by
    rw [mul_pow]
    calc
      _ < (2*B^3)*(2*B^3) := mul_lt_mul_of_pos_right uu (pow_pos vp 3) |>.trans
          (mul_lt_mul_of_pos_left vv (by positivity))
      _ = _ := by ring
  have au (k : I) := pow_le_pow_left₀ (ab k).1.le (ab k).2 3
  have bu (k : I) := pow_le_pow_left₀ (bb k).1.le (bb k).2 3
  have bn := pow_pos Bp 3
  fin_cases i
  · exact up (en _) (eu _) (eu _)
  · exact up (en _) (by linarith only [au j,bn]) (eu _)
  · exact up (en _) (by linarith only [bu j,bn]) (eu _)

/-- The two projective representatives may have independently chosen contents. -/
theorem projective_pair_height (s : Square) {c₁ c₂ H₁ H₂ : ℕ} {a b : I → ℕ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (ha : ∀ j, s.val 0 j * s.val 1 j = (c₁ : ℤ) * (a j : ℤ))
    (hb : ∀ j, s.val 0 j * s.val 2 j = (c₂ : ℤ) * (b j : ℤ))
    (haH : ∀ j, a j ≤ H₁) (hbH : ∀ j, b j ≤ H₂) :
    WholeSquareRarityCornerProduct.height s.val ^ 3 <
      12 * ((H₁ : ℤ) * (H₂ : ℤ)) ^ 6 := by
  let d := c₁.gcd c₂
  let A (j : I) : ℤ := ((c₁ / d * a j : ℕ) : ℤ)
  let B (j : I) : ℤ := ((c₂ / d * b j : ℕ) : ℤ)
  obtain ⟨hd,hA,hB⟩ :=
    WholeSquareHeronLineScales.physical_common_scale s hc₁ hc₂ ha hb haH hbH
  let tab (i j : I) := if i=0 then A j else B j
  let M := WholeSquareRarityCornerProduct.height tab
  have ua (j : I) : A j ≤ M := by
    simpa [tab,M] using WholeSquareRarityCornerProduct.root_le_height tab 0 j
  have ub (j : I) : B j ≤ M := by
    simpa [tab,M] using WholeSquareRarityCornerProduct.root_le_height tab 1 j
  have ap (j : I) : 0 < A j := Int.natCast_pos.mpr (hA j).2.1
  have bp (j : I) : 0 < B j := Int.natCast_pos.mpr (hB j).2.1
  have maxbound : M^6 ≤ 3 * ((H₁ : ℤ) * (H₂ : ℤ))^6 := by
    obtain ⟨i,j,h⟩ := WholeSquareRarityCornerProduct.height_attained tab
    change (WholeSquareRarityCornerProduct.height tab)^6 ≤ _
    rw [h]
    by_cases hi : i=0
    · simp only [tab,if_pos hi]
      simpa only [A,Nat.cast_le,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat] using
        (Int.ofNat_le.mpr (hA j).2.2)
    · simp only [tab,if_neg hi]
      simpa only [B,Nat.cast_le,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat] using
        (Int.ofNat_le.mpr (hB j).2.2)
  obtain ⟨i,j,h⟩ := WholeSquareRarityCornerProduct.height_attained s.val
  rw [h]
  have hu := common_scale_height s (d:=(d:ℤ)) (B:=M) (by exact_mod_cast hd)
    ((ap 0).trans_le (ua 0)) (a:=A) (b:=B) (fun j => (hA j).1) (fun j => (hB j).1)
    (fun j => ⟨ap j,ua j⟩) (fun j => ⟨bp j,ub j⟩) i j
  linarith only [hu,maxbound]

/-- Permuting the rows and exchanging the two axes preserves primitive physical squares. -/
def oriented (s : Square) (r : Equiv.Perm I) (transpose : Bool) : Square := by
  cases transpose
  · refine ⟨fun i j => s.val (r i) j, ?_, ?_⟩
    · intro p hp all
      exact s.property.1 p hp (fun i j => by simpa using all (r.symm i) j)
    · obtain ⟨S,h⟩ := s.property.2
      exact ⟨S, fun i j => h.pos _ _, fun _ _ _ _ e => ⟨r.injective (h.distinct e).1,(h.distinct e).2⟩,
        fun i => h.rows _, fun j => (Equiv.sum_comp r _).trans (h.cols j)⟩
  · refine ⟨fun i j => s.val j (r i), ?_, ?_⟩
    · intro p hp all
      exact s.property.1 p hp (fun i j => by simpa using all (r.symm j) i)
    · obtain ⟨S,h⟩ := s.property.2
      exact ⟨S, fun i j => h.pos _ _, fun _ _ _ _ e => ⟨r.injective (h.distinct e).2,(h.distinct e).1⟩,
        fun i => h.cols _, fun j => (Equiv.sum_comp r _).trans (h.rows j)⟩

open WholeSquareRarityCornerProduct (height root_le_height height_attained)

theorem oriented_height (s : Square) (r : Equiv.Perm I) (t : Bool) :
    height (oriented s r t).val = height s.val := by
  obtain ⟨i,j,h⟩ := height_attained (oriented s r t).val
  obtain ⟨k,l,v⟩ := height_attained s.val
  apply le_antisymm
  · rw [h]
    cases t <;> exact root_le_height s.val _ _
  · rw [v]
    cases t
    · simpa [oriented] using root_le_height (oriented s r false).val (r.symm k) l
    · simpa [oriented] using root_le_height (oriented s r true).val (r.symm l) k

/-- Heights of two positive projective triples with product at most K. Choosing
their actual contents minimizes the two heights. -/
def PairBound (s : Square) (K : ℕ) : Prop :=
  ∃ (c₁ c₂ H₁ H₂ : ℕ) (a b : I → ℕ), 0<c₁ ∧ 0<c₂ ∧ H₁*H₂≤K ∧
    (∀ j, s.val 0 j * s.val 1 j = (c₁ : ℤ) * (a j : ℤ)) ∧
    (∀ j, s.val 0 j * s.val 2 j = (c₂ : ℤ) * (b j : ℤ)) ∧
    (∀ j, a j ≤ H₁) ∧ (∀ j, b j ≤ H₂)

theorem adaptive_height (s : Square) {K : ℕ}
    (h : ∃ r t, PairBound (oriented s r t) K) :
    height s.val ^ 3 < 12 * (K : ℤ)^6 := by
  obtain ⟨r,t,c₁,c₂,H₁,H₂,a,b,h₁,h₂,cap,ha,hb,ua,ub⟩ := h
  have e := projective_pair_height (oriented s r t) h₁ h₂ ha hb ua ub
  rw [oriented_height] at e
  have c : (H₁ : ℤ)*H₂ ≤ K := by exact_mod_cast cap
  exact e.trans_le (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) c 6) (by decide))

/-- All primitive labelled grids form a finite set iff each admits two parallel
projective product triples within one common height-product budget. -/
theorem finite_iff_adaptive_pair :
    Finite Square ↔ ∃ K : ℕ, ∀ s : Square, ∃ r t, PairBound (oriented s r t) K := by
  classical
  constructor
  · intro hn
    let _ := Fintype.ofFinite Square
    let A (s : Square) (j : I) := (s.val 0 j * s.val 1 j).toNat
    let B (s : Square) (j : I) := (s.val 0 j * s.val 2 j).toNat
    let cost (s : Square) := Finset.univ.sup (A s) * Finset.univ.sup (B s)
    refine ⟨Finset.univ.sup cost, fun s => ⟨1,false,1,1,_,_,A s,B s,by decide,by decide,
      (Finset.le_sup (f:=cost) (Finset.mem_univ s)), ?_, ?_,
      fun j => Finset.le_sup (f:=A s) (Finset.mem_univ j),
      fun j => Finset.le_sup (f:=B s) (Finset.mem_univ j)⟩⟩
    all_goals
      obtain ⟨_,hg⟩ := s.property.2
      intro j
      simp [oriented,A,B,Int.toNat_of_nonneg (mul_nonneg (hg.pos _ _).le (hg.pos _ _).le)]
  · rintro ⟨K,h⟩
    let M := 12*K^6
    have bound (g : Square) (i j : I) : (g.val i j).toNat < M := by
      obtain ⟨_,gh⟩ := g.property.2
      have low := root_le_height g.val i j
      have hp := gh.pos i j
      have hz : 1 ≤ height g.val := by omega
      have cub := pow_le_pow_right₀ hz (by decide : 1 ≤ 3)
      simp only [pow_one] at cub
      have e := low.trans_lt (cub.trans_lt (adaptive_height g (h g)))
      exact_mod_cast (show ((g.val i j).toNat : ℤ) < (M : ℤ) by
        simpa [M,Int.toNat_of_nonneg hp.le] using e)
    let code (g : Square) (i j : I) : Fin M := ⟨_,bound g i j⟩
    apply Finite.of_injective code
    intro g h eq
    obtain ⟨_,gp⟩ := g.property.2
    obtain ⟨_,hp⟩ := h.property.2
    apply Subtype.ext
    funext i j
    have e : (g.val i j).toNat = (h.val i j).toNat :=
      congrArg Fin.val (congrFun (congrFun eq i) j)
    have := gp.pos i j
    have := hp.pos i j
    omega

#print axioms opposite_pair
#print axioms cancel_twice_cube
#print axioms common_scale_height
#print axioms projective_pair_height
#print axioms oriented
#print axioms oriented_height
#print axioms adaptive_height
#print axioms finite_iff_adaptive_pair

end OMA.SemiMagicCubes.WholeSquareHeronTwoLineHeight

