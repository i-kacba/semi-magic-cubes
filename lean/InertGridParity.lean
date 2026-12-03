import SupportedGridShapes
import AxialGapSearch

/-! Inert-prime valuations of the nine faces of a sorted integer cube grid.
There is no fourth-power support hypothesis in the parity and exact valuation theorems. -/

namespace OMA.SemiMagicCubes.InertGridParity

open ResearchClaims ThreeAdicTree EdgeGluing

abbrev H (g : Grid ℤ) (q : Fin 3) := SixGaps.gap (SixGaps.transpose g) q
abbrev V (g : Grid ℤ) (r : Fin 3) := SixGaps.gap g r
abbrev F (p : ℕ) (g : Grid ℤ) (r q : Fin 3) := padicValInt p (rectangleProduct g r q)

private theorem diff_cube (x y : ℤ) : y^3-x^3=(y-x)*(y^2+y*x+x^2) := by ring

theorem gap_edge_parity {p : ℕ} [Fact p.Prime] (hp : p%3=2) {x y : ℤ}
    (hx : 0<x) (hxy : x<y) : padicValInt p (y-x) ≡ padicValInt p (y^3-x^3) [MOD 2] := by
  have hy := hx.trans hxy
  have h := inert_pair hp (y:ℚ) (x:ℚ) (by exact_mod_cast hx)
  have hc : ((y^2+y*x+x^2 : ℤ) : ℚ)=(y:ℚ)^2+y*x+x^2 := by push_cast; rfl
  rw [←hc,padicValRat.of_int] at h
  obtain ⟨u,hu⟩ := h
  rw [diff_cube, padicValInt.mul (sub_ne_zero.mpr hxy.ne') (by positivity)]
  unfold Nat.ModEq
  omega

theorem gap_edge_exact {p : ℕ} [Fact p.Prime] (hp : p%3=2) {x y : ℤ}
    (hxy : x<y) (unit : ¬(p:ℤ)∣x ∨ ¬(p:ℤ)∣y) :
    padicValInt p (y-x)=padicValInt p (y^3-x^3) := by
  have n : ¬(p:ℤ)∣y^2+y*x+x^2 := by
    intro d
    have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr d
    push_cast at e
    obtain ⟨ey,ex⟩ := inert_quadratic_residue hp e
    exact unit.elim (· ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ex))
      (· ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ey))
  rw [diff_cube,padicValInt.mul (sub_ne_zero.mpr hxy.ne') (by intro zero; exact n (by rw [zero]; exact dvd_zero _)),
    padicValInt.eq_zero_of_not_dvd n,add_zero]

private theorem H_at {g : Grid ℤ} (hg : SortedRootGrid g) (i q : Fin 3) :
    H g q=g i (indexPair q).2^3-g i (indexPair q).1^3 := by
  change g 0 _^3-g 0 _^3=_
  linarith only [AxialSearch.rectangle hg i 0 (indexPair q).1 (indexPair q).2]

private theorem V_at {g : Grid ℤ} (hg : SortedRootGrid g) (r j : Fin 3) :
    V g r=g (indexPair r).2 j^3-g (indexPair r).1 j^3 := by
  change g _ 0^3-g _ 0^3=_
  linarith only [AxialSearch.rectangle hg (indexPair r).1 (indexPair r).2 j 0]

private theorem hpos {g : Grid ℤ} (hg : SortedRootGrid g) (i q : Fin 3) : 0<horizontalStep g i q :=
  sub_pos.mpr (hg.2.2.1 i (pair_lt q))

private theorem vpos {g : Grid ℤ} (hg : SortedRootGrid g) (r j : Fin 3) : 0<verticalStep g r j :=
  sub_pos.mpr (hg.2.2.2.1 j (pair_lt r))

private theorem face_sum {p : ℕ} [Fact p.Prime] {g : Grid ℤ} (hg : SortedRootGrid g) (r q : Fin 3) :
    F p g r q = padicValInt p (horizontalStep g (indexPair r).1 q)+padicValInt p (horizontalStep g (indexPair r).2 q)+
      padicValInt p (verticalStep g r (indexPair q).1)+padicValInt p (verticalStep g r (indexPair q).2) := by
  unfold F rectangleProduct
  rw [padicValInt.mul (mul_ne_zero (mul_ne_zero (hpos hg _ _).ne' (hpos hg _ _).ne') (vpos hg _ _).ne')
    (vpos hg _ _).ne',padicValInt.mul (mul_ne_zero (hpos hg _ _).ne' (hpos hg _ _).ne') (vpos hg _ _).ne',
    padicValInt.mul (hpos hg _ _).ne' (hpos hg _ _).ne']

private theorem hpar {p : ℕ} [Fact p.Prime] (hp : p%3=2) {g : Grid ℤ}
    (hg : SortedRootGrid g) (i q : Fin 3) : padicValInt p (horizontalStep g i q) ≡ padicValInt p (H g q) [MOD 2] := by
  rw [H_at hg i q]
  exact gap_edge_parity hp (hg.2.1 _ _) (hg.2.2.1 i (pair_lt q))

private theorem vpar {p : ℕ} [Fact p.Prime] (hp : p%3=2) {g : Grid ℤ}
    (hg : SortedRootGrid g) (r j : Fin 3) : padicValInt p (verticalStep g r j) ≡ padicValInt p (V g r) [MOD 2] := by
  rw [V_at hg r j]
  exact gap_edge_parity hp (hg.2.1 _ _) (hg.2.2.2.1 j (pair_lt r))

theorem even_face {p : ℕ} [Fact p.Prime] (hp : p%3=2) {g : Grid ℤ} (hg : SortedRootGrid g)
    (r q : Fin 3) : Even (F p g r q) := by
  rw [face_sum hg,Nat.even_iff]
  have a := hpar hp hg (indexPair r).1 q
  have b := hpar hp hg (indexPair r).2 q
  have c := vpar hp hg r (indexPair q).1
  have d := vpar hp hg r (indexPair q).2
  unfold Nat.ModEq at a b c d; omega

private theorem val_three {p : ℕ} [Fact p.Prime] (f : Fin 3 → ℤ) (hf : ∀ i, 0<f i) :
    padicValInt p (∏ i, f i)=∑ i, padicValInt p (f i) := by
  rw [Fin.prod_univ_three,Fin.sum_univ_three,padicValInt.mul (mul_ne_zero (hf 0).ne' (hf 1).ne') (hf 2).ne',
    padicValInt.mul (hf 0).ne' (hf 1).ne']

private theorem val_delta {p : ℕ} [Fact p.Prime] {g : Grid ℤ} (hg : SortedRootGrid g) :
    padicValInt p (SixGaps.gapProduct g)=(∑ r, padicValInt p (V g r))+(∑ q, padicValInt p (H g q)) := by
  have R (r : Fin 3) : 0<V g r := by
    rw [V_at hg r 0]; apply sub_pos.mpr
    exact (Odd.pow_lt_pow (by decide : Odd 3)).mpr (hg.2.2.2.1 _ (pair_lt r))
  have C (q : Fin 3) : 0<H g q := by
    rw [H_at hg 0 q]; apply sub_pos.mpr
    exact (Odd.pow_lt_pow (by decide : Odd 3)).mpr (hg.2.2.1 _ (pair_lt q))
  change padicValInt p ((∏ s, V g s)*(∏ s, H g s))=_
  rw [padicValInt.mul (Finset.prod_pos (s:=Finset.univ) (fun r _ => R r)).ne' (Finset.prod_pos (s:=Finset.univ) (fun q _ => C q)).ne',
    val_three _ R,val_three _ C]

theorem sum_faces {p : ℕ} [Fact p.Prime] {g : Grid ℤ} (hg : SortedRootGrid g) :
    (∑ r, ∑ q, F p g r q)=2*((∑ i, ∑ q, padicValInt p (horizontalStep g i q))+
      (∑ r, ∑ j, padicValInt p (verticalStep g r j))) := by
  simp only [face_sum hg,Fin.sum_univ_three]
  simp [indexPair,Fin.isValue]
  ring

/-- Faces whose valuation at this particular prime is 2 modulo 4. -/
def defectCount (p : ℕ) (g : Grid ℤ) : ℕ :=
  (Finset.univ.filter (fun t : Fin 3 × Fin 3 => F p g t.1 t.2 %4=2)).card

theorem inert_grid_parity {p : ℕ} [Fact p.Prime] (hp : p%3=2) {g : Grid ℤ} (hg : SortedRootGrid g) :
    defectCount p g % 2 = padicValInt p (SixGaps.gapProduct g) % 2 := by
  let halves (r q : Fin 3) := F p g r q / 2
  have twice (r q : Fin 3) : F p g r q=2*halves r q := by
    have ev := Nat.even_iff.mp (even_face hp hg r q)
    dsimp [halves]; omega
  have S := sum_faces (p:=p) hg
  simp_rw [twice,←Finset.mul_sum] at S
  have hsum := Nat.eq_of_mul_eq_mul_left (by decide : 0<2) S
  have card : defectCount p g ≡ ∑ r, ∑ q, halves r q [MOD 2] := by
    unfold defectCount
    rw [Finset.card_filter,Fintype.sum_prod_type]
    apply Nat.ModEq.sum; intro r _
    apply Nat.ModEq.sum; intro q _
    dsimp only
    rw [twice]
    unfold Nat.ModEq
    split <;> omega
  have h := Nat.ModEq.sum (s:=Finset.univ) fun i _ =>
    Nat.ModEq.sum (s:=Finset.univ) fun q _ => hpar hp hg i q
  have v := Nat.ModEq.sum (s:=Finset.univ) fun r _ =>
    Nat.ModEq.sum (s:=Finset.univ) fun j _ => vpar hp hg r j
  have both := h.add v
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←Finset.mul_sum] at both
  rw [hsum] at card
  have result := card.trans both
  unfold Nat.ModEq at result
  rw [val_delta hg]
  omega

#print axioms gap_edge_parity
#print axioms gap_edge_exact
#print axioms even_face
#print axioms sum_faces
#print axioms inert_grid_parity

def FaceSupported (g : Grid ℤ) (r q : Fin 3) : Prop :=
  ∃ i j : Fin 4, ∃ t : ℚ, (rectangleProduct g r q : ℚ)=(2:ℚ)^i.val*3^j.val*t^4

theorem defect_not_supported {p : ℕ} [Fact p.Prime] (hp : 3<p) {g : Grid ℤ} {r q : Fin 3}
    (bad : F p g r q%4=2) : ¬FaceSupported g r q := by
  rintro ⟨i,j,t,E⟩
  have P : rectangleProduct g r q≠0 := by
    intro z; unfold F at bad; rw [z] at bad; simp at bad
  have T : t≠0 := by rintro rfl; simp at E; exact P E
  have small (a : ℕ) (ha : 0<a) (hap : a<p) : padicValRat p (a:ℚ)=0 := by
    rw [show (a:ℚ)=((a:ℤ):ℚ) by norm_num,padicValRat.of_int]
    have nd : ¬(p:ℤ)∣(a:ℤ) := by exact_mod_cast (Nat.not_dvd_of_pos_of_lt ha hap)
    rw [padicValInt.eq_zero_of_not_dvd nd]; simp
  have v := congrArg (padicValRat p) E
  rw [padicValRat.of_int,padicValRat.mul (by positivity) (pow_ne_zero _ T),
    padicValRat.mul (by positivity) (by positivity),padicValRat.pow,padicValRat.pow,padicValRat.pow] at v
  have a : padicValRat p (2:ℚ)=0 := small 2 (by decide) (by omega)
  have b : padicValRat p (3:ℚ)=0 := small 3 (by decide) hp
  simp [a,b] at v
  unfold F at bad; omega

theorem odd_defects {p : ℕ} [Fact p.Prime] (hp : p%3=2) {g : Grid ℤ} (hg : SortedRootGrid g)
    (odd : Odd (padicValInt p (SixGaps.gapProduct g))) :
    Odd (defectCount p g) := Nat.odd_iff.mpr ((inert_grid_parity hp hg).trans (Nat.odd_iff.mp odd))

theorem odd_gap_forces_unsupported {p : ℕ} [Fact p.Prime] (hp : p%3=2) (large : 3<p)
    {g : Grid ℤ} (hg : SortedRootGrid g) (odd : Odd (padicValInt p (SixGaps.gapProduct g))) :
    ∃ r q, F p g r q%4=2 ∧ ¬FaceSupported g r q := by
  have n := Nat.odd_iff.mp (odd_defects hp hg odd)
  have pos : 0<defectCount p g := by omega
  obtain ⟨⟨r,q⟩,hr⟩ := Finset.card_pos.mp pos
  have h := (Finset.mem_filter.mp hr).2
  exact ⟨r,q,h,defect_not_supported large h⟩

private theorem endpoint_or {p : ℕ} {x y : ℤ} (h : ¬(p:ℤ)^3 ∣ y^3-x^3) :
    ¬(p:ℤ)∣x ∨ ¬(p:ℤ)∣y := by
  by_contra! d
  obtain ⟨a,ha⟩ := d.1; obtain ⟨b,hb⟩ := d.2
  exact h ⟨b^3-a^3,by rw [ha,hb]; ring⟩

/-- A unit endpoint on each of a face's four edges suffices. -/
theorem face_exact {p : ℕ} [Fact p.Prime] (hp : p%3=2) {g : Grid ℤ} (hg : SortedRootGrid g)
    (r q : Fin 3)
    (hu : ∀ i ∈ [((indexPair r).1),((indexPair r).2)], ¬(p:ℤ)∣g i (indexPair q).1 ∨ ¬(p:ℤ)∣g i (indexPair q).2)
    (vu : ∀ j ∈ [((indexPair q).1),((indexPair q).2)], ¬(p:ℤ)∣g (indexPair r).1 j ∨ ¬(p:ℤ)∣g (indexPair r).2 j) :
    F p g r q=2*(padicValInt p (H g q)+padicValInt p (V g r)) := by
  have h (i : Fin 3) (hi : i∈[(indexPair r).1,(indexPair r).2]) :
      padicValInt p (horizontalStep g i q)=padicValInt p (H g q) := by
    rw [H_at hg i q]; exact gap_edge_exact hp (hg.2.2.1 i (pair_lt q)) (hu i hi)
  have v (j : Fin 3) (hj : j∈[(indexPair q).1,(indexPair q).2]) :
      padicValInt p (verticalStep g r j)=padicValInt p (V g r) := by
    rw [V_at hg r j]; exact gap_edge_exact hp (hg.2.2.2.1 j (pair_lt r)) (vu j hj)
  rw [face_sum hg,h _ (by simp),h _ (by simp),v _ (by simp),v _ (by simp)]
  omega

theorem unit_face_exact {p : ℕ} [Fact p.Prime] (hp : p%3=2) {g : Grid ℤ} (hg : SortedRootGrid g)
    (units : ∀ i j, ¬(p:ℤ)∣g i j) (r q : Fin 3) :
    F p g r q=2*(padicValInt p (H g q)+padicValInt p (V g r)) :=
  face_exact hp hg r q (fun i _ => Or.inl (units i _)) (fun j _ => Or.inl (units _ j))

theorem shallow_face_exact {p : ℕ} [Fact p.Prime] (hp : p%3=2) {g : Grid ℤ} (hg : SortedRootGrid g)
    (r q : Fin 3) (h : ¬(p:ℤ)^3∣H g q) (v : ¬(p:ℤ)^3∣V g r) :
    F p g r q=2*(padicValInt p (H g q)+padicValInt p (V g r)) :=
  face_exact hp hg r q (fun i _ => endpoint_or (H_at hg i q ▸ h))
    (fun j _ => endpoint_or (V_at hg r j ▸ v))

theorem unit_xor_mask {p : ℕ} [Fact p.Prime] (hp : p%3=2) {g : Grid ℤ} (hg : SortedRootGrid g)
    (units : ∀ i j, ¬(p:ℤ)∣g i j) (r q : Fin 3) :
    F p g r q%4=2 ↔ padicValInt p (V g r)%2 ≠ padicValInt p (H g q)%2 := by
  rw [unit_face_exact hp hg units]; omega

#print axioms defect_not_supported
#print axioms odd_defects
#print axioms odd_gap_forces_unsupported
#print axioms face_exact
#print axioms unit_face_exact
#print axioms shallow_face_exact
#print axioms unit_xor_mask

/-- If an inert prime is sufficiently large relative to the original gap, every
positive representation of the scaled gap is obtained by scaling a representation
of the original gap. The bound is independent of the exponent. -/
theorem inert_scale_pair {p : ℕ} [hp : Fact p.Prime] (hi : p%3=2) {D : ℤ}
    (bound : D≤(p:ℤ)^6) (k : ℕ) {x y : ℤ} (hx : 0<x) (hxy : x<y)
    (eq : y^3-x^3=D*((p:ℤ)^k)^3) :
    ∃ a b : ℤ, 0<a ∧ a<b ∧ b^3-a^3=D ∧ x=(p:ℤ)^k*a ∧ y=(p:ℤ)^k*b := by
  have pos : 0<(p:ℤ) := by exact_mod_cast hp.out.pos
  induction k generalizing x y with
  | zero => exact ⟨x,y,hx,hxy,by simpa using eq,by simp,by simp⟩
  | succ k ih =>
    let A : ℤ := (p:ℤ)^(k+1)
    have hA : 0<A := pow_pos pos _
    have pa : (p:ℤ)≤A := by dsimp [A]; rw [pow_succ]; nlinarith only [pow_pos pos k,pos]
    have divboth : (p:ℤ)∣x ∧ (p:ℤ)∣y := by
      by_contra! unit
      have one : ¬(p:ℤ)∣x ∨ ¬(p:ℤ)∣y := by tauto
      have v := gap_edge_exact hi hxy one
      have E : (p:ℤ)^((k+1)*3) ∣ y^3-x^3 := by rw [eq,pow_mul]; exact dvd_mul_left _ _
      have v₁ := (padicValInt_dvd_iff (p:=p) ((k+1)*3) _).mp E
      have gn : y^3-x^3≠0 := sub_ne_zero.mpr ((Odd.pow_lt_pow (by decide : Odd 3)).mpr hxy).ne'
      have div : A^3∣y-x := by
        change ((p:ℤ)^(k+1))^3 ∣ _
        rw [←pow_mul,padicValInt_dvd_iff]
        exact Or.inr (v ▸ (v₁.resolve_left gn))
      have lo := Int.le_of_dvd (sub_pos.mpr hxy) div
      have ub : (y-x)^3<y^3-x^3 := by
        nlinarith only [mul_pos (mul_pos hx (hx.trans hxy)) (sub_pos.mpr hxy)]
      have sb : D≤A^6 := bound.trans (by gcongr)
      have lower : D*A^3≤(y-x)^3 := calc
        D*A^3 ≤ A^6*A^3 := by gcongr
        _ = (A^3)^3 := by ring
        _ ≤ (y-x)^3 := (Odd.pow_le_pow (by decide : Odd 3)).mpr lo
      exact (not_lt_of_ge lower) (eq ▸ ub)
    obtain ⟨a,ha⟩ := divboth.1
    obtain ⟨b,hb⟩ := divboth.2
    rw [ha,hb] at eq hxy
    rw [ha] at hx
    have e : b^3-a^3=D*((p:ℤ)^k)^3 := by
      apply (mul_left_cancel₀ (pow_ne_zero 3 pos.ne'))
      rw [pow_succ] at eq
      linear_combination eq
    obtain ⟨u,v,hu,huv,du,au,bv⟩ := ih (pos_of_mul_pos_right hx pos.le) ((mul_lt_mul_iff_right₀ pos).mp hxy) e
    exact ⟨u,v,hu,huv,du,by rw [ha,au,pow_succ]; ring,by rw [hb,bv,pow_succ]; ring⟩

theorem three_starts_inert_scale {p : ℕ} [hprime : Fact p.Prime] (hi : p%3=2) {D : ℕ}
    (bound : D≤p^6) (k : ℕ) :
    AxialSearch.ThreeStarts (D*(p^k)^3) ↔ AxialSearch.ThreeStarts D := by
  have pos := hprime.out.pos
  constructor
  · rintro ⟨x,y,mono,pts⟩
    have pairs (i : Fin 3) : ∃ a b : ℕ, 0<a ∧ a<b ∧ b^3=a^3+D ∧ x i=p^k*a := by
      obtain ⟨hx,hxy,eq⟩ := pts i
      have e : (y i:ℤ)^3-(x i:ℤ)^3=(D:ℤ)*((p:ℤ)^k)^3 := by
        apply sub_eq_iff_eq_add.mpr
        exact_mod_cast eq.trans (Nat.add_comm ..)
      obtain ⟨a,b,ha,hb,hD,ax,_⟩:=inert_scale_pair hi (by exact_mod_cast bound) k
        (by exact_mod_cast hx) (by exact_mod_cast hxy) e
      refine ⟨a.toNat,b.toNat,by omega,by omega,?_,?_⟩
      · apply Int.ofNat_inj.mp; push_cast
        rw [Int.toNat_of_nonneg ha.le,Int.toNat_of_nonneg (ha.trans hb).le]; linarith
      · apply Int.ofNat_inj.mp; push_cast; rw [Int.toNat_of_nonneg ha.le]; exact ax
    choose a b ha hab he ax using pairs
    refine ⟨a,b,?_,fun i => ⟨ha i,hab i,he i⟩⟩
    intro i j hij
    have h := mono hij
    rw [ax,ax] at h
    exact (Nat.mul_lt_mul_left (pow_pos pos k)).mp h
  · rintro ⟨x,y,mono,pts⟩
    refine ⟨fun i => p^k*x i,fun i => p^k*y i,fun _ _ h => Nat.mul_lt_mul_of_pos_left (mono h) (pow_pos pos _),?_⟩
    intro i
    obtain ⟨a,b,eq⟩ := pts i
    exact ⟨Nat.mul_pos (pow_pos pos k) a,Nat.mul_lt_mul_of_pos_left b (pow_pos pos _),by rw [mul_pow,eq]; ring⟩

#print axioms inert_scale_pair
#print axioms three_starts_inert_scale

def controlColumnGap : ℕ := 21302334250076367

theorem control_first_gap :
    H (fun i j => (eightRoots i j : ℤ)) 0 = (controlColumnGap : ℤ) := by decide +kernel

private def factors : List ℕ := [3,3,3,61,61,61,421,907,9103]

private def subproducts : List ℕ → List ℕ
  | [] => [1]
  | p::ps => subproducts ps ++ (subproducts ps).map (p*·)

private theorem divisor_covered (ps : List ℕ) (prime : ∀ p ∈ ps, Nat.Prime p) {h : ℕ}
    (d : h∣ps.prod) : h∈subproducts ps := by
  induction ps generalizing h with
  | nil => simpa [subproducts] using Nat.eq_one_of_dvd_one d
  | cons p ps ih =>
    have pp := prime p (by simp)
    have rest : ∀ r ∈ ps, Nat.Prime r := fun r hr => prime r (List.mem_cons_of_mem _ hr)
    change h∣p*ps.prod at d
    by_cases hp : p∣h
    · obtain ⟨u,rfl⟩ := hp
      exact List.mem_append_right _ (List.mem_map.mpr ⟨u,ih rest (Nat.dvd_of_mul_dvd_mul_left pp.pos d),rfl⟩)
    · exact List.mem_append_left _ (ih rest ((pp.coprime_iff_not_dvd.mpr hp).symm.dvd_of_dvd_mul_left d))

private def discr (h : ℕ) := 3*(4*(controlColumnGap/h)-h^2)

set_option maxRecDepth 8192 in
private theorem control_divisors :
    ∀ h ∈ subproducts factors, h^3 < controlColumnGap →
    (discr h).sqrt ^ 2 = discr h →
    ((discr h).sqrt-3*h)/6=118218 ∨ ((discr h).sqrt-3*h)/6=264252 := by decide +kernel

theorem control_two_pairs (x y : ℕ) (hx : 0<x) (hxy : x<y) :
    y^3=x^3+controlColumnGap ↔ (x=118218 ∧ y=284199) ∨ (x=264252 ∧ y=341295) := by
  constructor
  · intro eq
    let h := y-x
    have hh : 0<h := by dsimp [h]; omega
    have hy : y=x+h := by dsimp [h]; omega
    have E := (AxialSearch.divisor_square_iff (x:=x) (D:=controlColumnGap) hh).mp (hy ▸ eq)
    have shape : discr h=(3*(2*x+h))^2 := by
      have d : 4*(controlColumnGap/h)-h^2=3*(2*x+h)^2 := by omega
      unfold discr; rw [d]; ring
    have small : h^3<controlColumnGap := by
      rw [hy] at eq
      nlinarith only [eq, mul_pos (mul_pos hx hh) (show 0<x+h by omega)]
    have fact : factors.prod=controlColumnGap := by decide +kernel
    have pr : ∀ p ∈ factors, Nat.Prime p := by norm_num [factors,List.mem_cons]
    have roots := control_divisors h (divisor_covered factors pr (fact ▸ E.1)) small
      (by rw [shape,Nat.sqrt_eq'])
    rw [shape,Nat.sqrt_eq'] at roots
    have atx : x=118218 ∨ x=264252 := by omega
    rcases atx with rfl|rfl
    · exact Or.inl ⟨rfl,(Odd.pow_inj (by decide : Odd 3)).mp (by norm_num [controlColumnGap] at eq ⊢; exact eq)⟩
    · exact Or.inr ⟨rfl,(Odd.pow_inj (by decide : Odd 3)).mp (by norm_num [controlColumnGap] at eq ⊢; exact eq)⟩
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> decide +kernel

theorem control_no_three_starts : ¬AxialSearch.ThreeStarts controlColumnGap := by
  rintro ⟨x,y,mono,pts⟩
  have starts (i : Fin 3) : x i=118218 ∨ x i=264252 :=
    ((control_two_pairs _ _ (pts i).1 (pts i).2.1).mp (pts i).2.2).imp And.left And.left
  have a := starts 0; have b := starts 1; have c := starts 2
  have d := mono (show (0:Fin 3)<1 by decide)
  have e := mono (show (1:Fin 3)<2 by decide)
  omega

theorem control_scaled_grid_exclusion {p : ℕ} [Fact p.Prime] (hi : p%3=2)
    (bound : controlColumnGap≤p^6) (k : ℕ) {g : Grid ℤ} (hg : SortedRootGrid g) (q : Fin 3) :
    H g q ≠ (controlColumnGap*(p^k)^3 : ℕ) ∧ V g q ≠ (controlColumnGap*(p^k)^3 : ℕ) := by
  have no := fun h => control_no_three_starts ((three_starts_inert_scale hi bound k).mp h)
  have horizontal {G : Grid ℤ} (hG : SortedRootGrid G) : H G q ≠ (controlColumnGap*(p^k)^3 : ℕ) := by
    intro e
    have S := AxialSearch.three_starts_of_grid hG 0 _ _ (pair_lt q)
    change AxialSearch.ThreeStarts (H G q).toNat at S
    apply no; rwa [e,Int.toNat_natCast] at S
  exact ⟨horizontal hg,horizontal (AxialSearch.transpose_grid hg)⟩

#print axioms control_first_gap
#print axioms control_divisors
#print axioms control_two_pairs
#print axioms control_no_three_starts
#print axioms control_scaled_grid_exclusion

theorem control_557_exclusion (k : ℕ) {g : Grid ℤ} (hg : SortedRootGrid g) (q : Fin 3) :
    H g q ≠ (controlColumnGap*(557^k)^3 : ℕ) ∧ V g q ≠ (controlColumnGap*(557^k)^3 : ℕ) := by
  have : Fact (Nat.Prime 557) := ⟨by decide +kernel⟩
  exact control_scaled_grid_exclusion (p:=557) (by decide) (by decide +kernel) k hg q

#print axioms control_557_exclusion

theorem small_val_face {p : ℕ} [Fact p.Prime] (hp : p%3=2) {g : Grid ℤ} (hg : SortedRootGrid g)
    (r q : Fin 3) (hc : padicValInt p (H g q)<3) (hr : padicValInt p (V g r)<3) :
    F p g r q=2*(padicValInt p (H g q)+padicValInt p (V g r)) := by
  apply shallow_face_exact hp hg r q
  · intro d
    rcases (padicValInt_dvd_iff (p:=p) 3 _).mp d with zero|big
    · rw [H_at hg 0 q] at zero
      exact ((Odd.pow_lt_pow (by decide : Odd 3)).mpr (hg.2.2.1 0 (pair_lt q))).ne' (sub_eq_zero.mp zero)
    · omega
  · intro d
    rcases (padicValInt_dvd_iff (p:=p) 3 _).mp d with zero|big
    · rw [V_at hg r 0] at zero
      exact ((Odd.pow_lt_pow (by decide : Odd 3)).mpr (hg.2.2.2.1 0 (pair_lt r))).ne' (sub_eq_zero.mp zero)
    · omega

private theorem one_entry (f : Fin 3 → ℕ) (one : (∑ i, f i)=1) :
    ∃ s : Fin 3, ∀ i, f i=if i=s then 1 else 0 := by
  rw [Fin.sum_univ_three] at one
  have cases : f 0=1 ∨ f 1=1 ∨ f 2=1 := by omega
  rcases cases with h|h|h
  · exact ⟨0,fun i => by fin_cases i <;> simp <;> omega⟩
  · exact ⟨1,fun i => by fin_cases i <;> simp <;> omega⟩
  · exact ⟨2,fun i => by fin_cases i <;> simp <;> omega⟩

/-- Valuation one for the entire six-gap product forces exactly one full
stripe of three bad faces. No restriction on individual roots is needed. -/
theorem valuation_one_stripe {p : ℕ} [Fact p.Prime] (hp : p%3=2) {g : Grid ℤ} (hg : SortedRootGrid g)
    (one : padicValInt p (SixGaps.gapProduct g)=1) :
    (∃ s : Fin 3, ∀ r q, F p g r q=if r=s then 2 else 0) ∨
    (∃ s : Fin 3, ∀ r q, F p g r q=if q=s then 2 else 0) := by
  rw [val_delta hg] at one
  have zeros (f : Fin 3 → ℕ) (h : (∑ i, f i)=0) : ∀ i, f i=0 := by
    intro i
    have le := Finset.single_le_sum (f:=f) (fun j _ => Nat.zero_le (f j)) (Finset.mem_univ i)
    omega
  by_cases hr : (∑ r, padicValInt p (V g r))=1
  · obtain ⟨s,hs⟩ := one_entry _ hr
    have hz := zeros (fun q => padicValInt p (H g q)) (by omega)
    refine Or.inl ⟨s,fun r q => ?_⟩
    rw [small_val_face hp hg r q (by rw [hz]; decide) (by rw [hs]; split <;> decide),hs,hz]
    split <;> decide
  · obtain ⟨s,hs⟩ := one_entry (fun q => padicValInt p (H g q)) (by omega)
    have hz := zeros (fun r => padicValInt p (V g r)) (by omega)
    refine Or.inr ⟨s,fun r q => ?_⟩
    rw [small_val_face hp hg r q (by rw [hs]; split <;> decide) (by rw [hz]; decide),hs,hz]
    split <;> decide

theorem valuation_one_count {p : ℕ} [Fact p.Prime] (hp : p%3=2) {g : Grid ℤ} (hg : SortedRootGrid g)
    (one : padicValInt p (SixGaps.gapProduct g)=1) : defectCount p g=3 := by
  unfold defectCount
  rcases valuation_one_stripe hp hg one with ⟨s,hs⟩|⟨s,hs⟩ <;>
    simp_rw [hs] <;> fin_cases s <;> decide

abbrev controlRoots (i j : Fin 3) : ℤ := eightRoots i j

theorem control_profiles :
    (∀ r, padicValInt 11 (V controlRoots r)=0 ∧
          padicValInt 29 (V controlRoots r)=(if r=2 then 1 else 0)) ∧
    (∀ q, padicValInt 11 (H controlRoots q)=(if q=2 then 1 else 0) ∧
          padicValInt 29 (H controlRoots q)=0) := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have : Fact (Nat.Prime 29) := ⟨by decide⟩
  have one (p : ℕ) [Fact p.Prime] (z : ℤ) (d : (p:ℤ)∣z) (n : ¬(p:ℤ)^2∣z) : padicValInt p z=1 := by
    have nz : z≠0 := by rintro rfl; exact n (dvd_zero _)
    have lo : 1≤padicValInt p z :=
      ((padicValInt_dvd_iff (p:=p) 1 z).mp (by simpa using d)).resolve_left nz
    have hi : ¬2≤padicValInt p z := fun h => n ((padicValInt_dvd_iff (p:=p) 2 z).mpr (Or.inr h))
    omega
  constructor <;> intro i <;> fin_cases i <;> constructor <;>
    first | exact padicValInt.eq_zero_of_not_dvd (by decide +kernel) | exact one _ _ (by decide +kernel) (by decide +kernel)

def SameGapValuations (p : ℕ) (g G : Grid ℤ) : Prop :=
  (∀ r, padicValInt p (V g r)=padicValInt p (V G r)) ∧
  (∀ q, padicValInt p (H g q)=padicValInt p (H G q))

/-- At 11 all three faces on column pair 12 have valuation two.
At 29 the three on row pair 12 have valuation two. The six axial valuations
at each of these primes suffice, independently of the first cube. -/
theorem control_face_stripes {g : Grid ℤ} (hg : SortedRootGrid g)
    (h11 : SameGapValuations 11 g controlRoots) (h29 : SameGapValuations 29 g controlRoots) (r q : Fin 3) :
    F 11 g r q=(if q=2 then 2 else 0) ∧ F 29 g r q=(if r=2 then 2 else 0) := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have : Fact (Nat.Prime 29) := ⟨by decide⟩
  obtain ⟨R,C⟩ := control_profiles
  have r11 := (h11.1 r).trans (R r).1
  have q11 := (h11.2 q).trans (C q).1
  have r29 := (h29.1 r).trans (R r).2
  have q29 := (h29.2 q).trans (C q).2
  constructor
  · rw [small_val_face (p:=11) (by decide) hg r q (by rw [q11]; split <;> decide) (by omega),r11,q11]
    split <;> decide
  · rw [small_val_face (p:=29) (by decide) hg r q (by omega) (by rw [r29]; split <;> decide),r29,q29]
    split <;> decide

theorem control_five_unsupported {g : Grid ℤ} (hg : SortedRootGrid g)
    (h11 : SameGapValuations 11 g controlRoots) (h29 : SameGapValuations 29 g controlRoots) :
    ∃ S : Finset (Fin 3 × Fin 3), S.card=5 ∧
      ∀ t ∈ S, ¬FaceSupported g t.1 t.2 := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have : Fact (Nat.Prime 29) := ⟨by decide⟩
  refine ⟨Finset.univ.filter (fun t : Fin 3 × Fin 3 => t.1=2 ∨ t.2=2),by decide,?_⟩
  rintro ⟨r,q⟩ h
  obtain ⟨u,v⟩ := control_face_stripes hg h11 h29 r q
  rcases (Finset.mem_filter.mp h).2 with hr|hq
  · change r=2 at hr
    exact defect_not_supported (p:=29) (by decide) (by rw [v,if_pos hr])
  · change q=2 at hq
    exact defect_not_supported (p:=11) (by decide) (by rw [u,if_pos hq])

#print axioms small_val_face
#print axioms valuation_one_stripe
#print axioms valuation_one_count
#print axioms control_profiles
#print axioms control_face_stripes
#print axioms control_five_unsupported

end OMA.SemiMagicCubes.InertGridParity
