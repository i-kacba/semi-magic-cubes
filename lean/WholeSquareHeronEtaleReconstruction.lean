import CubeProgressions
import WholeSquareHeronTransversalIsogeny
import WholeSquareHeronSixShapes

/-! The labelled six-line map on the nonzero root torus, including repeated cells. -/
namespace OMA.SemiMagicCubes.WholeSquareHeronEtaleReconstruction

open WholeSquareUnitaryCubes (I first second third)

abbrev Grid (F : Type*) := I → I → F
abbrev Line := Sum I I

def pair {F : Type*} [Mul F] (g : Grid F) (r j : I) := g (first r) j * g (second r) j

def tr {F : Type*} (g : Grid F) : Grid F := fun i j => g j i

def packet {F : Type*} [Mul F] (g : Grid F) : Line → I → F
  | .inl r => pair g r
  | .inr c => pair (tr g) c

def cubed {F : Type*} [Monoid F] (g : Grid F) : Grid F := fun i j => (g i j)^3

def Balanced {F : Type*} [AddCommMonoid F] (m : Grid F) (S : F) : Prop :=
  (∀ i, ∑ j, m i j = S) ∧ (∀ j, ∑ i, m i j = S)

def normalizedLines {F : Type*} [Field F] (g : Grid F) (l : Line) (j : I) :=
  packet g l j / packet g l 0

def projectiveRoots {F : Type*} [Field F] (g : Grid F) (i j : I) :=
  g i j / g 0 0

private theorem packet_ne {F : Type*} [Field F] {g : Grid F}
    (gn : ∀ i j, g i j ≠ 0) (l : Line) (j : I) : packet g l j ≠ 0 := by
  cases l
  · exact mul_ne_zero (gn _ _) (gn _ _)
  · exact mul_ne_zero (gn _ _) (gn _ _)

section Torus
variable {F : Type*} [Field F]

private theorem three_pair_signs (v : I → F)
    (prod : ∀ r, v (first r)*v (second r) = 1) : ∀ i, v i=v 0 ∧ (v 0)^2=1 := by
  have p : v 0*v 1=1 := prod 0
  have q : v 0*v 2=1 := prod 1
  have r : v 1*v 2=1 := prod 2
  have pn : v 0*v 1 ≠ 0 := p.trans_ne one_ne_zero
  have qn : v 0*v 2 ≠ 0 := q.trans_ne one_ne_zero
  have nz₀ : v 0 ≠ 0 := left_ne_zero_of_mul pn
  have nz₂ : v 2 ≠ 0 := right_ne_zero_of_mul qn
  have e₁ : v 1=v 0 := mul_right_cancel₀ nz₂ (r.trans q.symm)
  have e₂ : v 2=v 0 := (mul_left_cancel₀ nz₀ (p.trans q.symm)).symm.trans e₁
  rw [e₁, ← pow_two] at p
  intro i
  exact ⟨by fin_cases i <;> first | rfl | exact e₁ | exact e₂, p⟩

private theorem ratios_in_column (g h : Grid F) (gn : ∀ i j, g i j ≠ 0)
    (hn : ∀ i j, h i j ≠ 0) (left : ∀ r, ∃ t : F, ∀ j, pair h r j=t*pair g r j)
    (j : I) :
    let v := fun i => (h i j/g i j)/(h i 0/g i 0)
    ∀ i, v i=v 0 ∧ (v 0)^2=1 := by
  dsimp only
  apply three_pair_signs
  intro r
  obtain ⟨t,ht⟩ := left r
  let a := first r
  let b := second r
  have eq (k : I) : h a k*h b k = t*(g a k*g b k) := ht k
  have compare : (h a j*h b j)*(g a 0*g b 0) = (h a 0*h b 0)*(g a j*g b j) := by
    rw [eq j,eq 0]
    ring
  change (h a j/g a j/(h a 0/g a 0)) * (h b j/g b j/(h b 0/g b 0)) = 1
  field_simp [gn,hn]
  linear_combination compare

/-- The projective kernel on the unrestricted nonzero torus consists of a
common scalar and a product of row and column signs. -/
theorem labelled_sign_fibre (g h : Grid F) (gn : ∀ i j, g i j ≠ 0)
    (hn : ∀ i j, h i j ≠ 0)
    (match' : ∀ l : Line, ∃ t : F, ∀ j, packet h l j=t*packet g l j) :
    ∃ t : F, t ≠ 0 ∧ ∃ η ε : I → F, (∀ i, (η i)^2=1) ∧ (∀ j, (ε j)^2=1) ∧
      ∀ i j, h i j=t*η i*ε j*g i j := by
  let t := h 0 0/g 0 0
  let η (i : I) := (h i 0/g i 0)/t
  let ε (j : I) := (h 0 j/g 0 j)/t
  have nt : t ≠ 0 := div_ne_zero (hn 0 0) (gn 0 0)
  have he (j : I) := ratios_in_column g h gn hn (fun r => match' (.inl r)) j
  have ht (i : I) := ratios_in_column (tr g) (tr h) (fun i j => gn j i)
    (fun i j => hn j i) (fun c => match' (.inr c)) i 0
  refine ⟨t,nt,η,ε,fun i => ht i |>.2,fun j => (he j 0).2,?_⟩
  intro i j
  have e : (h i j/g i j)/(h i 0/g i 0) = ε j := (he j i).1
  have e₁ := (div_eq_iff (div_ne_zero (hn i 0) (gn i 0))).mp e
  have e₂ := (div_eq_iff (gn i j)).mp e₁
  have e₃ : h i 0/g i 0 = t*η i := by
    unfold η
    field_simp [nt]
  rw [e₂,e₃]
  ring

end Torus

section Signs
variable {F : Type*} [Field F] [CharZero F]

private def mask (a : Option I) (i : I) : F := if a = some i then -1 else 1

omit [CharZero F] in
private theorem mask_sq (a : Option I) (i : I) : (mask a i : F)^2=1 := by
  unfold mask
  split <;> norm_num

private theorem bool_majority : ∀ v : I → Bool, ∃ b : Bool, ∃ a : Option I,
    ∀ i, v i = if a = some i then !b else b := by decide

private theorem sign_as_mask {v : I → F} (h : ∀ i, (v i)^2=1) :
    ∃ s : F, s ≠ 0 ∧ ∃ a : Option I, ∀ i, v i=s*mask a i := by
  classical
  have cases' (i : I) : v i = 1 ∨ v i = -1 := by
    have e : (v i-1)*(v i+1)=0 := by linear_combination h i
    rcases mul_eq_zero.mp e with p | n
    · exact Or.inl (sub_eq_zero.mp p)
    · exact Or.inr (by linear_combination n)
  let code (i : I) := decide (v i = -1)
  have read (i : I) : v i = if code i then -1 else 1 := by
    unfold code
    rcases cases' i with e | e
    · rw [e]
      norm_num
    · simp [e]
  obtain ⟨b,a,ha⟩ := bool_majority code
  refine ⟨if b then -1 else 1,by cases b <;> norm_num,a,fun i => ?_⟩
  rw [read i,ha i]
  cases b <;> by_cases he : a = some i <;> simp [mask,he]

omit [CharZero F] in
private theorem mask_sum (a : Option I) :
    ∑ i, (mask a i : F) = if a = none then 3 else 1 := by
  cases a with
  | none => simp [mask]
  | some i => fin_cases i <;> simp (disch := decide) [Fin.sum_univ_three,mask]

omit [CharZero F] in
private theorem with_minority (v : I → F) (k : I) :
    ∑ j, v j*mask (some k) j = (∑ j, v j)-2*v k := by
  simp only [Fin.sum_univ_three]
  fin_cases k <;> simp (disch := decide) [mask] <;> ring

private theorem mask_has_plus : ∀ a : Option I, ∃ i : I, a ≠ some i := by decide

omit [CharZero F] in
private theorem action_sums {m : Grid F} {S T : F} {u v : Option I}
    (cols : ∀ j, ∑ i, m i j = S) (act : ∀ i, ∑ j, m i j*mask v j = T*mask u i) :
    S*(∑ j, mask v j) = T*(∑ i, mask u i) := by
  calc
    _ = ∑ j, (∑ i, m i j)*mask v j := by simp only [cols,Finset.mul_sum]
    _ = ∑ i, ∑ j, m i j*mask v j := by simp only [Finset.sum_mul]; exact Finset.sum_comm
    _ = _ := by simp only [act,Finset.mul_sum]

private theorem no_minority {m : Grid F} {S T : F} {u v : Option I}
    (nz : ∀ i j, m i j ≠ 0) (bal : Balanced m S)
    (act : ∀ i, ∑ j, m i j*mask v j = T*mask u i)
    (act' : ∀ j, ∑ i, m i j*mask u i = T*mask v j) : v=none := by
  cases v with
  | none => rfl
  | some k =>
    exfalso
    have e := action_sums bal.2 act
    have e' := action_sums (m:=tr m) bal.1 act'
    have same : S=T := by
      cases u with
      | none =>
        simp only [mask_sum,Option.some_ne_none,if_false,if_true,mul_one] at e e'
        linear_combination (e+e')/4
      | some i => simpa only [mask_sum,Option.some_ne_none,if_false,mul_one] using e
    obtain ⟨i,hi⟩ := mask_has_plus u
    have h := act i
    rw [with_minority,bal.1 i,show (mask u i : F)=1 by simp [mask,hi],mul_one] at h
    apply nz i k
    linear_combination (same-h)/2

private theorem masks_trivial {m : Grid F} {S T : F} {u v : Option I}
    (nz : ∀ i j, m i j ≠ 0) (bal : Balanced m S)
    (signbal : Balanced (fun i j => mask u i*mask v j*m i j) T) : u=none ∧ v=none := by
  have row (i : I) : ∑ j, m i j*mask v j = T*mask u i := by
    have e : mask u i*(∑ j, m i j*mask v j)=T := by
      rw [Finset.mul_sum]
      calc
        _ = ∑ j, mask u i*mask v j*m i j := by
          apply Finset.sum_congr rfl
          intro j _
          ring
        _ = T := signbal.1 i
    calc
      _ = mask u i*(mask u i*(∑ j, m i j*mask v j)) := by
        rw [← mul_assoc,← pow_two,mask_sq,one_mul]
      _ = _ := by rw [e,mul_comm]
  have col (j : I) : ∑ i, m i j*mask u i = T*mask v j := by
    have e : mask v j*(∑ i, m i j*mask u i)=T := by
      rw [Finset.mul_sum]
      calc
        _ = ∑ i, mask u i*mask v j*m i j := by
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = T := signbal.2 j
    calc
      _ = mask v j*(mask v j*(∑ i, m i j*mask u i)) := by
        rw [← mul_assoc,← pow_two,mask_sq,one_mul]
      _ = _ := by rw [e,mul_comm]
  exact ⟨no_minority (m:=tr m) (fun i j => nz j i) ⟨bal.2,bal.1⟩ col row,
    no_minority nz bal row col⟩

/-- Exact projective uniqueness with the six line slots and three coefficient
slots retained. The field need not be ordered, and the sums may be zero. -/
theorem labelled_projective_unique (g h : Grid F) {S T : F}
    (gn : ∀ i j, g i j ≠ 0) (hn : ∀ i j, h i j ≠ 0)
    (gb : Balanced (cubed g) S) (hb : Balanced (cubed h) T)
    (match' : ∀ l : Line, ∃ t : F, ∀ j, packet h l j=t*packet g l j) :
    ∃ a : F, a ≠ 0 ∧ ∀ i j, h i j=a*g i j := by
  obtain ⟨t,tn,η,ε,ηs,εs,e⟩ := labelled_sign_fibre g h gn hn match'
  obtain ⟨a,an,u,hu⟩ := sign_as_mask ηs
  obtain ⟨b,bn,v,hv⟩ := sign_as_mask εs
  let k := t*a*b
  have kn : k ≠ 0 := mul_ne_zero (mul_ne_zero tn an) bn
  have eq (i j : I) : h i j=k*mask u i*mask v j*g i j := by
    rw [e i j,hu i,hv j]
    unfold k
    ring
  have hcube (c : Option I) (i : I) : (mask c i : F)^3=mask c i := by
    rw [pow_succ,mask_sq,one_mul]
  have cell (i j : I) : (h i j)^3=k^3*(mask u i*mask v j*cubed g i j) := by
    rw [eq i j]
    simp only [mul_pow,hcube,cubed]
    ring
  have signbal : Balanced (fun i j => mask u i*mask v j*cubed g i j) (T/k^3) := by
    constructor
    · intro i
      apply (eq_div_iff (pow_ne_zero 3 kn)).mpr
      have e := hb.1 i
      simp only [cubed,cell,← Finset.mul_sum] at e
      rw [mul_comm]
      exact e
    · intro j
      apply (eq_div_iff (pow_ne_zero 3 kn)).mpr
      have e := hb.2 j
      simp only [cubed,cell,← Finset.mul_sum] at e
      rw [mul_comm]
      exact e
  obtain ⟨rfl,rfl⟩ := masks_trivial (fun i j => pow_ne_zero 3 (gn i j)) gb signbal
  exact ⟨k,kn,fun i j => by simpa [mask] using eq i j⟩

theorem normalized_lines_reconstruct (g h : Grid F) {S T : F}
    (gn : ∀ i j, g i j ≠ 0) (hn : ∀ i j, h i j ≠ 0)
    (gb : Balanced (cubed g) S) (hb : Balanced (cubed h) T)
    (e : normalizedLines g=normalizedLines h) : projectiveRoots g=projectiveRoots h := by
  have align (l : Line) : ∃ t : F, ∀ j, packet h l j=t*packet g l j := by
    refine ⟨packet h l 0/packet g l 0,fun j => ?_⟩
    have e₀ := (div_eq_div_iff (packet_ne gn l 0) (packet_ne hn l 0)).mp
      (congrFun (congrFun e l) j)
    field_simp [packet_ne gn l 0]
    linear_combination -e₀
  obtain ⟨a,an,eq⟩ := labelled_projective_unique g h gn hn gb hb align
  funext i j
  unfold projectiveRoots
  rw [eq i j,eq 0 0,mul_div_mul_left _ _ an]

end Signs


section Labels

open WholeSquareHeronTransversalIsogeny (cross even_opposites odd_opposites)

private def offProduct {F : Type*} [Mul F] (g : Grid F) (π : I → I) (j : I) :=
  cross g (first j) (π (second j)) * cross g (second j) (π (first j))

def evenCoords (t : I) : Equiv.Perm I where
  toFun j := t+j+1
  invFun j := j-t-1
  left_inv j := by fin_cases t <;> fin_cases j <;> rfl
  right_inv j := by fin_cases t <;> fin_cases j <;> rfl

def oddCoords (t : I) : Equiv.Perm I where
  toFun j := t-j-1
  invFun j := t-j-1
  left_inv j := by fin_cases t <;> fin_cases j <;> rfl
  right_inv j := by fin_cases t <;> fin_cases j <;> rfl

theorem even_line_labels {F : Type*} [CommMonoid F] (g : Grid F) (t j : I) :
    offProduct g (fun i => i+t) j = packet g (.inl (third t)) (evenCoords t j) := by
  unfold offProduct
  rw [even_opposites]
  fin_cases t <;> fin_cases j <;> first | rfl | exact mul_comm _ _

theorem odd_line_labels {F : Type*} [CommMonoid F] (g : Grid F) (t j : I) :
    offProduct g (fun i => t-i) j = packet g (.inr (third t)) (oddCoords t j) := by
  unfold offProduct
  rw [odd_opposites]
  fin_cases t <;> fin_cases j <;> first | rfl | exact mul_comm _ _

private theorem complementary_pair : ∀ (ρ : Equiv.Perm I) (r : I),
    let s := third (ρ (third r))
    (ρ (first r) = first s ∧ ρ (second r) = second s) ∨
      (ρ (first r) = second s ∧ ρ (second r) = first s) := by decide

private theorem pair_reindex {F : Type*} [CommMonoid F] (g : Grid F)
    (ρ σ : Equiv.Perm I) (r j : I) :
    pair (fun i k => g (ρ i) (σ k)) r j = pair g (third (ρ (third r))) (σ j) := by
  obtain ⟨e,f⟩ | ⟨e,f⟩ := complementary_pair ρ r
  · simp only [pair,e,f]
  · simp only [pair,e,f,mul_comm]

/-- Row and column permutations move the omitted-line slots and permute the
three coefficient slots on the other axis. Transposition swaps the two lists. -/
theorem packet_reindex {F : Type*} [CommMonoid F] (g : Grid F)
    (ρ σ : Equiv.Perm I) (r j : I) :
    packet (fun i k => g (ρ i) (σ k)) (.inl r) j =
      packet g (.inl (third (ρ (third r)))) (σ j) ∧
    packet (fun i k => g (ρ i) (σ k)) (.inr r) j =
      packet g (.inr (third (σ (third r)))) (ρ j) :=
  ⟨pair_reindex g ρ σ r j, pair_reindex (tr g) σ ρ r j⟩

theorem packet_transpose {F : Type*} [Mul F] (g : Grid F) (r j : I) :
    packet (tr g) (.inl r) j = packet g (.inr r) j ∧
    packet (tr g) (.inr r) j = packet g (.inl r) j :=
  ⟨rfl,rfl⟩

end Labels

section Count
variable {F : Type*} [Field F] [CharZero F]

/-- For each fixed alignment of the labelled lines there is at most one
projective source. A finite list of alignments thus bounds the source fibre. -/
theorem fibre_card_of_alignments {A : Type*} [Fintype A]
    (sources : Finset (Grid F)) (read : A → Line → I → F)
    (good : ∀ g ∈ sources, g 0 0 = 1 ∧ (∀ i j, g i j ≠ 0) ∧ ∃ S, Balanced (cubed g) S)
    (cover : ∀ g ∈ sources, ∃ a : A, ∀ l : Line, ∃ t : F, t ≠ 0 ∧
      ∀ j, packet g l j=t*read a l j) : sources.card ≤ Fintype.card A := by
  classical
  let pick (g : ↥sources) := Classical.choose (cover g g.property)
  have pick_spec (g : ↥sources) (l : Line) : ∃ t : F, t ≠ 0 ∧
      ∀ j, packet g l j=t*read (pick g) l j :=
    Classical.choose_spec (cover g g.property) l
  have inj : Function.Injective pick := by
    intro g h e
    obtain ⟨gaugeG,gn,S,gb⟩ := good g.val g.property
    obtain ⟨gaugeH,hn,T,hb⟩ := good h.val h.property
    have eq (l : Line) : ∃ t : F, ∀ j, packet h l j=t*packet g l j := by
      obtain ⟨a,an,ga⟩ := pick_spec g l
      obtain ⟨b,_,hb⟩ := pick_spec h l
      refine ⟨b/a,fun j => ?_⟩
      rw [ga j,hb j,e]
      field_simp [an]
    obtain ⟨k,_,he⟩ := labelled_projective_unique g.val h.val gn hn gb hb eq
    have o : 1 = k := by simpa only [gaugeG,gaugeH,mul_one] using he 0 0
    apply Subtype.ext
    funext i j
    simpa only [← o,one_mul] using (he i j).symm
  have h := Fintype.card_le_of_injective pick inj
  simpa only [Fintype.card_coe] using h

/-- If the six line slots are retained and only their coefficient order
is forgotten, the six independent S₃ actions bound the projective fibre. -/
theorem unordered_coefficients_card_le (sources : Finset (Grid F))
    (data : Line → I → F)
    (good : ∀ g ∈ sources, g 0 0 = 1 ∧ (∀ i j, g i j ≠ 0) ∧ ∃ S, Balanced (cubed g) S)
    (cover : ∀ g ∈ sources, ∃ σ : Line → Equiv.Perm I,
      ∀ l : Line, ∃ t : F, t ≠ 0 ∧ ∀ j, packet g l j=t*data l (σ l j)) :
    sources.card ≤ 6^6 := by
  have h := fibre_card_of_alignments sources
    (fun (σ : Line → Equiv.Perm I) l j => data l (σ l j)) good cover
  norm_num [Fintype.card_fun,Fintype.card_perm,Fintype.card_fin,Fintype.card_sum] at h ⊢
  exact h

end Count

section Latin
variable {F : Type*} [Field F]

def latin (a : I → F) : Grid F := fun i j => a (i+j)

private def shift (j : I) : Equiv.Perm I where
  toFun i := i+j
  invFun i := i-j
  left_inv i := by fin_cases j <;> fin_cases i <;> rfl
  right_inv i := by fin_cases j <;> fin_cases i <;> rfl

theorem latin_balanced (a : I → F) : Balanced (cubed (latin a)) (∑ i, (a i)^3) := by
  constructor
  · intro j
    simpa [cubed,latin,shift,add_comm j] using Equiv.sum_comp (shift j) (fun i => (a i)^3)
  · intro j
    exact Equiv.sum_comp (shift j) (fun i => (a i)^3)

private theorem latin_pair (a : I → F) (r j : I) :
    pair (latin a) r j * a (third r+j) = ∏ i, a i := by
  rw [← Equiv.prod_comp (shift j) a, Fin.prod_univ_three]
  change a (first r+j)*a (second r+j)*a (third r+j) = a (0+j)*a (1+j)*a (2+j)
  fin_cases r
  · rfl
  · change a (0+j)*a (2+j)*a (1+j) = _
    ac_rfl
  · change a (1+j)*a (2+j)*a (0+j) = _
    ac_rfl

theorem latin_values [DecidableEq F] (a : I → F) :
    ((Finset.univ : Finset (I × I)).image (fun z => cubed (latin a) z.1 z.2)) =
      (Finset.univ.image (fun i : I => (a i)^3)) := by
  ext x
  simp only [Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨⟨i,j⟩,e⟩
    exact ⟨i+j,e⟩
  · rintro ⟨i,e⟩
    exact ⟨(0,i),by simpa only [cubed,latin,zero_add] using e⟩

theorem latin_reciprocal_lines (a : I → F) (nz : ∀ i, a i ≠ 0) (l : Line) :
    ∃ σ : Equiv.Perm I, ∀ j,
      packet (latin (fun i => (a i)⁻¹)) l j = (∏ i, a i)⁻¹ * a (σ j) := by
  have read (r : I) (j : I) :
      pair (latin (fun i => (a i)⁻¹)) r j = (∏ i, a i)⁻¹ * a (shift (third r) j) := by
    have e := latin_pair (fun i => (a i)⁻¹) r j
    rw [Finset.prod_inv_distrib] at e
    change pair (latin (fun i => (a i)⁻¹)) r j * (a (third r+j))⁻¹ = _ at e
    apply (eq_mul_inv_iff_mul_eq₀ (inv_ne_zero (nz _))).mpr at e
    simpa [shift,add_comm (third r)] using e
  cases l with
  | inl r => exact ⟨shift (third r),read r⟩
  | inr r =>
    have e : tr (latin (fun i => (a i)⁻¹)) = latin (fun i => (a i)⁻¹) := by
      funext i j
      simp only [tr,latin,add_comm]
    exact ⟨shift (third r), fun j => by simpa only [packet,e] using read r j⟩

end Latin


/-- The nonzero repeated-axis boundary realizes a line of three different
positive coefficients with exactly three cell values and one unordered shape. -/
theorem latin_three_values_one_shape (a : I → ℚ) (pos : ∀ i, 0 < a i)
    (inj : Function.Injective a) :
    let g := latin (fun i => (a i)⁻¹)
    (((Finset.univ : Finset (I × I)).image (fun z => cubed g z.1 z.2)).card = 3) ∧
      ∀ l, WholeSquareHeronSixShapes.shape (packet g l) = WholeSquareHeronSixShapes.shape a := by
  dsimp only
  constructor
  · have hin : Function.Injective (fun i : I => ((a i)⁻¹)^3) :=
      (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).injective.comp (inv_injective.comp inj)
    rw [latin_values, Finset.card_image_of_injective _ hin,Finset.card_univ,Fintype.card_fin]
  · intro l
    have pp (j : I) : 0 < packet (latin (fun i => (a i)⁻¹)) l j := by
      cases l <;> exact mul_pos (inv_pos.mpr (pos _)) (inv_pos.mpr (pos _))
    obtain ⟨σ,e⟩ := latin_reciprocal_lines a (fun i => (pos i).ne') l
    exact (WholeSquareHeronSixShapes.shape_eq_iff _ _ pp pos).mpr
      ⟨(∏ i,a i)⁻¹, inv_pos.mpr (Finset.prod_pos (fun i _ => pos i)), σ, e⟩

section Binary
private def binaryCode (i j : I) : Fin 4 :=
  if i=2 then (if j=2 then 3 else 1) else (if j=2 then 2 else 0)

private def binaryPair (π : Equiv.Perm I) (j : I) : Fin 4 × Fin 4 :=
  (binaryCode (first j) (π (second j)), binaryCode (second j) (π (first j)))

private def binaryPattern (middle : Bool) : I → Fin 4 × Fin 4 :=
  if middle then ![(0,0),(1,2),(1,2)] else ![(0,1),(0,2),(0,3)]

private theorem binary_labels (middle : Bool) (π : Equiv.Perm I)
    (h : middle = decide (π 2=2)) :
    ∃ σ : Equiv.Perm I, ∀ j, binaryPair π j = binaryPattern middle (σ j) ∨
      binaryPair π j = (binaryPattern middle (σ j)).swap :=
  (by decide : ∀ (b : Bool) (π : Equiv.Perm I), b = decide (π 2=2) →
    ∃ σ : Equiv.Perm I, ∀ j, binaryPair π j = binaryPattern b (σ j) ∨
      binaryPair π j = (binaryPattern b (σ j)).swap) middle π h

def additivePacket (m : Grid ℚ) (π : Equiv.Perm I) (j : I) :=
  m (first j) (π (second j)) * m (second j) (π (first j))

/-- The binary-by-binary boundary has the two claimed types under every
line and coefficient relabelling. The two repeated products can coincide
with the remaining coefficient. -/
theorem binary_profiles (x r s : ℚ) (π : Equiv.Perm I) :
    let m : Grid ℚ := fun i j => x+(if i=2 then r else 0)+(if j=2 then s else 0)
    let p : I → ℚ := if π 2=2 then ![x^2,(x+r)*(x+s),(x+r)*(x+s)] else
      ![x*(x+r),x*(x+s),x*(x+r+s)]
    ∃ σ : Equiv.Perm I, ∀ j, additivePacket m π j = p (σ j) := by
  let values : Fin 4 → ℚ := ![x,x+r,x+s,x+r+s]
  let read (p : Fin 4 × Fin 4) := values p.1*values p.2
  have cell (i j : I) :
      x+(if i=2 then r else 0)+(if j=2 then s else 0) = values (binaryCode i j) := by
    by_cases hi : i=2 <;> by_cases hj : j=2 <;> simp [values,binaryCode,hi,hj]
  have target (b : Bool) (j : I) :
      read (binaryPattern b j) = (if b then ![x^2,(x+r)*(x+s),(x+r)*(x+s)] else
        ![x*(x+r),x*(x+s),x*(x+r+s)]) j := by
    cases b <;> fin_cases j <;> simp [read,binaryPattern,values,pow_two]
  obtain ⟨σ,hσ⟩ := binary_labels (decide (π 2=2)) π rfl
  refine ⟨σ,fun j => ?_⟩
  dsimp only [additivePacket]
  rw [cell,cell]
  change read (binaryPair π j) = _
  rcases hσ j with e | e
  · rw [e,target]
    simp
  · rw [e,show ∀ p : Fin 4 × Fin 4, read p.swap = read p from fun p => mul_comm _ _,target]
    simp

theorem binary_packet_scalene_iff {x r s : ℚ} (xn : x ≠ 0) (rn : r ≠ 0)
    (sn : s ≠ 0) (rs : r ≠ s) (π : Equiv.Perm I) :
    Function.Injective (additivePacket
      (fun i j => x+(if i=2 then r else 0)+(if j=2 then s else 0)) π) ↔ π 2 ≠ 2 := by
  obtain ⟨σ,eq⟩ := binary_profiles x r s π
  by_cases mid : π 2 = 2
  · simp only [if_pos mid] at eq
    refine ⟨?_, fun bad => (bad mid).elim⟩
    intro injective _
    have e₁ := eq (σ.symm 1)
    have e₂ := eq (σ.symm 2)
    simp only [Equiv.apply_symm_apply] at e₁ e₂
    have same := injective (e₁.trans e₂.symm)
    exact (by decide : (1 : I) ≠ 2) (σ.symm.injective same)
  · simp only [if_neg mid] at eq
    refine ⟨fun _ => mid, fun _ => ?_⟩
    have er : x*(x+r) ≠ x*(x+s) := fun h => rs (by linarith only [mul_left_cancel₀ xn h])
    have es : x*(x+r) ≠ x*(x+r+s) := fun h => sn (by linarith only [mul_left_cancel₀ xn h])
    have et : x*(x+s) ≠ x*(x+r+s) := fun h => rn (by linarith only [mul_left_cancel₀ xn h])
    have pinj : Function.Injective (![x*(x+r),x*(x+s),x*(x+r+s)] : I → ℚ) := by
      intro i j e
      fin_cases i <;> fin_cases j
      all_goals first
        | rfl
        | exact (er e).elim
        | exact (er e.symm).elim
        | exact (es e).elim
        | exact (es e.symm).elim
        | exact (et e).elim
        | exact (et e.symm).elim
    intro i j e
    exact σ.injective (pinj ((eq i).symm.trans (e.trans (eq j))))

private theorem progression_eq {a b c : ℚ} (bp : 0 < b) (e : a^3+c^3=2*b^3) :
    a=b ∧ b=c :=
  (CubeProgressions.rational_cube_progression.mp e).resolve_right (fun k => bp.ne' k.1)

/-- Two genuine binary shifts of positive rational cube values give four
different values. A collision of the two opposite cells would give an AP. -/
theorem binary_positive_cubes_four_values {a b c d : ℚ}
    (ap : 0 < a) (bp : 0 < b) (ab : a^3 ≠ b^3) (ac : a^3 ≠ c^3)
    (balance : a^3+d^3=b^3+c^3) : Function.Injective (![a^3,b^3,c^3,d^3] : Fin 4 → ℚ) := by
  have ad : a^3 ≠ d^3 := by
    intro e
    have h := progression_eq (a:=b) (c:=c) ap (by linarith only [balance,e])
    exact ab (congrArg (fun x : ℚ => x^3) h.1.symm)
  have bc : b^3 ≠ c^3 := by
    intro e
    have h := progression_eq (a:=a) (c:=d) bp (by linarith only [balance,e])
    exact ab (congrArg (fun x : ℚ => x^3) h.1)
  have bd : b^3 ≠ d^3 := fun e => ac (by linarith only [balance,e])
  have cd : c^3 ≠ d^3 := fun e => ab (by linarith only [balance,e])
  intro i j e
  fin_cases i <;> fin_cases j
  all_goals first
    | rfl
    | exact (ab e).elim
    | exact (ab e.symm).elim
    | exact (ac e).elim
    | exact (ac e.symm).elim
    | exact (ad e).elim
    | exact (ad e.symm).elim
    | exact (bc e).elim
    | exact (bc e.symm).elim
    | exact (bd e).elim
    | exact (bd e.symm).elim
    | exact (cd e).elim
    | exact (cd e.symm).elim

end Binary

#print axioms labelled_sign_fibre
#print axioms labelled_projective_unique
#print axioms normalized_lines_reconstruct
#print axioms even_line_labels
#print axioms odd_line_labels
#print axioms packet_reindex
#print axioms packet_transpose
#print axioms unordered_coefficients_card_le
#print axioms latin_balanced
#print axioms latin_values
#print axioms latin_reciprocal_lines
#print axioms latin_three_values_one_shape
#print axioms binary_profiles
#print axioms binary_packet_scalene_iff
#print axioms binary_positive_cubes_four_values

end OMA.SemiMagicCubes.WholeSquareHeronEtaleReconstruction
