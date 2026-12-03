import WholeSquareCommonTwistCM
import WholeSquareMatchedAxisBridge

/-! Derive the moving packet from four signed fibre sums on each rectangle. -/
namespace OMA.SemiMagicCubes.WholeSquareCommonTwistIncidence

open WholeSquareMatchedAxisOrbits
open WholeSquareMatchedAxisBridge
open WholeSquareCommonTwistCM (four_balance)

def bit (a : Bool) : ℕ := if a then 1 else 0
def edge (h : Bool) (j l x : Fin 3) : ℤ :=
  (if x=label h j then 1 else 0)-(if x=label h l then 1 else 0)
def term (a h : Bool) (j l x : Fin 3) : ℤ := if a then edge h j l x else 0

theorem label_inj (h : Bool) : Function.Injective (label h) := by
  revert h; decide +kernel

theorem edge_ne (h : Bool) {j l : Fin 3} (ne : j≠l) : ∃ x, edge h j l x≠0 := by
  exact ⟨label h j,by simp [edge,(label_inj h).ne ne]⟩

theorem balance_of_fibre {M : ℤ} (pos : 0<M) (d err : Fin 4 → ℤ)
    (tiny : ∀ i, 4*|err i|≤M) (one : ∃ i, err i=0)
    (identity : ∑ i, (M*d i+err i)=0) : ∑ i, d i=0 := by
  rw [Finset.sum_add_distrib,← Finset.mul_sum] at identity
  obtain ⟨i,hi⟩ := one
  rw [Fin.sum_univ_four] at identity ⊢
  simp only [Fin.sum_univ_four] at identity
  fin_cases i
  · change err 0=0 at hi
    exact four_balance pos (tiny 1) (tiny 2) (tiny 3) (by linarith only [identity,hi])
  · change err 1=0 at hi
    exact four_balance pos (tiny 0) (tiny 2) (tiny 3) (by linarith only [identity,hi])
  · change err 2=0 at hi
    exact four_balance pos (tiny 0) (tiny 1) (tiny 3) (by linarith only [identity,hi])
  · change err 3=0 at hi
    exact four_balance pos (tiny 0) (tiny 1) (tiny 2) (by linarith only [identity,hi])

/-- Rows and columns have the same directed pair of flexes on each rectangle. -/
def rectangleEdges (r c hr hc : Fin 3 → Bool) := ∀ i k j l, i≠k → j≠l → ∀ x,
  term (r i) (hr i) j l x-term (r k) (hr k) j l x =
  term (c j) (hc j) i k x-term (c l) (hc l) i k x

private theorem not_single {a b c d : Bool} (p q u v : Fin 3 → ℤ)
    (hp : ∃ x, p x≠0) (hq : ∃ x, q x≠0) (hu : ∃ x, u x≠0) (hv : ∃ x, v x≠0)
    (id : ∀ x, (if a then p x else 0)-(if b then q x else 0)=
      (if c then u x else 0)-(if d then v x else 0)) :
    bit a+bit b+bit c+bit d≠1 := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [bit]
  obtain ⟨x,hx⟩ := hu
  exact hx (id x).symm

private theorem mask_count : ∀ r c : Fin 3 → Bool,
    (∀ i k j l, i≠k → j≠l → bit (r i)+bit (r k)+bit (c j)+bit (c l)≠1) → balanced r c := by
  intro r c
  have t : ∀ a b d e f g : Bool, let r : Fin 3 → Bool := ![a,b,d]; let c : Fin 3 → Bool := ![e,f,g];
    (∀ i k j l, i≠k → j≠l → bit (r i)+bit (r k)+bit (c j)+bit (c l)≠1) → balanced r c := by
    unfold balanced
    decide +kernel
  have eta (v : Fin 3 → Bool) : ![v 0,v 1,v 2]=v := by funext i; fin_cases i <;> rfl
  simpa only [eta] using t (r 0) (r 1) (r 2) (c 0) (c 1) (c 2)

theorem rectangle_balanced {r c hr hc : Fin 3 → Bool} (rect : rectangleEdges r c hr hc) :
    balanced r c := by
  apply mask_count
  intro i k j l ik jl
  exact not_single _ _ _ _ (edge_ne (hr i) jl) (edge_ne (hr k) jl)
    (edge_ne (hc j) ik) (edge_ne (hc l) ik) (rect i k j l ik jl)

theorem rectangle_label {r c hr hc : Fin 3 → Bool} (rect : rectangleEdges r c hr hc)
    {i k j l : Fin 3} (ri : r i=true) (rk : r k=false) (cj : c j=true) (cl : c l=false) :
    label (hr i) l=label (hc j) k := by
  have ik : i≠k := fun eq => by simp_all
  have jl : j≠l := fun eq => by simp_all
  apply (oriented_edge ((label_inj (hr i)).ne jl) ((label_inj (hc j)).ne ik) ?_).2
  intro x
  simpa [term,edge,ri,rk,cj,cl] using rect i k j l ik jl x

theorem positive_anharmonic {v t : ℚ} (vp : 0<v) (vo : v<1) (tp : 0<t) (to1 : t<1)
    (action : v=t ∨ v=1-t ∨ v*t=1 ∨ v*(1-t)=1 ∨ v*(t-1)=t ∨ v*t=t-1) :
    v=t ∨ v=1-t := by
  rcases action with h|h|h|h|h|h
  · exact Or.inl h
  · exact Or.inr h
  · have lt := mul_lt_of_lt_one_left tp vo
    linarith
  · have lt := mul_lt_of_lt_one_left (sub_pos.mpr to1) vo
    linarith
  · have lt := mul_neg_of_pos_of_neg vp (sub_neg.mpr to1)
    linarith
  · have gt := mul_pos vp tp
    linarith

theorem sorted_orbit {R : Fin 3 → ℚ} (ord : StrictAnti R) {T : ℚ} (high : 1≤2*T)
    (r h : Fin 3 → Bool) (read : ∀ i, r i=true → R i=if h i then T else 1-T) :
    sortedBits r h := by
  intro i j ij ri rj
  have lt := ord ij
  rw [read i ri,read j rj] at lt
  cases a : h i <;> cases b : h j <;> simp [a,b] at lt ⊢; linarith

private theorem nonempty_count : ∀ r c : Fin 3 → Bool, ((∃ i, r i=true) ∨ ∃ j,c j=true) →
    0 < (if r 0 then 1 else 0)+(if r 1 then 1 else 0)+(if r 2 then 1 else 0)+
        ((if c 0 then 1 else 0)+(if c 1 then 1 else 0)+(if c 2 then 1 else 0)) := by
  intro r c h
  rcases h with ⟨i,hi⟩|⟨j,hj⟩
  · fin_cases i
    · change r 0=true at hi; rw [hi]; simp
    · change r 1=true at hi; rw [hi]; simp
    · change r 2=true at hi; rw [hi]; simp
  · fin_cases j
    · change c 0=true at hj; rw [hj]; simp
    · change c 1=true at hj; rw [hj]; simp
    · change c 2=true at hj; rw [hj]; simp

theorem edges_force_moving {R C : Fin 3 → ℚ} (dr : StrictAnti R) (dc : StrictAnti C)
    (T : ℚ) (hi : 1≤2*T) (r c hr hc : Fin 3 → Bool)
    (nonempty : (∃ i, r i=true) ∨ ∃ j, c j=true)
    (rows : ∀ i, r i=true → R i=if hr i then T else 1-T)
    (cols : ∀ i, c i=true → C i=if hc i then T else 1-T)
    (rect : rectangleEdges r c hr hc) : moving R C :=
  ⟨T,r,c,hr,hc,nonempty_count r c nonempty,rectangle_balanced rect,sorted_orbit dr hi _ _ rows,
   sorted_orbit dc hi _ _ cols,rows,cols,fun _ _ _ _ => rectangle_label rect⟩

theorem zero_direction {a b c d : ℚ}
    (ord : WholeSquareRectangleTorus.Ordered (a^3) (b^3) (c^3) (d^3))
    (det : WholeSquareRectangleTorus.determinant (a^3) (b^3) (c^3) (d^3))
    (T : ℚ) (hi : 1≤2*T) (r s hr hs : Fin 3 → Bool)
    (rows : ∀ i, r i=true → profileRead (a^3) (b^3) (c^3) (d^3) i=if hr i then T else 1-T)
    (cols : ∀ i, s i=true → profileRead (a^3) (c^3) (b^3) (d^3) i=if hs i then T else 1-T)
    (rect : rectangleEdges r s hr hs) : (∀ i, r i=false) ∧ (∀ j, s j=false) := by
  have anti (A B C D : ℚ) (o : WholeSquareRectangleTorus.Ordered A B C D)
      (e : WholeSquareRectangleTorus.determinant A B C D) : StrictAnti (profileRead A B C D) := by
    obtain ⟨_,_,p,q,_⟩ := profile_relations o e
    intro i j ij; fin_cases i <;> fin_cases j <;> first | exact p | exact q | exact q.trans p | norm_num at ij
  have o' : WholeSquareRectangleTorus.Ordered (a^3) (c^3) (b^3) (d^3) :=
    ⟨ord.1,ord.2.2.1,ord.2.1,ord.2.2.2.2.1,ord.2.2.2.1,ord.2.2.2.2.2⟩
  have e' : WholeSquareRectangleTorus.determinant (a^3) (c^3) (b^3) (d^3) := by
    simpa only [WholeSquareRectangleTorus.determinant,mul_comm (1-b^3) (1-c^3)] using det
  by_contra! h
  apply profile_excludes ord det
  apply edges_force_moving (anti _ _ _ _ ord det) (anti _ _ _ _ o' e') T hi r s hr hs _ rows cols rect
  by_cases h' : ∃ i,r i=true
  · exact Or.inl h'
  · right
    push Not at h'
    simpa using h (fun i => by simpa using h' i)

#print axioms positive_anharmonic
#print axioms label_inj
#print axioms edge_ne
#print axioms balance_of_fibre
#print axioms rectangle_balanced
#print axioms rectangle_label
#print axioms sorted_orbit
#print axioms edges_force_moving
#print axioms zero_direction
end OMA.SemiMagicCubes.WholeSquareCommonTwistIncidence
