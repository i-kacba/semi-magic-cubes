import WholeSquareAffineAxialCutoff
import WholeSquareMatchedAxisOrbits
import NonunitGapDeterminant

/-! Common cubic support of the two matched axial twists. -/
namespace OMA.SemiMagicCubes.WholeSquareMatchedCommonSupport

open ResearchClaims WholeSquarePrimitiveFiniteness
open WholeSquareMixedMinor (minor m minor_pos_int)
open WholeSquareMixedHeight (outer)
open scoped BigOperators

def axisProduct (f : Fin 3 → ℤ) : ℤ :=
  (f 1^3-f 0^3)*(f 2^3-f 1^3)*(f 2^3-f 0^3)

def horizontal (g : Grid ℤ) : ℤ := axisProduct (g 0)
def vertical (g : Grid ℤ) : ℤ := axisProduct (fun i => g i 0)

def commonDigit (g : Grid ℤ) (p : ℕ) : Prop :=
  padicValInt p (horizontal g) % 3 ≠ 0 ∧
  padicValInt p (vertical g) % 3 = padicValInt p (horizontal g) % 3

private theorem product_digit_dvd {p : ℕ} {a : ℤ} (h : padicValInt p a % 3 ≠ 0) :
    (p:ℤ) ∣ a := by
  by_contra q
  exact h (by rw [padicValInt.eq_zero_of_not_dvd q])

private theorem pair_of_product {p : ℕ} (hp : p.Prime) {f : Fin 3 → ℤ}
    (h : (p:ℤ) ∣ axisProduct f) :
    ∃ j l : Fin 3, j < l ∧ (p:ℤ) ∣ f l^3-f j^3 := by
  let pr := Nat.prime_iff_prime_int.mp hp
  rcases pr.dvd_mul.mp h with e | e
  · rcases pr.dvd_mul.mp e with d | d
    · exact ⟨0,1,by decide,d⟩
    · exact ⟨1,2,by decide,d⟩
  · exact ⟨0,2,by decide,e⟩

private theorem across {g : Grid ℤ} (hg : SortedRootGrid g) (i k j l : Fin 3) :
    g k l^3-g k j^3=g i l^3-g i j^3 ∧
    g k l^3-g i l^3=g k j^3-g i j^3 := by
  constructor <;> linarith only [AxialSearch.rectangle hg i k j l]

private theorem cast_cube_agrees {p : ℕ} {x y : ℤ} (h : (p:ℤ) ∣ y^3-x^3) :
    (y:ZMod p)^3=(x:ZMod p)^3 := by
  simpa only [Int.cast_pow] using ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mpr h).symm

private theorem equal_cube_four {F : Type*} [Field F] {a b c d : F}
    (ab : b^3=a^3) (ac : c^3=a^3) (ad : d^3=a^3) :
    b=a ∨ c=a ∨ d=a ∨ c=b ∨ d=b ∨ d=c := by
  by_contra! h
  obtain ⟨hb,hc,hd,hcb,hdb,hdc⟩ := h
  have quad {x : F} (hx : x^3=a^3) (ne : x≠a) : x^2+x*a+a^2=0 := by
    refine (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr ne)
    linear_combination hx
  have diff {x y : F} (qx : x^2+x*a+a^2=0) (qy : y^2+y*a+a^2=0)
      (ne : x≠y) : x+y+a=0 := by
    refine (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr ne)
    linear_combination qx-qy
  have qd := diff (quad ad hd) (quad ab hb) hdb
  have qc := diff (quad ac hc) (quad ab hb) hcb
  exact hdc (by linear_combination qd-qc)

/-- Common support forces an actual root collision in the intersection
of two colliding cube-gap pairs, even at split primes and nonunit cells. -/
theorem common_root_collision {g : Grid ℤ} (hg : SortedRootGrid g) {p : ℕ}
    (hp : p.Prime) (dh : (p:ℤ) ∣ horizontal g) (dv : (p:ℤ) ∣ vertical g) :
    ∃ i j k l : Fin 3, (i,j) ≠ (k,l) ∧ (p:ℤ) ∣ g i j-g k l := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨j,l,jl,h⟩ := pair_of_product hp dh
  obtain ⟨i,k,ik,v⟩ := pair_of_product hp dv
  have h₁ : (p:ℤ) ∣ g i l^3-g i j^3 := by rwa [(across hg 0 i j l).1]
  have v₁ : (p:ℤ) ∣ g k j^3-g i j^3 := by rwa [(across hg i k 0 j).2]
  have v₂ : (p:ℤ) ∣ g k l^3-g i l^3 := by rwa [(across hg i k j l).2]
  have ab := cast_cube_agrees h₁
  have ac := cast_cube_agrees v₁
  have ad := (cast_cube_agrees v₂).trans ab
  rcases equal_cube_four ab ac ad with e|e|e|e|e|e
  · exact ⟨i,l,i,j,fun q => jl.ne' (congrArg Prod.snd q),
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mp e.symm⟩
  · exact ⟨k,j,i,j,fun q => ik.ne' (congrArg Prod.fst q),
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mp e.symm⟩
  · exact ⟨k,l,i,j,fun q => ik.ne' (congrArg Prod.fst q),
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mp e.symm⟩
  · exact ⟨k,j,i,l,fun q => ik.ne' (congrArg Prod.fst q),
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mp e.symm⟩
  · exact ⟨k,l,i,l,fun q => ik.ne' (congrArg Prod.fst q),
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mp e.symm⟩
  · exact ⟨k,l,k,j,fun q => jl.ne' (congrArg Prod.snd q),
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mp e.symm⟩

private theorem endpoints {g : Grid ℤ} (hg : SortedRootGrid g) (i j : Fin 3) :
    g 0 0 ≤ g i j ∧ g i j ≤ g 2 2 :=
  ⟨((hg.2.2.2.1 0).monotone (Fin.zero_le i)).trans ((hg.2.2.1 i).monotone (Fin.zero_le j)),
   ((hg.2.2.1 i).monotone (show j≤2 by omega)).trans
      ((hg.2.2.2.1 2).monotone (show i≤2 by omega))⟩

private theorem affine {g h : Grid ℤ} {D N : ℤ} (hg : SortedRootGrid g) (dp : 0<D)
    (norm : ∀ i j, g i j=g 0 0+D*h i j) (hn : h 2 2=N) :
    (∀ i j, 0≤h i j ∧ h i j≤N) ∧ (∀ i j, D ∣ g i j-g 0 0) ∧
      g 2 2-g 0 0=D*N := by
  refine ⟨?_,fun i j => ⟨h i j,by rw [norm i j]; ring⟩,?_⟩
  · intro i j
    have e := endpoints hg i j
    rw [norm i j,norm 2 2,hn] at e
    exact ⟨nonneg_of_mul_nonneg_right (by linarith only [e.1]) dp,
      (mul_le_mul_iff_left₀ dp).mp (by linarith only [e.2])⟩
  · rw [norm 2 2,hn]; ring

/-- All common nonzero digits are supported at primes up to the normalized
width, including primes dividing the chosen common root step. -/
theorem prime_le_width {g h : Grid ℤ} (hg : g∈candidates) {D N : ℤ} (dp : 0<D)
    (norm : ∀ i j, g i j=g 0 0+D*h i j) (hn : h 2 2=N)
    {p : ℕ} (hp : p.Prime) (digit : commonDigit g p) : (p:ℤ)≤N := by
  obtain ⟨window,step,width⟩ := affine hg.1 dp norm hn
  by_cases pd : (p:ℤ) ∣ D
  · have half := WholeSquareAffineAxialCutoff.step_cube hg step
    rw [width] at half
    have small : 2*D^2<N := (mul_lt_mul_iff_left₀ dp).mp (by linear_combination half)
    have d := Int.le_of_dvd dp pd
    nlinarith only [small,d,show 1≤D by omega,mul_nonneg (show 0≤D-1 by omega) dp.le]
  · have dv : padicValInt p (vertical g)%3≠0 := digit.2 ▸ digit.1
    obtain ⟨i,j,k,l,ne,d⟩ := common_root_collision hg.1 hp
      (product_digit_dvd digit.1) (product_digit_dvd dv)
    have eq : g i j-g k l=D*(h i j-h k l) := by rw [norm i j,norm k l]; ring
    rw [eq] at d
    have dd := ((Nat.prime_iff_prime_int.mp hp).dvd_mul.mp d).resolve_left pd
    have neq : h i j≠h k l := by
      intro q
      have e : g i j=g k l := by rw [norm i j,norm k l,q]
      obtain ⟨a,b⟩ := hg.1.1 e
      exact ne (Prod.ext a b)
    rcases lt_or_gt_of_ne neq with earlier|later
    · have power := Int.le_of_dvd (sub_pos.mpr earlier)
        (show (p:ℤ) ∣ h k l-h i j by simpa only [neg_sub] using dvd_neg.mpr dd)
      linarith only [power,(window k l).2,(window i j).1]
    · have power := Int.le_of_dvd (sub_pos.mpr later) dd
      linarith only [power,(window i j).2,(window k l).1]

theorem common_product_factorial {g h : Grid ℤ} (hg : g∈candidates) {D N : ℤ} (dp : 0<D)
    (norm : ∀ i j, g i j=g 0 0+D*h i j) (hn : h 2 2=N) {S : Finset ℕ}
    (hp : ∀ p∈S, p.Prime) (digit : ∀ p∈S, commonDigit g p) :
    (∏ p∈S, (p:ℤ)) ∣ (Nat.factorial N.natAbs:ℤ) := by
  simpa only [pow_one] using DeterminantCredit.combine_primes (D := (Nat.factorial N.natAbs:ℤ))
    (S:=S) (fun _ => 1) hp (fun p ps => by
      rw [pow_one]
      have hN := prime_le_width hg dp norm hn (hp p ps) (digit p ps)
      exact_mod_cast Nat.dvd_factorial (hp p ps).pos (by omega : p≤N.natAbs))

private theorem inert_cancel {p : ℕ} [hp : Fact p.Prime] (hi : p%3=2) {a b : ℤ}
    (h : (p:ℤ) ∣ b^3-a^3) : (p:ℤ) ∣ b-a := by
  rw [show b^3-a^3=(b-a)*(b^2+b*a+a^2) by ring] at h
  rcases (Nat.prime_iff_prime_int.mp hp.out).dvd_mul.mp h with d|d
  · exact d
  · obtain ⟨u,v⟩ := NonunitGapDeterminant.inert_form_dvd hi d
    exact dvd_sub u v

private theorem minor_cast {p : ℕ} (g : Grid ℤ) :
    ((minor g:ℤ):ZMod p)=minor (fun i j => (g i j:ZMod p)) := by
  simp only [minor,m,Int.cast_add,Int.cast_sub,Int.cast_mul]

private theorem minor_of_equal_columns {R : Type} [CommRing R] (G : Grid R)
    {j l : Fin 3} (jl : j<l) (e : ∀ i, G i l=G i j) : minor G=0 := by
  have cases : ∀ j l : Fin 3, j < l → (j=0 ∧ l=1) ∨ (j=0 ∧ l=2) ∨ (j=1 ∧ l=2) := by decide
  rcases cases j l jl with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  all_goals
    simp only [minor,m,show (0:Fin 2).castSucc=0 from rfl,show (1:Fin 2).castSucc=1 from rfl,
      show (0:Fin 2).succ=1 from rfl,show (1:Fin 2).succ=2 from rfl,e] <;> ring

/-- Even one axial nonzero digit at an inert prime gives a minor divisor.
No unit assumption on the roots is needed. -/
theorem inert_minor {g : Grid ℤ} (hg : SortedRootGrid g) {p : ℕ} (hp : p.Prime)
    (hi : p%3=2) (d : (p:ℤ) ∣ horizontal g) : (p:ℤ) ∣ minor g := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨j,l,jl,h⟩ := pair_of_product hp d
  have root (i : Fin 3) : (p:ℤ) ∣ g i l-g i j :=
    inert_cancel hi (by rwa [(across hg 0 i j l).1])
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  rw [minor_cast]
  exact minor_of_equal_columns _ jl fun i =>
    ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mpr (root i)).symm

/-- The simultaneous inert product outside the root step uses the residual
mixed minor after all of the sixth-power step credit has been removed. -/
theorem inert_budget {g h : Grid ℤ} (hg : g∈candidates) {D N : ℤ} (dp : 0<D)
    (norm : ∀ i j, g i j=g 0 0+D*h i j) (hn : h 2 2=N)
    {S : Finset ℕ} (hp : ∀ p∈S, p.Prime) (hi : ∀ p∈S, p%3=2)
    (out : ∀ p∈S, ¬ (p:ℤ) ∣ D) (digit : ∀ p∈S, commonDigit g p) :
    let P := ∏ p∈S, (p:ℤ)
    D^6*P ∣ minor g ∧ 4*D^4*P<N^2 := by
  dsimp only
  let P := ∏ p∈S, (p:ℤ)
  obtain ⟨_,step,width⟩ := affine hg.1 dp norm hn
  have major : D^6 ∣ minor g := WholeSquareAffineMinorExact.grid_credit hg step
  obtain ⟨Q,hQ⟩ := major
  have credit : P ∣ Q := by
    simpa only [pow_one] using DeterminantCredit.combine_primes (D:=Q) (S:=S)
      (fun _ => 1) hp (fun p ps => by
        rw [pow_one]
        have e := inert_minor hg.1 (hp p ps) (hi p ps) (product_digit_dvd (digit p ps).1)
        rw [hQ] at e
        have pr := Nat.prime_iff_prime_int.mp (hp p ps)
        exact (pr.dvd_mul.mp e).resolve_left fun x => out p ps (pr.dvd_of_dvd_pow x))
  have all : D^6*P ∣ minor g := by rw [hQ]; exact mul_dvd_mul_left _ credit
  refine ⟨all,?_⟩
  have low := Int.le_of_dvd (minor_pos_int hg.1) all
  have lt : (0:Fin 3)<2 := by decide
  have sp : 0<outer g := mixed_difference_pos _ _ _ _ (hg.1.2.1 0 0)
    (hg.1.2.2.1 0 lt) (hg.1.2.2.2.1 0 lt)
    (by linarith only [AxialSearch.rectangle hg.1 0 2 0 2])
  have sw : outer g<g 2 2-g 0 0 := by
    dsimp [outer]
    linarith only [hg.1.2.2.1 2 lt,hg.1.2.2.2.1 2 lt]
  have strict := (WholeSquareWeightedSpan.minor_le hg.1).trans_lt
    (pow_lt_pow_left₀ sw sp.le (by decide : 2≠0))
  apply (mul_lt_mul_iff_left₀ (pow_pos dp 2)).mp
  rw [width] at strict
  change (4*D^4*P)*D^2<N^2*D^2
  calc
    _ = 4*(D^6*P) := by ring
    _ ≤ 4*minor g := by linarith only [low]
    _ < (D*N)^2 := strict
    _ = _ := by ring

#print axioms common_root_collision
#print axioms prime_le_width
#print axioms common_product_factorial
#print axioms inert_minor
#print axioms inert_budget

end OMA.SemiMagicCubes.WholeSquareMatchedCommonSupport
