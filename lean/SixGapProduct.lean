import CubeRectangle

/-! Divisibility of the product of the six axial cube gaps. -/
namespace OMA.SemiMagicCubes.SixGaps

abbrev Grid (R : Type) := Fin 3 → Fin 3 → R

def AdditiveCubes (g : Grid ℤ) : Prop :=
  ∀ i j, g i j^3 + g 0 0^3 = g i 0^3 + g 0 j^3

def transpose (g : Grid R) : Grid R := fun i j => g j i

def gap (g : Grid ℤ) (s : Fin 3) : ℤ :=
  g (indexPair s).2 0 ^ 3 - g (indexPair s).1 0 ^ 3

/-- One factor for each unordered row pair and each unordered column pair. -/
def gapProduct (g : Grid ℤ) : ℤ := (∏ s, gap g s) * ∏ s, gap (transpose g) s

def residues (m : ℕ) (g : Grid ℤ) : Grid (ZMod m) := fun i j => (g i j : ZMod m)^3

/-- Two zero cube residues on a common line force the prime cube into their difference. -/
def weight {m : ℕ} [NeZero m] (e : ℕ) (f : Grid (ZMod m)) (s : Fin 3) : ℕ :=
  if ∃ j, f (indexPair s).1 j = 0 ∧ f (indexPair s).2 j = 0 then 3
  else if f (indexPair s).1 0 = f (indexPair s).2 0 then e else 0

def total {m : ℕ} [NeZero m] (e : ℕ) (f : Grid (ZMod m)) :=
  (∑ s, weight e f s) + ∑ s, weight e (transpose f) s

theorem weight_dvd {m e : ℕ} [NeZero m] {p : ℤ} (hp : Prime p)
    (hpm : p ∣ (m:ℤ)) (hm : p^e = (m:ℤ)) {g : Grid ℤ} (hg : AdditiveCubes g) (s : Fin 3) :
    p^(weight e (residues m g) s) ∣ gap g s := by
  let a := (indexPair s).1
  let b := (indexPair s).2
  have root {x : ℤ} (h : (x:ZMod m)^3 = 0) : p ∣ x := by
    rw [← Int.cast_pow] at h
    exact hp.dvd_of_dvd_pow (hpm.trans ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h))
  unfold weight
  split
  · rename_i zeros
    obtain ⟨j,h₁,h₂⟩ := zeros
    have d₁ : p^3 ∣ g a j ^ 3 := pow_dvd_pow_of_dvd (root h₁) 3
    have d₂ : p^3 ∣ g b j ^ 3 := pow_dvd_pow_of_dvd (root h₂) 3
    have same : gap g s = g b j ^ 3 - g a j ^ 3 := by
      change g b 0 ^ 3 - g a 0 ^ 3 = _
      linarith only [hg a j,hg b j]
    rw [same]
    exact dvd_sub d₂ d₁
  · split
    · rename_i equal
      rw [hm,← ZMod.intCast_zmod_eq_zero_iff_dvd]
      change ((g b 0^3 - g a 0^3 : ℤ) : ZMod m) = 0
      push_cast
      exact sub_eq_zero.mpr equal.symm
    · simp

theorem weight_product_dvd {m e : ℕ} [NeZero m] {p : ℤ} (hp : Prime p)
    (hpm : p ∣ (m:ℤ)) (hm : p^e = (m:ℤ)) {g : Grid ℤ} (hg : AdditiveCubes g) :
    p^total e (residues m g) ∣ gapProduct g := by
  have axis (f : Grid ℤ) (hf : AdditiveCubes f) :
      p^(∑ s, weight e (residues m f) s) ∣ ∏ s, gap f s := by
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun s _ => weight_dvd hp hpm hm hf s
  have ht : AdditiveCubes (transpose g) := fun i j => by
    simpa only [transpose,add_comm (g j 0 ^ 3) (g 0 i ^ 3)] using hg j i
  unfold total gapProduct
  rw [pow_add]
  exact mul_dvd_mul (axis g hg) (axis (transpose g) ht)

def chart {m : ℕ} (a b c d e : ZMod m) : Grid (ZMod m) := fun i j =>
  ![a,b,c] i + ![a,d,e] j - a

/-- Only five boundary cube residues are independent. Every other cell is imposed by additivity. -/
def Covers {m n : ℕ} [NeZero m] (tags : Fin n → ZMod m) (e k : ℕ) : Prop :=
  ∀ a b c d f : Fin n, let G := chart (tags a) (tags b) (tags c) (tags d) (tags f)
    (∀ i j, ∃ x, G i j = tags x) → k ≤ total e G

theorem of_cover {m n e k : ℕ} [NeZero m] {p : ℤ} (hp : Prime p)
    (hpm : p ∣ (m:ℤ)) (hm : p^e = (m:ℤ)) (tags : Fin n → ZMod m)
    (allCubes : ∀ x : ZMod m, ∃ h, x^3 = tags h) (cover : Covers tags e k)
    {g : Grid ℤ} (hg : AdditiveCubes g) : p^k ∣ gapProduct g := by
  let F := residues m g
  have tag (i j : Fin 3) : ∃ h, F i j = tags h := allCubes (g i j)
  obtain ⟨a,ha⟩ := tag 0 0
  obtain ⟨b,hb⟩ := tag 1 0
  obtain ⟨c,hc⟩ := tag 2 0
  obtain ⟨d,hd⟩ := tag 0 1
  obtain ⟨f,hf⟩ := tag 0 2
  have eq : F = chart (tags a) (tags b) (tags c) (tags d) (tags f) := by
    rw [← ha,← hb,← hc,← hd,← hf]
    have row (i : Fin 3) : ![F 0 0,F 1 0,F 2 0] i = F i 0 := by fin_cases i <;> rfl
    have col (j : Fin 3) : ![F 0 0,F 0 1,F 0 2] j = F 0 j := by fin_cases j <;> rfl
    funext i j
    dsimp only [chart]
    rw [row,col]
    have h := congrArg (fun z : ℤ => (z:ZMod m)) (hg i j)
    push_cast at h
    exact (eq_sub_iff_add_eq).mpr h
  have h := cover a b c d f
  dsimp only at h
  rw [← eq] at h
  exact (pow_dvd_pow p (h tag)).trans (weight_product_dvd hp hpm hm hg)

def atTwo : Fin 2 → ZMod 2 := ![0,1]
def atThree : Fin 3 → ZMod 9 := ![0,1,-1]
def atSeven : Fin 3 → ZMod 7 := ![0,1,-1]
def atThirteen : Fin 5 → ZMod 13 := ![0,1,-1,5,-5]

theorem covers_two : Covers atTwo 1 6 := by unfold Covers; decide +kernel
theorem covers_three : Covers atThree 2 6 := by unfold Covers; decide +kernel
theorem covers_seven : Covers atSeven 1 4 := by unfold Covers; decide +kernel
private def collisions {R : Type} [DecidableEq R] (a b c : R) : ℕ :=
  (if a=b then 1 else 0) + (if a=c then 1 else 0) + (if b=c then 1 else 0)

private theorem boundary_collisions {m : ℕ} [NeZero m] (G : Grid (ZMod m)) :
    collisions (G 0 0) (G 1 0) (G 2 0) + collisions (G 0 0) (G 0 1) (G 0 2) ≤ total 1 G := by
  have axis (F : Grid (ZMod m)) :
      collisions (F 0 0) (F 1 0) (F 2 0) ≤ ∑ s, weight 1 F s := by
    have one (s : Fin 3) : (if F (indexPair s).1 0=F (indexPair s).2 0 then 1 else 0) ≤
        weight 1 F s := by unfold weight; split_ifs <;> decide
    rw [Fin.sum_univ_three]
    exact add_le_add (add_le_add (one 0) (one 1)) (one 2)
  exact add_le_add (axis G) (axis (transpose G))

/-- Three different cube residues mod 13 determine the translation preserving all three. -/
private theorem translation_thirteen : ∀ a b c d : Fin 5,
    collisions (atThirteen a) (atThirteen b) (atThirteen c)=0 →
    (∃ x, atThirteen b+atThirteen d-atThirteen a=atThirteen x) →
    (∃ x, atThirteen c+atThirteen d-atThirteen a=atThirteen x) →
    atThirteen d=atThirteen a := by decide +kernel

theorem covers_thirteen : Covers atThirteen 1 2 := by
  intro a b c d f table good
  let T := atThirteen
  let G := chart (T a) (T b) (T c) (T d) (T f)
  have lower : collisions (T a) (T b) (T c) + collisions (T a) (T d) (T f) ≤ total 1 G := by
    simpa [G,chart] using boundary_collisions G
  apply le_trans _ lower
  by_cases hr : collisions (T a) (T b) (T c)=0
  · have hd := translation_thirteen a b c d hr (good 1 1) (good 2 1)
    have hf := translation_thirteen a b c f hr (good 1 2) (good 2 2)
    change T d=T a at hd
    change T f=T a at hf
    rw [hr,hd,hf]
    simp [collisions]
  by_cases hc : collisions (T a) (T d) (T f)=0
  · have swap (x y : Fin 3) : ∃ v, ![T a,T d,T f] y + ![T a,T b,T c] x - T a=T v := by
      obtain ⟨v,eq⟩ := good x y
      exact ⟨v,by rw [add_comm]; exact eq⟩
    have hb := translation_thirteen a d f b hc (swap 1 1) (swap 1 2)
    have he := translation_thirteen a d f c hc (swap 2 1) (swap 2 2)
    change T b=T a at hb
    change T c=T a at he
    rw [hc,hb,he]
    simp [collisions]
  omega

/-- The four local bounds hold simultaneously for every integer cube grid
satisfying the additive rectangle identities, including grids with repeated cells. -/
theorem six_gap_divisor {g : Grid ℤ} (hg : AdditiveCubes g) :
    (2^6*3^6*7^4*13^2 : ℤ) ∣ gapProduct g := by
  have two : (2:ℤ)^6 ∣ gapProduct g :=
    of_cover (by norm_num) (by decide) (by decide) atTwo (by decide) covers_two hg
  have three : (3:ℤ)^6 ∣ gapProduct g :=
    of_cover (by norm_num) (by decide) (by decide) atThree (by decide) covers_three hg
  have seven : (7:ℤ)^4 ∣ gapProduct g :=
    of_cover (by norm_num) (by decide) (by decide) atSeven (by decide) covers_seven hg
  have thirteen : (13:ℤ)^2 ∣ gapProduct g :=
    of_cover (by norm_num) (by decide) (by decide) atThirteen (by decide) covers_thirteen hg
  apply IsCoprime.mul_dvd (Int.isCoprime_iff_gcd_eq_one.mpr (by decide)) _ thirteen
  apply IsCoprime.mul_dvd (Int.isCoprime_iff_gcd_eq_one.mpr (by decide)) _ seven
  exact IsCoprime.mul_dvd (Int.isCoprime_iff_gcd_eq_one.mpr (by decide)) two three

#print axioms six_gap_divisor
#print axioms weight_dvd
#print axioms weight_product_dvd
#print axioms of_cover
#print axioms covers_two
#print axioms covers_three
#print axioms covers_seven
#print axioms covers_thirteen

end OMA.SemiMagicCubes.SixGaps
