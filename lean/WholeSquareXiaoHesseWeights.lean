import WholeSquareXiaoHesseCharge

/-! Allocating the Hesse excess prime powers to physical cells. -/
namespace OMA.SemiMagicCubes.WholeSquareXiaoHesseWeights
open ResearchClaims WholeSquareXiaoMatching WholeSquareXiaoHeight WholeSquareXiaoHesseCharge
open WholeSquareTwistMenuDescent (commonRow commonCol)
open scoped BigOperators

abbrev Cell := I × I

def weight {g : Grid ℤ} (hg : Full g) (x : Cell) : ℕ :=
  let X := gridData hg
  (hesseExcess hg).gcd (((X.u (x.2-x.1))^3).gcd ((X.v (x.2+x.1))^3))

def nonattacking (x y : Cell) : Prop := x.1≠y.1 ∧ x.2≠y.2

instance (x y : Cell) : Decidable (nonattacking x y) := inferInstanceAs (Decidable (_ ∧ _))

def supportedProduct {g : Grid ℤ} (hg : Full g) (s : Finset Cell) : ℕ := ∏ x ∈ s, weight hg x

def rowProduct {g : Grid ℤ} (hg : Full g) (i : I) : ℕ :=
  supportedProduct hg (Finset.univ.filter fun x => x.1=i)

def colProduct {g : Grid ℤ} (hg : Full g) (j : I) : ℕ :=
  supportedProduct hg (Finset.univ.filter fun x => x.2=j)

def cellCharge {g : Grid ℤ} (hg : Full g) (x : Cell) : ℕ :=
  (weight hg x)^2 * supportedProduct hg (Finset.univ.filter (nonattacking x))

def root (g : Grid ℤ) (x : Cell) : ℕ := (g x.1 x.2).natAbs
def largest (g : Grid ℤ) : ℕ := root g (2,2)

private def loc (i j : I) : Cell := (commonRow i j,commonCol i j)

private theorem loc_back (i j : I) : (loc i j).2-(loc i j).1=i ∧ (loc i j).2+(loc i j).1=j := by
  fin_cases i <;> fin_cases j <;> decide

private theorem back_loc (x : Cell) : loc (x.2-x.1) (x.2+x.1)=x := by
  obtain ⟨i,j⟩ := x
  fin_cases i <;> fin_cases j <;> decide

private theorem rectangle_cross : ∀ i j r c : I,
    r≠commonRow i j → c≠commonCol i j → c-r=i ∨ c+r=j := by decide

theorem weight_pos {g : Grid ℤ} (hg : Full g) (x : Cell) : 0<weight hg x := by
  exact Nat.gcd_pos_of_pos_left _ (WholeSquareXiaoHesseDenominator.Data.excess_pos (gridData hg))

theorem weight_dvd {g : Grid ℤ} (hg : Full g) (x : Cell) : weight hg x ∣ hesseExcess hg :=
  Nat.gcd_dvd_left _ _

private theorem prod_pos {g : Grid ℤ} (hg : Full g) (s : Finset Cell) : 0<supportedProduct hg s :=
  Finset.prod_pos fun x _ => weight_pos hg x

private theorem prod_factorization {g : Grid ℤ} (hg : Full g) (s : Finset Cell) (p : ℕ) :
    (supportedProduct hg s).factorization p=∑ x ∈ s,(weight hg x).factorization p := by
  unfold supportedProduct
  exact Nat.factorization_prod_apply (fun x _ => (weight_pos hg x).ne')

private theorem weight_fact {g : Grid ℤ} (hg : Full g) (x : Cell) (p : ℕ) :
    let X := gridData hg
    (weight hg x).factorization p=min ((hesseExcess hg).factorization p)
      (min (3*(X.u (x.2-x.1)).factorization p) (3*(X.v (x.2+x.1)).factorization p)) := by
  let X := gridData hg
  have Qp : 0<hesseExcess hg := WholeSquareXiaoHesseDenominator.Data.excess_pos X
  have u := pow_pos (X.up (x.2-x.1)) 3
  have v := pow_pos (X.vp (x.2+x.1)) 3
  have d := Nat.gcd_pos_of_pos_left ((X.v (x.2+x.1))^3) u
  change ((hesseExcess hg).gcd (((X.u (x.2-x.1))^3).gcd ((X.v (x.2+x.1))^3))).factorization p=
    min ((hesseExcess hg).factorization p)
      (min (3*(X.u (x.2-x.1)).factorization p) (3*(X.v (x.2+x.1)).factorization p))
  rw [Nat.factorization_gcd Qp.ne' d.ne',Finsupp.inf_apply,Nat.factorization_gcd u.ne' v.ne']
  simp only [Finsupp.inf_apply,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]

private theorem weight_zero {g : Grid ℤ} (hg : Full g) {p : ℕ}
    (h : (hesseExcess hg).factorization p=0) (x : Cell) : (weight hg x).factorization p=0 := by
  rw [weight_fact hg x p,h,zero_min]

private structure PrimeLocation {g : Grid ℤ} (hg : Full g) (p : ℕ) where
  pivot : Cell
  depths : ∀ x : Cell, (weight hg x).factorization p =
    if x=pivot then (hesseExcess hg).factorization p else 0
  row_gap : (p:ℤ)^((hesseExcess hg).factorization p) ∣ SixGaps.gap g (2-pivot.1)
  col_gap : (p:ℤ)^((hesseExcess hg).factorization p) ∣ SixGaps.gap (SixGaps.transpose g) (2-pivot.2)
  center : p^(2*(hesseExcess hg).factorization p) ∣ (root g pivot)^3
  rectangle : ∀ x, nonattacking pivot x → p^((hesseExcess hg).factorization p) ∣ (root g x)^3

private theorem prime_location {g : Grid ℤ} (hg : Full g) {p : ℕ} (hp : p.Prime)
    (n0 : 0<(hesseExcess hg).factorization p) : Nonempty (PrimeLocation hg p) := by
  classical
  let X := gridData hg
  let n := (hesseExcess hg).factorization p
  obtain ⟨i,j,hd,hv,hh,cell⟩ := excess_prime_location hg hp
  obtain ⟨ui,vj⟩ := hd n0
  obtain ⟨k,l,hu,hv',_⟩ := WholeSquareXiaoHesseDenominator.Data.excess_depth X hp
  change n≤3*(X.u k).factorization p at hu
  change n≤3*(X.v l).factorization p at hv'
  have ku : p∣X.u k := (hp.dvd_iff_one_le_factorization (X.up k).ne').mpr (by omega)
  have lv : p∣X.v l := (hp.dvd_iff_one_le_factorization (X.vp l).ne').mpr (by omega)
  have ki := X.unique_left hp ku ui
  have lj := X.unique_right hp lv vj
  rw [ki] at hu
  rw [lj] at hv'
  refine ⟨⟨loc i j,?_,hv,hh,?_,?_⟩⟩
  · intro x
    rw [weight_fact]
    change min n (min (3*(X.u (x.2-x.1)).factorization p) (3*(X.v (x.2+x.1)).factorization p))=
      (if x=loc i j then n else 0)
    by_cases h : x=loc i j
    · rw [if_pos h,h,(loc_back i j).1,(loc_back i j).2]
      exact min_eq_left (le_min hu hv')
    rw [if_neg h]
    by_cases lr : x.2-x.1=i
    · have lc : x.2+x.1≠j := by
        intro xj
        exact h (by rw [←lr,←xj,back_loc])
      have z := Nat.factorization_eq_zero_of_not_dvd (fun vp => lc (X.unique_right hp vp vj))
      simp only [z,mul_zero,min_zero]
    · have z := Nat.factorization_eq_zero_of_not_dvd (fun up => lr (X.unique_left hp up ui))
      simp only [z,mul_zero,zero_min,min_zero]
  · simpa only [loc,root,cross,Int.natAbs_pow,Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr cell
  · intro x hx
    obtain a|b := rectangle_cross i j x.1 x.2 hx.1.symm hx.2.symm
    · have d : p^n ∣ (X.u i)^3 := (hp.pow_dvd_iff_le_factorization (pow_ne_zero _ (X.up i).ne')).mpr
        (by simpa only [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] using hu)
      have rd : (p:ℤ)^n∣(X.root i (x.2+x.1))^3 := by
        rw [X.factor,mul_pow,mul_pow]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by exact_mod_cast d) _) _
      change (p:ℤ)^n∣(cross g i (x.2+x.1))^3 at rd
      rw [←a,cross_back] at rd
      simpa only [root,Int.natAbs_pow,Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr rd
    · have d : p^n ∣ (X.v j)^3 := (hp.pow_dvd_iff_le_factorization (pow_ne_zero _ (X.vp j).ne')).mpr
        (by simpa only [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] using hv')
      have rd : (p:ℤ)^n∣(X.root (x.2-x.1) j)^3 := by
        rw [X.factor,mul_pow,mul_pow]
        exact dvd_mul_of_dvd_right (by exact_mod_cast d) _
      change (p:ℤ)^n∣(cross g (x.2-x.1) j)^3 at rd
      rw [←b,cross_back] at rd
      simpa only [root,Int.natAbs_pow,Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr rd

private theorem location_prod_fact {g : Grid ℤ} (hg : Full g) {p : ℕ}
    (L : PrimeLocation hg p) (s : Finset Cell) :
    (supportedProduct hg s).factorization p=if L.pivot∈s then (hesseExcess hg).factorization p else 0 := by
  classical
  rw [prod_factorization]
  simp_rw [L.depths]
  simp only [Finset.sum_ite_eq']

theorem product_weights {g : Grid ℤ} (hg : Full g) : supportedProduct hg Finset.univ=hesseExcess hg := by
  apply Nat.eq_of_factorization_eq (prod_pos hg _).ne'
    (WholeSquareXiaoHesseDenominator.Data.excess_pos (gridData hg)).ne'
  intro p
  change (supportedProduct hg Finset.univ).factorization p=(hesseExcess hg).factorization p
  by_cases hp : p.Prime
  · by_cases h : (hesseExcess hg).factorization p=0
    · rw [h,prod_factorization]
      exact Finset.sum_eq_zero (fun x _ => weight_zero hg h x)
    · obtain ⟨L⟩ := prime_location hg hp (Nat.pos_of_ne_zero h)
      simpa using location_prod_fact hg L Finset.univ
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

theorem weights_coprime {g : Grid ℤ} (hg : Full g) {x y : Cell} (ne : x≠y) :
    (weight hg x).Coprime (weight hg y) := by
  classical
  apply Nat.coprime_of_dvd
  intro p hp hx hy
  have nx := (hp.dvd_iff_one_le_factorization (weight_pos hg x).ne').mp hx
  have ny := (hp.dvd_iff_one_le_factorization (weight_pos hg y).ne').mp hy
  have pos := WholeSquareXiaoHesseDenominator.Data.excess_pos (gridData hg)
  have n := (hp.dvd_iff_one_le_factorization pos.ne').mp (hx.trans (weight_dvd hg x))
  obtain ⟨L⟩ := prime_location hg hp n
  rw [L.depths x] at nx
  rw [L.depths y] at ny
  by_cases x' : x=L.pivot
  · have y' : y≠L.pivot := fun h => ne (x'.trans h.symm)
    simp [y'] at ny
  · simp [x'] at nx

theorem row_product_dvd_gap {g : Grid ℤ} (hg : Full g) (i : I) :
    rowProduct hg i ∣ (SixGaps.gap g (2-i)).natAbs := by
  classical
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p k hp h
  have hk := (hp.pow_dvd_iff_le_factorization (prod_pos hg _).ne').mp h
  change k≤(rowProduct hg i).factorization p at hk
  by_cases hn : (hesseExcess hg).factorization p=0
  · have z : (rowProduct hg i).factorization p=0 := by
      unfold rowProduct
      rw [prod_factorization]
      exact Finset.sum_eq_zero (fun x _ => weight_zero hg hn x)
    have e : k=0 := by omega
    simp [e]
  obtain ⟨L⟩ := prime_location hg hp (Nat.pos_of_ne_zero hn)
  change k ≤ (supportedProduct hg (Finset.univ.filter fun x => x.1=i)).factorization p at hk
  rw [location_prod_fact hg L] at hk
  by_cases hrow : L.pivot.1=i
  · simp only [Finset.mem_filter,Finset.mem_univ,true_and,hrow,if_true] at hk
    have d := Int.natAbs_dvd_natAbs.mpr L.row_gap
    rw [Int.natAbs_pow,Int.natAbs_natCast,hrow] at d
    exact (pow_dvd_pow _ hk).trans d
  · simp only [Finset.mem_filter,Finset.mem_univ,true_and,hrow,if_false] at hk
    have e : k=0 := by omega
    simp [e]

theorem col_product_dvd_gap {g : Grid ℤ} (hg : Full g) (j : I) :
    colProduct hg j ∣ (SixGaps.gap (SixGaps.transpose g) (2-j)).natAbs := by
  classical
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p k hp h
  have hk := (hp.pow_dvd_iff_le_factorization (prod_pos hg _).ne').mp h
  change k≤(colProduct hg j).factorization p at hk
  by_cases hn : (hesseExcess hg).factorization p=0
  · have z : (colProduct hg j).factorization p=0 := by
      unfold colProduct
      rw [prod_factorization]
      exact Finset.sum_eq_zero (fun x _ => weight_zero hg hn x)
    have e : k=0 := by omega
    simp [e]
  obtain ⟨L⟩ := prime_location hg hp (Nat.pos_of_ne_zero hn)
  change k ≤ (supportedProduct hg (Finset.univ.filter fun x => x.2=j)).factorization p at hk
  rw [location_prod_fact hg L] at hk
  by_cases hc : L.pivot.2=j
  · simp only [Finset.mem_filter,Finset.mem_univ,true_and,hc,if_true] at hk
    have d := Int.natAbs_dvd_natAbs.mpr L.col_gap
    rw [Int.natAbs_pow,Int.natAbs_natCast,hc] at d
    exact (pow_dvd_pow _ hk).trans d
  · simp only [Finset.mem_filter,Finset.mem_univ,true_and,hc,if_false] at hk
    have e : k=0 := by omega
    simp [e]

theorem cell_charge_dvd {g : Grid ℤ} (hg : Full g) (x : Cell) : cellCharge hg x ∣ (root g x)^3 := by
  classical
  have zp : 0<cellCharge hg x := mul_pos (pow_pos (weight_pos hg x) _) (prod_pos hg _)
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p k hp h
  have hk := (hp.pow_dvd_iff_le_factorization zp.ne').mp h
  unfold cellCharge at hk
  rw [Nat.factorization_mul (pow_ne_zero _ (weight_pos hg x).ne') (prod_pos hg _).ne',
    Nat.factorization_pow,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at hk
  by_cases hn : (hesseExcess hg).factorization p=0
  · rw [weight_zero hg hn,prod_factorization,Finset.sum_eq_zero (fun y _ => weight_zero hg hn y)] at hk
    have e : k=0 := by omega
    simp [e]
  obtain ⟨L⟩ := prime_location hg hp (Nat.pos_of_ne_zero hn)
  rw [L.depths x,location_prod_fact hg L] at hk
  by_cases h : x=L.pivot
  · simp [h,nonattacking] at hk
    simpa only [h] using (pow_dvd_pow _ hk).trans L.center
  · rw [if_neg h, mul_zero,zero_add] at hk
    by_cases t : nonattacking x L.pivot
    · simp [t] at hk
      exact (pow_dvd_pow _ hk).trans (L.rectangle x ⟨Ne.symm t.1,Ne.symm t.2⟩)
    · simp [t] at hk
      have e : k=0 := by omega
      simp [e]

theorem root_le_largest {g : Grid ℤ} (hg : Full g) (x : Cell) : root g x≤largest g := by
  have lx : 0≤g x.1 x.2 := (hg.1.2.1 _ _).le
  have lz : 0≤g 2 2 := (hg.1.2.1 _ _).le
  have le : g x.1 x.2≤g 2 2 :=
    ((hg.1.2.2.1 _).monotone (by omega)).trans ((hg.1.2.2.2.1 2).monotone (by omega))
  have e : ((root g x:ℕ):ℤ)=g x.1 x.2 := Int.natAbs_of_nonneg lx
  have f : ((largest g:ℕ):ℤ)=g 2 2 := Int.natAbs_of_nonneg lz
  exact_mod_cast (show (root g x:ℤ)≤(largest g:ℤ) from e.symm ▸ f.symm ▸ le)

private theorem root_pos {g : Grid ℤ} (hg : Full g) (x : Cell) : 0<root g x :=
  Int.natAbs_pos.mpr (hg.1.2.1 _ _).ne'

/-- Every nonattacking subcollection of the weights satisfies an improved power law. -/
theorem nonattacking_bound {g : Grid ℤ} (hg : Full g) (s : Finset Cell)
    (sep : ∀ x∈s, ∀ y∈s, x≠y → nonattacking x y) :
    (supportedProduct hg s)^(s.card+1)≤(largest g)^(3*s.card) := by
  classical
  let W := supportedProduct hg s
  have d (x : Cell) (hx : x∈s) : W*weight hg x≤(largest g)^3 := by
    have sub : s.erase x⊆Finset.univ.filter (nonattacking x) := by
      intro y hy
      obtain ⟨ne,ins⟩ := Finset.mem_erase.mp hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,sep x hx y ins ne.symm⟩
    have m : (∏ y ∈ s.erase x, weight hg y) ∣ supportedProduct hg (Finset.univ.filter (nonattacking x)) :=
      Finset.prod_dvd_prod_of_subset _ _ _ sub
    have eq : W*weight hg x=(weight hg x)^2*(∏ y ∈ s.erase x, weight hg y) := by
      unfold W supportedProduct
      rw [←Finset.prod_erase_mul _ _ hx]
      ring
    have dvd : W*weight hg x∣(root g x)^3 := by
      rw [eq]
      exact (mul_dvd_mul (dvd_refl _) m).trans (cell_charge_dvd hg x)
    exact (Nat.le_of_dvd (pow_pos (root_pos hg x) 3) dvd).trans
      (Nat.pow_le_pow_left (root_le_largest hg x) 3)
  calc
    _ = ∏ x ∈ s,W*weight hg x := by
      rw [Finset.prod_mul_distrib,Finset.prod_const,pow_succ]; rfl
    _ ≤ ∏ _x ∈ s,(largest g)^3 := Finset.prod_le_prod' d
    _ = _ := by rw [Finset.prod_const,←pow_mul]

theorem row_products {g : Grid ℤ} (hg : Full g) : (∏ i : I, rowProduct hg i)=hesseExcess hg := by
  unfold rowProduct supportedProduct
  rw [Finset.prod_fiberwise Finset.univ Prod.fst]
  exact product_weights hg

theorem col_products {g : Grid ℤ} (hg : Full g) : (∏ j : I, colProduct hg j)=hesseExcess hg := by
  unfold colProduct supportedProduct
  rw [Finset.prod_fiberwise Finset.univ Prod.snd]
  exact product_weights hg

/-- Two different positive cubes sharing an integer divisor have a
larger cube at least eight times that divisor. -/
theorem common_cube_bound {d x y : ℕ} (xp : 0<x) (lt : x<y)
    (hx : d∣x^3) (hy : d∣y^3) : 8*d≤y^3 ∧ x^3+7*d≤y^3 := by
  let G := x.gcd y
  have gp : 0<G := Nat.gcd_pos_of_pos_left _ xp
  have dG : d∣G^3 := by
    have e := Nat.dvd_gcd hx hy
    rw [Nat.pow_gcd_pow] at e
    exact e
  have ds := Nat.le_of_dvd (pow_pos gp 3) dG
  obtain ⟨a,ha⟩ := Nat.gcd_dvd_left x y
  obtain ⟨b,hb⟩ := Nat.gcd_dvd_right x y
  change x=G*a at ha
  change y=G*b at hb
  have ap : 0<a := by
    apply Nat.pos_of_ne_zero
    intro e
    simp [e] at ha
    exact xp.ne' ha
  have ab : a<b := by
    apply lt_of_not_ge
    intro e
    have := Nat.mul_le_mul_left G e
    rw [←ha,←hb] at this
    exact lt.not_ge this
  have bc : 8≤b^3 := Nat.pow_le_pow_left (by omega : 2≤b) 3
  have a2 : 1≤a^2 := by simpa using Nat.pow_le_pow_left (by omega : 1≤a) 2
  have pas : a^3+7≤b^3 := by
    calc
      _ ≤ (a+1)^3 := by nlinarith
      _ ≤ _ := Nat.pow_le_pow_left (by omega) 3
  rw [ha,hb,mul_pow,mul_pow]
  constructor
  · exact (Nat.mul_le_mul_left 8 ds).trans (by
      rw [Nat.mul_comm 8 (G^3)]
      exact Nat.mul_le_mul_left (G^3) bc)
  · calc
      _ ≤ G^3*a^3+7*G^3 := Nat.add_le_add_left (Nat.mul_le_mul_left 7 ds) _
      _ = G^3*(a^3+7) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ pas

private theorem root_cast {g : Grid ℤ} (hg : Full g) (x : Cell) : (root g x:ℤ)=g x.1 x.2 :=
  Int.natAbs_of_nonneg (hg.1.2.1 _ _).le

theorem unused_crossing {g : Grid ℤ} (hg : Full g) (x : Cell)
    (empty : ∀ y, ¬nonattacking x y → weight hg y=1) : hesseExcess hg∣(root g x)^3 := by
  classical
  have eq : supportedProduct hg (Finset.univ.filter (nonattacking x))=hesseExcess hg := by
    rw [←product_weights hg]
    exact Finset.prod_subset (Finset.filter_subset _ _) fun y _ hy =>
      empty y (fun h => hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
  have := cell_charge_dvd hg x
  simpa only [cellCharge,empty x (by simp [nonattacking]),one_pow,one_mul,eq] using this

theorem unused_pair_bound {g : Grid ℤ} (hg : Full g) {x y : Cell}
    (hx : ∀ t, ¬nonattacking x t → weight hg t=1)
    (hy : ∀ t, ¬nonattacking y t → weight hg t=1) (lt : g x.1 x.2 < g y.1 y.2) :
    8*hesseExcess hg≤(largest g)^3 := by
  have hlt : root g x < root g y := by
    exact_mod_cast (show (root g x:ℤ)<(root g y:ℤ) by simpa only [root_cast hg] using lt)
  exact ((common_cube_bound (root_pos hg x) hlt (unused_crossing hg x hx) (unused_crossing hg y hy)).1).trans
    (Nat.pow_le_pow_left (root_le_largest hg y) 3)

theorem isolated_bound {g : Grid ℤ} (hg : Full g) (x : Cell)
    (isolated : ∀ y, y≠x → ¬nonattacking x y → weight hg y=1) :
    hesseExcess hg*weight hg x≤(largest g)^3 := by
  classical
  have sub : Finset.univ.filter (nonattacking x) ⊆ (Finset.univ : Finset Cell).erase x := by
    intro y hy
    obtain ⟨_,h⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_erase.mpr ⟨Ne.symm (fun e => h.1 (congrArg Prod.fst e)),Finset.mem_univ _⟩
  have eq : supportedProduct hg (Finset.univ.filter (nonattacking x)) =
      supportedProduct hg ((Finset.univ : Finset Cell).erase x) := by
    apply Finset.prod_subset sub
    intro y hy hu
    exact isolated y (Finset.mem_erase.mp hy).1 (fun h => hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
  have full : supportedProduct hg ((Finset.univ : Finset Cell).erase x)*weight hg x=hesseExcess hg := by
    rw [←product_weights hg]
    exact Finset.prod_erase_mul _ _ (Finset.mem_univ x)
  have charge : cellCharge hg x=hesseExcess hg*weight hg x := by
    rw [cellCharge,eq,←full]
    ring
  exact (Nat.le_of_dvd (pow_pos (root_pos hg x) 3) (charge ▸ cell_charge_dvd hg x)).trans
    (Nat.pow_le_pow_left (root_le_largest hg x) 3)

/-- The gap opposite a physical row pays the whole row weight. At each column the
remaining row weight is paid by two distinct integer cubes. -/
theorem row_pair_bound {g : Grid ℤ} (hg : Full g) (i j : I) :
    8*rowProduct hg i≤(largest g)^3*weight hg (i,j) ∧
    7*rowProduct hg i≤(SixGaps.gap g (2-i)).natAbs*weight hg (i,j) := by
  classical
  let s := (Finset.univ : Finset Cell).filter (fun x => x.1=i)
  let t := s.erase (i,j)
  let W := supportedProduct hg t
  let a := (indexPair (2-i)).1
  let b := (indexPair (2-i)).2
  have side : a≠i ∧ b≠i ∧ a<b := by
    change (indexPair (2-i)).1≠i ∧ (indexPair (2-i)).2≠i ∧ (indexPair (2-i)).1<(indexPair (2-i)).2
    fin_cases i <;> decide
  have eq : W*weight hg (i,j)=rowProduct hg i := by
    apply Finset.prod_erase_mul
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
  have d (r : I) (ri : r≠i) : W∣(root g (r,j))^3 := by
    have sub : t⊆Finset.univ.filter (nonattacking (r,j)) := by
      intro x hx
      obtain ⟨ne, mem⟩ := Finset.mem_erase.mp hx
      have row := (Finset.mem_filter.mp mem).2
      have col : x.2≠j := fun e => ne (Prod.ext row e)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨by simpa only [row] using ri,Ne.symm col⟩⟩
    have v := Finset.prod_dvd_prod_of_subset _ _ (weight hg) sub
    exact v.trans ((dvd_mul_left _ _).trans (cell_charge_dvd hg (r,j)))
  have lt : root g (a,j)<root g (b,j) := by
    exact_mod_cast (show (root g (a,j):ℤ)<(root g (b,j):ℤ) by
      rw [root_cast hg,root_cast hg]; exact hg.1.2.2.2.1 j side.2.2)
  obtain ⟨up,gd⟩ := common_cube_bound (root_pos hg _) lt (d a side.1) (d b side.2.1)
  have e : SixGaps.gap g (2-i)=(root g (b,j):ℤ)^3-(root g (a,j):ℤ)^3 := by
    rw [root_cast hg,root_cast hg]
    change g b 0^3-g a 0^3=_
    linarith only [hg.1.2.2.2.2 b j,hg.1.2.2.2.2 a j]
  have gap_eq : (SixGaps.gap g (2-i)).natAbs=(root g (b,j))^3-(root g (a,j))^3 := by
    rw [e,←Nat.cast_pow,←Nat.cast_pow,←Nat.cast_sub (Nat.pow_le_pow_left lt.le 3),Int.natAbs_natCast]
  rw [←eq]
  constructor
  · rw [←mul_assoc]
    exact Nat.mul_le_mul_right _ (up.trans (Nat.pow_le_pow_left (root_le_largest hg _) 3))
  · rw [←mul_assoc,gap_eq]
    exact Nat.mul_le_mul_right _ (by omega)

open WholeSquareOuterSpanFloor (verticalSpan horizontalSpan span_sum)

private theorem axis_gap_upper {g : Grid ℤ} (hg : SortedRootGrid g) :
    4*(∏ s, SixGaps.gap g s)≤(SixGaps.gap g 1)^3 := by
  let x := SixGaps.gap g 0
  let y := SixGaps.gap g 2
  have eq : SixGaps.gap g 1=x+y := by
    change g 2 0^3-g 0 0^3=(g 1 0^3-g 0 0^3)+(g 2 0^3-g 1 0^3)
    ring
  have h : 0≤x+y := eq ▸ (ResidualGapProduct.gap_pos hg 1).1.le
  have b : 4*x*y≤(x+y)^2 := by nlinarith only [sq_nonneg (x-y)]
  rw [Fin.prod_univ_three,eq]
  change 4*(x*(x+y)*y)≤(x+y)^3
  calc
    _ = (4*x*y)*(x+y) := by ring
    _ ≤ (x+y)^2*(x+y) := mul_le_mul_of_nonneg_right b h
    _ = _ := by ring

theorem excess_span_budget {g : Grid ℤ} (hg : Full g) :
    4*(hesseExcess hg:ℤ)≤(verticalSpan g)^3 ∧ 4*(hesseExcess hg:ℤ)≤(horizontalSpan g)^3 ∧
    (hesseExcess hg:ℤ)+verticalSpan g+horizontalSpan g<3*(g 2 2)^3 := by
  have v (s : I) : ((rowProduct hg (2-s):ℕ):ℤ)≤SixGaps.gap g s := by
    have eq : 2-(2-s)=s := by fin_cases s <;> decide
    have pos := (ResidualGapProduct.gap_pos hg.1 s).1
    have d := row_product_dvd_gap hg (2-s)
    rw [eq] at d
    have e := Nat.le_of_dvd (Int.natAbs_pos.mpr pos.ne') d
    rw [←Int.natAbs_of_nonneg pos.le]
    exact_mod_cast e
  have h (s : I) : ((colProduct hg (2-s):ℕ):ℤ)≤SixGaps.gap (SixGaps.transpose g) s := by
    have eq : 2-(2-s)=s := by fin_cases s <;> decide
    have pos := (ResidualGapProduct.gap_pos hg.1 s).2
    have d := col_product_dvd_gap hg (2-s)
    rw [eq] at d
    have e := Nat.le_of_dvd (Int.natAbs_pos.mpr pos.ne') d
    exact_mod_cast (show ((colProduct hg (2-s):ℕ):ℤ)≤SixGaps.gap (SixGaps.transpose g) s by
      rw [←Int.natAbs_of_nonneg pos.le]; exact_mod_cast e)
  have vc : (hesseExcess hg:ℤ)=∏ s : I, ((rowProduct hg (2-s):ℕ):ℤ) := by
    rw [←row_products hg,Nat.cast_prod,Fin.prod_univ_three,Fin.prod_univ_three]
    change (↑(rowProduct hg 0):ℤ)*↑(rowProduct hg 1)*↑(rowProduct hg 2)=
      ↑(rowProduct hg 2)*↑(rowProduct hg 1)*↑(rowProduct hg 0)
    ring
  have hc : (hesseExcess hg:ℤ)=∏ s : I, ((colProduct hg (2-s):ℕ):ℤ) := by
    rw [←col_products hg,Nat.cast_prod,Fin.prod_univ_three,Fin.prod_univ_three]
    change (↑(colProduct hg 0):ℤ)*↑(colProduct hg 1)*↑(colProduct hg 2)=
      ↑(colProduct hg 2)*↑(colProduct hg 1)*↑(colProduct hg 0)
    ring
  constructor
  · rw [vc]
    exact (mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun _ _ => by positivity) (fun s _ => v s))
      (by decide : (0:ℤ)≤4)).trans (axis_gap_upper hg.1)
  constructor
  · rw [hc]
    exact (mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun _ _ => by positivity) (fun s _ => h s))
      (by decide : (0:ℤ)≤4)).trans (axis_gap_upper (AxialSearch.transpose_grid hg.1))
  · have l : (hesseExcess hg:ℤ)≤(gridData hg).S := by
      exact_mod_cast Nat.le_of_dvd (gridData hg).sp (excess_dvd_common_sum hg)
    have e := (gridData hg).rows 0
    rw [Fin.sum_univ_three] at e
    change g 0 0^3+g 2 2^3+g 1 1^3=(gridData hg).S at e
    have lt : g 1 1<g 2 2 := (hg.1.2.2.1 1 (by decide : (1:I)<2)).trans
      (hg.1.2.2.2.1 2 (by decide : (1:I)<2))
    have cb := (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)) lt
    linarith only [e,l,cb,span_sum hg.1]

/-- The two products of removed scales leave integer quotients whose
product divides the ordinary sum divided by the Hesse excess. -/
theorem scale_quotients {g : Grid ℤ} (hg : Full g) :
    let X := gridData hg
    let Q := hesseExcess hg
    ∃ (a b m : ℕ), (0 < a) ∧ (0 < b) ∧ (0 < m) ∧
      ((∏ i, X.u i)^3 = Q*a) ∧ ((∏ j, X.v j)^3 = Q*b) ∧ X.S = Q*m ∧ (a*b ∣ m) := by
  let X := gridData hg
  let Q := hesseExcess hg
  have Qp : 0<Q := WholeSquareXiaoHesseDenominator.Data.excess_pos X
  have U : 0<∏ i, X.u i := Finset.prod_pos fun i _ => X.up i
  have V : 0<∏ j, X.v j := Finset.prod_pos fun j _ => X.vp j
  have du : Q∣(∏ i, X.u i)^3 := by
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro p k hp h
    obtain ⟨i,j,hd,_,_⟩ := WholeSquareXiaoHesseDenominator.Data.excess_depth X hp
    change Q.factorization p ≤ _ at hd
    have u : p^k∣(X.u i)^3 := (hp.pow_dvd_iff_le_factorization (pow_ne_zero _ (X.up i).ne')).mpr (by
      simp only [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
      exact ((hp.pow_dvd_iff_le_factorization Qp.ne').mp h).trans hd)
    exact u.trans (pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) 3)
  have dv : Q∣(∏ j, X.v j)^3 := by
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro p k hp h
    obtain ⟨i,j,_,hd,_⟩ := WholeSquareXiaoHesseDenominator.Data.excess_depth X hp
    change Q.factorization p ≤ _ at hd
    have v : p^k∣(X.v j)^3 := (hp.pow_dvd_iff_le_factorization (pow_ne_zero _ (X.vp j).ne')).mpr (by
      simp only [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
      exact ((hp.pow_dvd_iff_le_factorization Qp.ne').mp h).trans hd)
    exact v.trans (pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) 3)
  obtain ⟨a,ha⟩ := du
  obtain ⟨b,hb⟩ := dv
  obtain ⟨m,hm⟩ : Q∣X.S := excess_dvd_common_sum hg
  obtain ⟨k,hk⟩ : X.P^3∣X.S*Q := WholeSquareXiaoHesseDenominator.Data.scale_cube_dvd_excess X
  have ap : 0 < a := by
    apply Nat.pos_of_ne_zero
    intro e
    rw [e,mul_zero] at ha
    exact (pow_pos U 3).ne' ha
  have bp : 0 < b := by
    apply Nat.pos_of_ne_zero
    intro e
    rw [e,mul_zero] at hb
    exact (pow_pos V 3).ne' hb
  have mp : 0 < m := by
    apply Nat.pos_of_ne_zero
    intro e
    rw [e,mul_zero] at hm
    exact X.sp.ne' hm
  refine ⟨a,b,m,ap,bp,mp,ha,hb,hm,⟨k,?_⟩⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 Qp.ne')
  calc
    Q^2*m = X.S*Q := by rw [hm]; ring
    _ = X.P^3*k := hk
    _ = Q^2*(a*b*k) := by unfold WholeSquareXiaoHeight.Data.P; rw [mul_pow,ha,hb]; ring

/-- Above the largest cell cube, the denominator excess can occur only
as the common cube of both scale products. -/
theorem large_excess_cube {g : Grid ℤ} (hg : Full g) (big : (largest g)^3<hesseExcess hg) :
    let X := gridData hg
    let Q := hesseExcess hg
    (∏ i, X.u i)^3=Q ∧ (∏ j, X.v j)^3=Q ∧ (X.S=Q ∨ X.S=2*Q) ∧
      ∀ x : Cell, ∃ d : ℕ, weight hg x=d^3 := by
  let X := gridData hg
  let Q := hesseExcess hg
  have Qp : 0<Q := WholeSquareXiaoHesseDenominator.Data.excess_pos X
  obtain ⟨a,b,m,ap,bp,mp,ha,hb,hm,w⟩ := scale_quotients hg
  change (∏ i, X.u i)^3=Q*a at ha
  change (∏ j, X.v j)^3=Q*b at hb
  change X.S=Q*m at hm
  have l : X.S≤3*(largest g)^3 := by
    have h := X.rows 0
    rw [Fin.sum_univ_three] at h
    change g 0 0^3+g 2 2^3+g 1 1^3=(X.S:ℤ) at h
    have bd (x : Cell) : g x.1 x.2^3≤(g 2 2)^3 := by
      have e : (root g x:ℤ)≤(largest g:ℤ) := by exact_mod_cast root_le_largest hg x
      rw [root_cast hg,show (largest g:ℤ)=g 2 2 from root_cast hg (2,2)] at e
      exact (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).monotone e
    have bound : (X.S:ℤ)≤3*(g 2 2)^3 := by linarith only [h,bd (0,0),bd (1,1)]
    rw [←show (largest g:ℤ)=g 2 2 from root_cast hg (2,2)] at bound
    exact_mod_cast bound
  have mm : m≤2 := by
    by_contra t
    have k : Q*3≤Q*m := Nat.mul_le_mul_left _ (by omega)
    change (largest g)^3<Q at big
    omega
  have prod := (Nat.le_of_dvd mp w).trans mm
  have aa : a≤2 := (by simpa only [mul_one] using Nat.mul_le_mul_left a (show 1≤b by omega) : a≤a*b).trans prod
  have bb : b≤2 := (by simpa only [one_mul] using Nat.mul_le_mul_right b (show 1≤a by omega) : b≤a*b).trans prod
  have ta := congrArg (fun z : ℕ => z.factorization 2) ha
  have tb := congrArg (fun z : ℕ => z.factorization 2) hb
  simp only [Nat.factorization_pow,Nat.factorization_mul Qp.ne' ap.ne',Finsupp.smul_apply,
    Finsupp.add_apply,smul_eq_mul] at ta
  simp only [Nat.factorization_pow,Nat.factorization_mul Qp.ne' bp.ne',Finsupp.smul_apply,
    Finsupp.add_apply,smul_eq_mul] at tb
  have eq : a=1 ∧ b=1 := by
    interval_cases a <;> interval_cases b <;>
      simp [Nat.prime_two.factorization_self] at ta tb prod ⊢ <;> omega
  rw [eq.1,mul_one] at ha
  rw [eq.2,mul_one] at hb
  refine ⟨ha,hb,?_,?_⟩
  · change X.S=Q ∨ X.S=2*Q
    rw [hm]
    interval_cases m <;> simp [mul_comm]
  · intro x
    refine ⟨(∏ i, X.u i).gcd ((X.u (x.2-x.1)).gcd (X.v (x.2+x.1))),?_⟩
    change Q.gcd (((X.u (x.2-x.1))^3).gcd ((X.v (x.2+x.1))^3))=_
    rw [←ha,Nat.pow_gcd_pow,Nat.pow_gcd_pow]

#print axioms product_weights
#print axioms weights_coprime
#print axioms row_product_dvd_gap
#print axioms col_product_dvd_gap
#print axioms cell_charge_dvd
#print axioms nonattacking_bound
#print axioms row_products
#print axioms col_products
#print axioms common_cube_bound
#print axioms row_pair_bound
#print axioms unused_pair_bound
#print axioms isolated_bound
#print axioms excess_span_budget
#print axioms scale_quotients
#print axioms large_excess_cube
end OMA.SemiMagicCubes.WholeSquareXiaoHesseWeights
