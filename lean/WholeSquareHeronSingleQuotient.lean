import WholeSquareHeronGlobalMenu
import WholeSquareHeronLowGenus
import ExclusiveDiagonalHeightArith

/-! The signed sextic twist of a primitive square is read from one rational quotient. -/
namespace OMA.SemiMagicCubes.WholeSquareHeronSingleQuotient

open WholeSquareUnitaryCubes (I first second third)
open WholeSquareUnitaryScaleLocal (trace corner pair)
open WholeSquareHeronSexticMenu (sixthPart)
open WholeSquareHeronGlobalMenu (Square raw key signedPart)
open ExclusiveDiagonalHeight (H)

def form (a b : ℤ) := 4*a^3*b*(a-b)^2

/-- Recover the sextic class with an integer binary form of degree six. -/
theorem clear_read {D t P a b : ℤ} (curve : t^2-D=4*P^3) (frac : a*D=b*t^2) :
    form a b * D^5 = (2*b*t*P)^6 := by
  have diff : (a-b)*D=b*(4*P^3) := by linear_combination frac+b*curve
  calc
    _ = 4*(a*D)^3*b*((a-b)*D)^2 := by unfold form; ring
    _ = _ := by rw [frac,diff]; ring

private theorem extend_part (n : ℕ) (s : Finset ℕ) (sub : n.factorization.support ⊆ s) :
    sixthPart n = ∏ p ∈ s, p^(n.factorization p % 6) := by
  unfold sixthPart
  apply Finset.prod_subset sub
  intro p _ h
  simp [Finsupp.notMem_support_iff.mp h]

/-- The nonzero signed factors of a sixth power with exponents one and five
have the same signed sixth-free representative. -/
theorem signed_complement {n D z : ℤ} (zn : z≠0) (e : n*D^5=z^6) :
    signedPart n = signedPart D := by
  have zp : 0<z^6 := by positivity
  have pos : 0<n*D^5 := e.symm ▸ zp
  have nn : n≠0 := by intro h; simp [h] at pos
  have dn : D≠0 := by intro h; simp [h] at pos
  have an := Int.natAbs_ne_zero.mpr nn
  have ad := Int.natAbs_ne_zero.mpr dn
  have absEq := congrArg Int.natAbs e
  simp only [Int.natAbs_mul,Int.natAbs_pow] at absEq
  have digit (p : ℕ) : n.natAbs.factorization p%6=D.natAbs.factorization p%6 := by
    have eq := congrArg (fun x : ℕ => x.factorization p) absEq
    simp only [Nat.factorization_mul an (pow_ne_zero 5 ad),Nat.factorization_pow,
      Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at eq
    omega
  let S := n.natAbs.factorization.support ∪ D.natAbs.factorization.support
  have eqpart : sixthPart n.natAbs = sixthPart D.natAbs := by
    rw [extend_part _ S Finset.subset_union_left,extend_part _ S Finset.subset_union_right]
    exact Finset.prod_congr rfl fun p _ => by rw [digit]
  have sign : n<0 ↔ D<0 := by
    constructor
    · intro h
      by_contra! h'
      exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg h.le (pow_nonneg h' 5))) pos
    · intro h
      by_contra! h'
      have h5 : D^5≤0 := by
        rw [show (5:ℕ)=4+1 by decide,pow_succ]
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) h.le
      exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos h' h5)) pos
  simp only [signedPart,eqpart,sign]

def quotient (g : Square) (r c : I) : ℚ :=
  (trace (fun i j => g.val i j ^ 3) r c : ℤ)^2 / (raw g.val : ℚ)

theorem physical_read (g : Square) (r c : I) :
    key g = signedPart (form (quotient g r c).num (quotient g r c).den) := by
  obtain ⟨S,grid⟩ := g.property.2
  let v := g.val
  let t := trace (fun i j => v i j^3) r c
  let P := corner v r c
  let D := raw v
  let q := quotient g r c
  have dn : D≠0 := WholeSquareHeronGlobalMenu.raw_ne_zero g
  have pn : P≠0 := by
    unfold P corner pair
    exact mul_ne_zero (mul_ne_zero (grid.pos _ _).ne' (grid.pos _ _).ne')
      (mul_ne_zero (grid.pos _ _).ne' (grid.pos _ _).ne')
  have tn : t≠0 := by
    let u (j : I) : ℚ := (v (first r) j:ℚ)*(v (second r) j:ℚ)
    have nz (j : I) : u j≠0 := mul_ne_zero (by exact_mod_cast (grid.pos _ _).ne') (by exact_mod_cast (grid.pos _ _).ne')
    have nt := WholeSquareHeronLowGenus.rational_trace_ne (nz (first c)) (nz (second c)) (nz (third c))
    intro zero
    apply nt
    have eq : (t:ℚ)=0 := by exact_mod_cast zero
    simpa [t,trace,pair,u,mul_pow] using eq
  have curve : t^2-D=4*P^3 := by
    have q0 := WholeSquareHeronSexticMenu.common_D (fun i j => v i j^3) S grid.rows grid.cols r c
    simpa [D,raw,t,P,corner,pair,mul_pow] using q0
  have qr : (q.num:ℚ)/(q.den:ℚ)=(t:ℚ)^2/(D:ℚ) := Rat.num_div_den q
  have nzq : (D:ℚ)≠0 := by exact_mod_cast dn
  have ne : (q.den:ℚ)≠0 := Nat.cast_ne_zero.mpr q.den_ne_zero
  have frac : q.num*D=(q.den:ℤ)*t^2 := by
    have h := (div_eq_div_iff ne nzq).mp qr
    exact_mod_cast (show (q.num:ℚ)*(D:ℚ)=(q.den:ℚ)*(t:ℚ)^2 by linear_combination h)
  change signedPart D = signedPart (form q.num q.den)
  have zn : 2*(q.den:ℤ)*t*P ≠ 0 := mul_ne_zero (mul_ne_zero
    (mul_ne_zero (by decide) (Nat.cast_ne_zero.mpr q.den_ne_zero)) tn) pn
  exact (signed_complement zn (clear_read curve frac)).symm

theorem form_bound (q : ℚ) : (form q.num q.den).natAbs ≤ 16*(H q)^6 := by
  have a : q.num.natAbs≤H q := le_max_left _ _
  have b : q.den≤H q := le_max_right _ _
  have diff : (q.num-(q.den:ℤ)).natAbs≤2*H q := by
    have h := Int.natAbs_add_le q.num (-(q.den:ℤ))
    rw [←sub_eq_add_neg,Int.natAbs_neg,Int.natAbs_natCast] at h
    omega
  simp only [form,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
  calc
    _ ≤ 4*(H q)^3*(H q)*(2*H q)^2 := by
      gcongr
      decide
    _ = _ := by ring

/-- A finite list obtained by evaluating one form on the box for a single
rational reading. It can be generated without knowing the position in advance. -/
noncomputable def classMenu (B : ℕ) : Finset ℤ :=
  ((Finset.Icc (-(B:ℤ)) (B:ℤ)) ×ˢ (Finset.Icc 1 (B:ℤ))).image
    fun p => signedPart (form p.1 p.2)

theorem one_read_menu (g : Square) (r c : I) {B : ℕ} (h : H (quotient g r c) ≤ B) :
    key g ∈ classMenu B := by
  let q := quotient g r c
  have ha : q.num.natAbs≤B := (le_max_left _ _).trans h
  have hb : q.den≤B := (le_max_right _ _).trans h
  have pos := q.den_pos
  apply Finset.mem_image.mpr
  refine ⟨(q.num,(q.den:ℤ)),Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ?_,Finset.mem_Icc.mpr ?_⟩,
    (physical_read g r c).symm⟩ <;> omega

theorem single_class_bound (g : Square) (r c : I) :
    (key g).natAbs ≤ 16*(H (quotient g r c))^6 := by
  let n := form (quotient g r c).num (quotient g r c).den
  rw [physical_read g r c]
  change (signedPart n).natAbs ≤ _
  by_cases hn : n=0
  · rw [hn]
    simpa [signedPart,sixthPart] using (show 1 ≤ 16*H (quotient g r c)^6 by
      have hp := ExclusiveDiagonalHeight.one_le_H (quotient g r c)
      have hpow : 0 < (H (quotient g r c))^6 := pow_pos hp 6
      omega)
  have ex := WholeSquareHeronSexticMenu.extract_sixth (Int.natAbs_ne_zero.mpr hn)
  have dv : sixthPart n.natAbs ∣ n.natAbs := ⟨_,ex⟩
  have small := Nat.le_of_dvd (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hn)) dv
  have val : (signedPart n).natAbs = sixthPart n.natAbs := by
    unfold signedPart
    split <;> simp
  rw [val]
  exact small.trans (form_bound _)

/-- Fixed-twist packet finiteness is the written Mordell–Lang input.
One bounded rational quotient, with freely varying labels, suffices. -/
theorem finite_iff_one_read
    (packetFinite : ∀ g : Square, {p : WholeSquareHeronFixedTwist.Packet |
      WholeSquareHeronFixedTwist.Allowed (key g:ℚ) p}.Finite) :
    Finite Square ↔ ∃ B : ℕ, ∀ g : Square, ∃ i j : I, H (quotient g i j)≤B := by
  classical
  constructor
  · intro h
    let _ := Fintype.ofFinite Square
    exact ⟨Finset.univ.sup (fun g : Square => H (quotient g 0 0)), fun g =>
      ⟨0,0,Finset.le_sup (f:=fun a : Square => H (quotient a 0 0)) (Finset.mem_univ g)⟩⟩
  · rintro ⟨B,h⟩
    let D := (classMenu B).filter fun d => ∃ g : Square, key g=d
    have mem (g : Square) : key g ∈ D := by
      obtain ⟨i,j,hg⟩ := h g
      exact Finset.mem_filter.mpr ⟨one_read_menu g i j hg,g,rfl⟩
    have pf (d : ℤ) (hd : d ∈ D) : {p : WholeSquareHeronFixedTwist.Packet |
        WholeSquareHeronFixedTwist.Allowed (d:ℚ) p}.Finite := by
      obtain ⟨g,rfl⟩ := (Finset.mem_filter.mp hd).2
      exact packetFinite g
    let roster (d : ℤ) := if hd : d∈D then (pf d hd).toFinset else ∅
    apply (WholeSquareHeronGlobalMenu.menu_count D roster mem ?_).1
    intro d hd p hp
    simpa [roster,hd] using hp

/-- Exact ordinary height after reduction. The gcd retains all common
powers of primes, including those dividing the common sixth-power scale. -/
theorem reduced_fraction_height (n D : ℤ) (dn : D≠0) :
    H ((n:ℚ)/(D:ℚ))*D.gcd n = max n.natAbs D.natAbs := by
  rw [←Rat.divInt_eq_div]
  unfold H
  rw [Rat.num_divInt,Rat.den_divInt,if_neg dn,
    Int.natAbs_ediv_of_dvd (dvd_mul_of_dvd_right (Int.gcd_dvd_right D n) _),
    Int.natAbs_mul,Int.natAbs_natCast]
  have sg : D.sign.natAbs=1 := by
    rcases lt_or_gt_of_ne dn with hd|hd
    · simp [Int.sign_eq_neg_one_of_neg hd]
    · simp [Int.sign_eq_one_of_pos hd]
  rw [sg,one_mul]
  rcases le_total n.natAbs D.natAbs with h|h
  · rw [max_eq_right (Nat.div_le_div_right h),max_eq_right h,
      Nat.div_mul_cancel (Int.gcd_dvd_natAbs_left D n)]
  · rw [max_eq_left (Nat.div_le_div_right h),max_eq_left h,
      Nat.div_mul_cancel (Int.gcd_dvd_natAbs_right D n)]

theorem quotient_gcd_height (g : Square) (r c : I) :
    let D := raw g.val
    let t := trace (fun i j => g.val i j^3) r c
    let P := corner g.val r c
    H (quotient g r c) * D.gcd (4*P^3) = max (t.natAbs^2) D.natAbs := by
  dsimp only
  obtain ⟨S,grid⟩ := g.property.2
  have eq := WholeSquareHeronSexticMenu.common_D (fun i j => g.val i j^3) S grid.rows grid.cols r c
  have cv : (trace (fun i j => g.val i j^3) r c)^2-raw g.val=4*(corner g.val r c)^3 := by
    simpa [raw,corner,pair,mul_pow] using eq
  rw [←cv]
  simp only [Int.gcd_sub_self_right]
  let t : ℤ := trace (fun i j => g.val i j^3) r c
  have h := reduced_fraction_height (t^2) (raw g.val) (WholeSquareHeronGlobalMenu.raw_ne_zero g)
  rw [Int.cast_pow,Int.natAbs_pow] at h
  exact h

theorem class_menu_size (B : ℕ) : (classMenu B).card ≤ (2*B+1)*B := by
  calc
    _ ≤ _ := Finset.card_image_le
    _ = _ := by
      rw [Finset.card_product,Int.card_Icc,Int.card_Icc]
      have h₁ : ((B:ℤ)+1-(-(B:ℤ))).toNat=2*B+1 := by omega
      have h₂ : ((B:ℤ)+1-1).toNat=B := by omega
      rw [h₁,h₂]

#print axioms clear_read
#print axioms signed_complement
#print axioms physical_read
#print axioms form_bound
#print axioms one_read_menu
#print axioms single_class_bound
#print axioms finite_iff_one_read
#print axioms reduced_fraction_height
#print axioms quotient_gcd_height
#print axioms class_menu_size
end OMA.SemiMagicCubes.WholeSquareHeronSingleQuotient
