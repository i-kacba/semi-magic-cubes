import WholeSquareSexticDenominators
import WholeSquareSexticCrossOverlap
import WholeSquareCyclicContent
import WholeSquareRungeCreditGrid

/-! Cancel the shared nonsplit widths and credit the private widths
in both reduced minors on the transverse axis. -/
namespace OMA.SemiMagicCubes.WholeSquareSexticPrivateCredit

open ResearchClaims WholeSquareRunge WholeSquareSingleLineHeight
open WholeSquareSexticCrossOverlap
open WholeSquareCyclicContent (strip strip_iff strip_pos)
open WholeSquareRunge.Joint

def outer {g : Grid ℤ} (L : Line g) : ℤ := L.a 2^3-L.a 0^3

/-- Use the two exact sextic scales, with no covering multiples. -/
theorem exact_cross_gap {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    (L : Line g) (T : Line (fun i j => g j i)) :
    g 2 2^4 < outer L*outer T*(L.d*T.d)^3 := by
  have tr := AxialSearch.transpose_grid hg
  have pt : PrimitiveRoots.Primitive (fun i j => g j i) := by
    intro p hp all
    exact prim p hp (fun i j => all j i)
  have h := WholeSquareSexticDenominators.height_from_abscissas hg prim L
  have v := WholeSquareSexticDenominators.height_from_abscissas tr pt T
  dsimp only at h v
  rw [←WholeSquareSexticDenominators.scale_from_abscissas hg prim L] at h
  rw [←WholeSquareSexticDenominators.scale_from_abscissas tr pt T] at v
  change g 2 2^2 < outer L*L.d^3 at h
  change g 2 2^2 < outer T*T.d^3 at v
  have e := mul_lt_mul'' h v (sq_nonneg _) (sq_nonneg _)
  linear_combination (norm := (ring_nf; omega)) e

theorem remove_shared_factor {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    (L : Line g) (T : Line (fun i j => g j i)) {D E : ℕ} {R : ℤ}
    (rp : 0 < R) (scale : L.d*T.d=((D:ℤ)*(E:ℤ))*R)
    (credit : ((D:ℤ)*(E:ℤ))^3 ∣ 3*mixed g L.r T.r) :
    g 2 2^3 < 3*outer L*outer T*R^3 := by
  have big := exact_cross_gap hg prim L T
  have step := overlap_height hg L.r T.r credit
  have kp : 0 < outer L*outer T := by
    have prod : 0 < outer L*outer T*(L.d*T.d)^3 :=
      (pow_pos (hg.2.1 2 2) 4).trans big
    exact pos_of_mul_pos_left prod (pow_nonneg (mul_nonneg L.pos.le T.pos.le) 3)
  have upper := mul_lt_mul_of_pos_left step (mul_pos kp (pow_pos rp 3))
  rw [scale,mul_pow] at big
  apply lt_of_mul_lt_mul_right (a:=g 2 2) _ (hg.2.1 2 2).le
  linear_combination (norm := (ring_nf; omega)) big+upper

private theorem width_dvd_nat {g : Grid ℤ} (L : Line g) (i : I) :
    width g L.d i ∣ L.d.toNat := by
  have d : (width g L.d i:ℤ) ∣ L.d := by
    unfold width root
    rw [←Rat.divInt_eq_div]
    exact Rat.den_dvd _ _
  have dn : (width g L.d i:ℤ) ∣ (L.d.toNat:ℤ) :=
    d.trans (by rw [Int.toNat_of_nonneg L.pos.le])
  exact_mod_cast dn

/-- Cancel every selected nonsplit power from the exact crossed
sextic scales. The full nonsplit part is an admissible selection. -/
theorem remove_nonsplit {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    (L : Line g) (T : Line (fun i j => g j i)) {D E : ℕ}
    (dD : D ∣ overlap L) (dE : E ∣ overlap T)
    (nsD : ∀ p : ℕ, p.Prime → p ∣ D → p%3 ≠ 1)
    (nsE : ∀ p : ℕ, p.Prime → p ∣ E → p%3 ≠ 1) :
    ∃ R : ℤ, 0 < R ∧ L.d*T.d=(D:ℤ)*(E:ℤ)*R ∧
      g 2 2^3 < 3*outer L*outer T*R^3 := by
  have content {f : Grid ℤ} (M : Line f) {N : ℕ} (h : N ∣ overlap M) : (N:ℤ) ∣ M.d := by
    have hn : N ∣ M.d.toNat := h.trans ((Nat.gcd_dvd_left ..).trans (width_dvd_nat M _))
    have hi : (N:ℤ) ∣ (M.d.toNat:ℤ) := by exact_mod_cast hn
    simpa [Int.toNat_of_nonneg M.pos.le] using hi
  obtain ⟨R,e⟩ := mul_dvd_mul (content L dD) (content T dE)
  have rp : 0 < R := by
    by_contra! r
    exact (not_le_of_gt (mul_pos L.pos T.pos)) (e ▸ by
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) r)
  exact ⟨R,rp,e,remove_shared_factor hg prim L T rp e (crossed_nonsplit_dvd hg prim L T dD dE nsD nsE)⟩

def oppositeFactor {g : Grid ℤ} (L : Line g) (i : I) : ℕ :=
  L.d.toNat / width g L.d i

def privateProduct {g : Grid ℤ} (L : Line g) : ℕ :=
  oppositeFactor L (leftCol L.r) * oppositeFactor L (rightCol L.r)

theorem private_scale {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    (L : Line g) : privateProduct L * overlap L = L.d.toNat := by
  let d := L.d.toNat
  let a := width g L.d (leftCol L.r)
  let b := width g L.d (rightCol L.r)
  have ap : 0<a := (root g L.d (leftCol L.r) 0).den_pos
  have bp : 0<b := (root g L.d (rightCol L.r) 0).den_pos
  have da : d/a*a=d := Nat.div_mul_cancel (width_dvd_nat L _)
  have db : d/b*b=d := Nat.div_mul_cancel (width_dvd_nat L _)
  have dl : Nat.lcm a b=d := by
    have t := (scale_eq_lcm hg L prim).symm.trans (Int.toNat_of_nonneg L.pos.le).symm
    exact_mod_cast t
  have ab := Nat.gcd_mul_lcm a b
  rw [dl] at ab
  change (d/a*(d/b))*Nat.gcd a b=d
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos ap bp)
  calc
    (a*b)*((d/a*(d/b))*Nat.gcd a b) = (d/a*a)*(d/b*b)*Nat.gcd a b := by ring
    _ = (a*b)*d := by rw [da,db,←ab]; ring

private theorem factor_row {g : Grid ℤ} (hg : SortedRootGrid g) (L : Line g) (i j : I) :
    (oppositeFactor L i:ℤ)∣g i j := by
  let w := width g L.d i
  have w0 : (w:ℤ) ≠ 0 := by exact_mod_cast (root g L.d i 0).den_ne_zero
  have eq : (oppositeFactor L i:ℤ)*(w:ℤ)=L.d := by
    dsimp only [oppositeFactor,w]
    exact (by exact_mod_cast Nat.div_mul_cancel (width_dvd_nat L i) :
      ((L.d.toNat/width g L.d i:ℕ):ℤ)*(width g L.d i:ℤ)=(L.d.toNat:ℤ)).trans
      (Int.toNat_of_nonneg L.pos.le)
  refine ⟨(root g L.d i j).num,?_⟩
  apply mul_right_cancel₀ w0
  have h := raw_step hg L i j
  change g i j*(w:ℤ)=L.d*(root g L.d i j).num at h
  linear_combination h-(root g L.d i j).num*eq

theorem factor_strip {g : Grid ℤ} (hg : SortedRootGrid g) (L : Line g) :
    (oppositeFactor L (leftCol L.r):ℤ)∣(strip g (rightCol L.r):ℤ) ∧
      (oppositeFactor L (rightCol L.r):ℤ)∣(strip g (leftCol L.r):ℤ) := by
  have first (r i : I) (h : i≠rightCol r) : i=r ∨ i=leftCol r := by
    fin_cases r <;> fin_cases i <;> simp_all [leftCol,rightCol,Matrix.cons_val_two]
  have second (r i : I) (h : i≠leftCol r) : i=r ∨ i=rightCol r := by
    fin_cases r <;> fin_cases i <;> simp_all [leftCol,rightCol,Matrix.cons_val_two]
  have den (i : I) : (oppositeFactor L i:ℤ)∣L.d := by
    refine ⟨(width g L.d i:ℤ),?_⟩
    calc
      L.d = (L.d.toNat:ℤ) := (Int.toNat_of_nonneg L.pos.le).symm
      _ = (oppositeFactor L i:ℤ)*(width g L.d i:ℤ) := by
        exact_mod_cast (Nat.div_mul_cancel (width_dvd_nat L i)).symm
  constructor
  · apply (strip_iff g _ _).mpr
    intro i j h
    rcases first L.r i h with rfl | rfl
    · rw [L.eq]; exact (den _).mul_right _
    · exact factor_row hg L _ _
  · apply (strip_iff g _ _).mpr
    intro i j h
    rcases second L.r i h with rfl | rfl
    · rw [L.eq]; exact (den _).mul_right _
    · exact factor_row hg L _ _

private theorem private_dvd_strip_product {g : Grid ℤ} (hg : SortedRootGrid g) (L : Line g) :
    (privateProduct L:ℤ) ∣ (strip g 0:ℤ)*(strip g 1:ℤ)*(strip g 2:ℤ) := by
  have ds := factor_strip hg L
  have h := mul_dvd_mul ds.1 ds.2
  change (privateProduct L:ℤ) ∣ _
  have hh : (privateProduct L:ℤ) ∣ (strip g (rightCol L.r):ℤ)*(strip g (leftCol L.r):ℤ) := by
    simpa only [privateProduct,Nat.cast_mul] using h
  have e (i : I) :
      (strip g (rightCol i):ℤ)*(strip g (leftCol i):ℤ)*(strip g i:ℤ)=
      (strip g 0:ℤ)*(strip g 1:ℤ)*(strip g 2:ℤ) := by
    fin_cases i
    · change (strip g 2:ℤ)*(strip g 1:ℤ)*(strip g 0:ℤ)=_
      ring
    · change (strip g 2:ℤ)*(strip g 0:ℤ)*(strip g 1:ℤ)=_
      ring
    · change (strip g 1:ℤ)*(strip g 0:ℤ)*(strip g 2:ℤ)=_
      ring
  rw [←e L.r]
  exact hh.mul_right _

/-- Both reduced minors of the exact perpendicular pair contain the
entire private scale. The minors come from the same full grid. -/
theorem private_transverse {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    (L : Line g) (T : Line (fun i j => g j i)) :
    ∃ P Q : Data,
      (∀ j, entry P j=g j (leftCol T.r)) ∧ (∀ j, entry Q j=g j (rightCol T.r)) ∧
      IsCoprime (privateProduct L:ℤ) T.d ∧
      (privateProduct L:ℤ) ∣ slopeDet P Q ∧ (privateProduct L:ℤ) ∣ valueDet P Q ∧
      (privateProduct L:ℤ)^4*g 2 2^4 <
        9*(outer T)^9*residual T.d (slopeDet P Q)^3*residual T.d (valueDet P Q) := by
  let c (i : I) : ℤ := strip g i
  let W := c 0*c 1*c 2
  have tp : PrimitiveRoots.Primitive (fun i j => g j i) := by
    intro p hp all
    exact prim p hp (fun i j => all j i)
  have pos (i : I) : 0 < c i := by
    dsimp [c]
    exact_mod_cast strip_pos hg.2.1 i
  have keep (j i l : I) (h : l≠j) : c j ∣ g l i :=
    (strip_iff g j _).mp dvd_rfl l i h
  obtain ⟨P,Q,pe,qe,_,_,pb,cop,sd,vd,_,bound⟩ :=
    transverse_credit (AxialSearch.transpose_grid hg) tp T c pos keep
  have d : (privateProduct L:ℤ)∣W := private_dvd_strip_product hg L
  refine ⟨P,Q,pe,qe,cop.of_isCoprime_of_dvd_left d,d.trans sd,d.trans vd,?_⟩
  have wp : 0 < W := mul_pos (mul_pos (pos _) (pos _)) (pos _)
  have le := Int.le_of_dvd wp d
  rw [show outer T=P.B from pb.symm]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Int.natCast_nonneg _) le 4)
    (by positivity)).trans_lt bound

/-- Eliminate both private scales against the transverse signed-minor
budgets, leaving the gap models and the remaining shared split part. -/
theorem private_compensated {Z K T S H V F : ℤ} {q : ℕ}
    (zp : 0 < Z) (fp : 0 ≤ F)
    (scale : F*Z^q < 3*K*(T*S)^3) (credits : T^4*Z^8 < 81*H*V) :
    F^4*Z^(4*q+24) < 3^16*K^4*S^12*(H*V)^3 := by
  have a := pow_lt_pow_left₀ scale (mul_nonneg fp (pow_nonneg zp.le q)) (by decide : 4 ≠ 0)
  have b := pow_lt_pow_left₀ credits
    (mul_nonneg (by positivity : 0 ≤ T^4) (by positivity : 0 ≤ Z^8))
    (by decide : 3 ≠ 0)
  calc
    F^4*Z^(4*q+24) = (F*Z^q)^4*Z^24 := by
      rw [pow_add,show 4*q=q*4 by omega,pow_mul,mul_pow]
      ring
    _ < (3*K*(T*S)^3)^4*Z^24 := mul_lt_mul_of_pos_right a (pow_pos zp 24)
    _ = (3^4*K^4*S^12)*(T^4*Z^8)^3 := by ring
    _ ≤ (3^4*K^4*S^12)*(81*H*V)^3 :=
      mul_le_mul_of_nonneg_left b.le (by positivity)
    _ = 3^16*K^4*S^12*(H*V)^3 := by ring

/-- Retaining the complementary contents lets us cancel one private
power before squaring and apply the two actual minor budgets once. -/
theorem private_compensated_sharp {Z K T U A S : ℤ}
    (zp : 0 < Z) (tp : 0 < T) (ap : 0 ≤ A)
    (scale : (T*A)*Z^2 < 3*K*(T*U)^3) (credits : T^4*Z^8 < 81*S) :
    A^2*Z^12 < 3^6*K^2*U^6*S := by
  have h : A*Z^2 < 3*K*T^2*U^3 := by
    apply lt_of_mul_lt_mul_left (a:=T) _ tp.le
    linear_combination (norm := (ring_nf; omega)) scale
  have hs := pow_lt_pow_left₀ h (mul_nonneg ap (sq_nonneg _)) (by decide : 2 ≠ 0)
  calc
    A^2*Z^12 = (A*Z^2)^2*Z^8 := by ring
    _ < (3*K*T^2*U^3)^2*Z^8 := mul_lt_mul_of_pos_right hs (pow_pos zp 8)
    _ = (9*K^2*U^6)*(T^4*Z^8) := by ring
    _ ≤ (9*K^2*U^6)*(81*S) := mul_le_mul_of_nonneg_left credits.le (by positivity)
    _ = 3^6*K^2*U^6*S := by ring

/-- Once the nine markings have been multiplied, the full two-phase
part cancels against the product of the six contents. -/
theorem averaged_phase_cancel {Z K S C C' J L : ℤ}
    (content : C=C'*(J*L))
    (bound : C^8*Z^96 < 3^48*K^4*S^3*J^12*L^8) :
    C'^8*Z^96 < 3^48*K^4*S^3*J^4 := by
  apply lt_of_mul_lt_mul_right (a:=(J*L)^8) _ (by positivity)
  rw [content] at bound
  linear_combination (norm := (ring_nf; omega)) bound

theorem averaged_phase_cancel_sharp {Z K S C G C' G' J L : ℤ}
    (content : C=C'*(J*L)) (overlap : G=G'*(J*L))
    (bound : (C*G)^2*Z^36 < 3^18*K^2*S*J^6*L^4) :
    (C'*G')^2*Z^36 < 3^18*K^2*S*J^2 := by
  apply lt_of_mul_lt_mul_right (a:=(J*L)^4) _ (by positivity)
  rw [content,overlap] at bound
  linear_combination (norm := (ring_nf; omega)) bound

/-- Multiply over all nine marked crossings. The four product
identities isolate the exact contents and counts used in the proof. -/
theorem nine_crossings {Z C G K S J L : ℤ} {A k u s : I × I → ℤ}
    (zp : 0 < Z) (ap : ∀ i, 0 < A i)
    (bound : ∀ i, A i^2*Z^12 < 3^6*k i^2*u i^6*s i)
    (aProd : (∏ i, A i)=(C*G)^3)
    (kProd : (∏ i, k i)=K^3) (uProd : (∏ i, u i)=J^3*L^2)
    (sProd : (∏ i, s i)=S^3) :
    (C*G)^2*Z^36 < 3^18*K^2*S*J^6*L^4 := by
  have h : (∏ i : I × I, A i^2*Z^12) < ∏ i : I × I, 3^6*k i^2*u i^6*s i :=
    Finset.prod_lt_prod_of_nonempty
      (fun i _ => mul_pos (pow_pos (ap i) 2) (pow_pos zp 12))
      (fun i _ => bound i) Finset.univ_nonempty
  simp only [Finset.prod_mul_distrib,Finset.prod_pow,Finset.prod_const,Finset.card_univ,
    Fintype.card_prod,Fintype.card_fin] at h
  rw [aProd,kProd,uProd,sProd] at h
  apply (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).lt_iff_lt.mp
  linear_combination (norm := (ring_nf; omega)) h

theorem marking_cutoff {Z K S A J C : ℤ} (zp : 0 < Z) (ap : 0 < A)
    (bound : A^2*Z^36 < 3^18*K^2*S*J^2)
    (cap : K^2*S*J^2 ≤ C*A^2*Z^35) :
    Z < 3^18*C := by
  rw [show 3^18*K^2*S*J^2=3^18*(K^2*S*J^2) by ring] at bound
  have h := bound.trans_le (mul_le_mul_of_nonneg_left cap (by positivity : 0 ≤ (3:ℤ)^18))
  apply lt_of_mul_lt_mul_right (a:=A^2*Z^35) _ (by positivity)
  linear_combination (norm := (ring_nf; omega)) h

#print axioms exact_cross_gap
#print axioms remove_shared_factor
#print axioms remove_nonsplit
#print axioms private_scale
#print axioms factor_strip
#print axioms private_transverse
#print axioms private_compensated
#print axioms private_compensated_sharp
#print axioms averaged_phase_cancel
#print axioms averaged_phase_cancel_sharp
#print axioms nine_crossings
#print axioms marking_cutoff

end OMA.SemiMagicCubes.WholeSquareSexticPrivateCredit
