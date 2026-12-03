import WholeSquareIntegralTwist
import RowUnitFiniteness
import WholeSquarePhasePartition

/-! Prime support forced on a cube-free axial gap by its three integral pairs. -/
namespace OMA.SemiMagicCubes.WholeSquareIntegralTwistSupport

open ThreeRationalTranslates ResearchClaims WholeSquareBiaxialDescent
open RationalGapDenominator (Q Q_three Q_not_dvd root_congr_three)

def ram (D : ℕ) := if 3 ∣ D then 3 else 1

theorem reduced_pair {D h N : ℕ} {a b : ℤ} (ha : 0<a) (hab : a<b)
    (diff : (h:ℤ)=b-a) (form : (N:ℤ)=a^2+a*b+b^2) (gap : D=h*N) (free : CubeFree D) :
    ∃ w v : ℕ, h=ram D*w ∧ N=ram D*v ∧ 0<w ∧ w^2<v ∧
      w.Coprime v ∧ (∀ p : ℕ, p.Prime → p ∣ v → p%3=1) := by
  have E : (D:ℤ)=b^3-a^3 := by rw [gap,Nat.cast_mul,diff,form]; ring
  have cp : IsCoprime a b := by
    apply RationalGapDenominator.isCoprime_of_primes
    intro p hp pa pb
    apply free p hp.one_lt
    exact_mod_cast E ▸ dvd_sub (pow_dvd_pow_of_dvd pb 3) (pow_dvd_pow_of_dvd pa 3)
  have no {p : ℕ} (hp : p.Prime) (pd : p∣h) : ¬(p:ℤ) ∣ a := by
    intro pa
    have ph : (p:ℤ) ∣ b-a := diff ▸ (by exact_mod_cast pd : (p:ℤ) ∣ (h:ℤ))
    have pb : (p:ℤ) ∣ b := by simpa using dvd_add ph pa
    have bad := cp.isUnit_of_dvd' pa pb
    simp [Int.isUnit_iff_natAbs_eq,hp.ne_one] at bad
  have exclusive {p : ℕ} (hp : p.Prime) (pr : p≠3) (ph : p∣h) (pn : p∣N) : False := by
    apply Q_not_dvd hp pr (no hp ph) (u:=a) (v:=b)
    · rw [←neg_sub b a,←diff]; simpa using (by exact_mod_cast ph : (p:ℤ) ∣ (h:ℤ))
    · change (p:ℤ) ∣ a^2+a*b+b^2
      rw [←form]; exact_mod_cast pn
  have pos : 0<h := by exact_mod_cast (show (0:ℤ)<h by rw [diff]; omega)
  have sz : h^2<N := by
    exact_mod_cast (show (h:ℤ)^2<N by rw [diff,form]; nlinarith only [mul_pos ha (ha.trans hab)])
  have ns {p : ℕ} (hp : p.Prime) (pn : p ∣ N) : p=3 ∨ p%3=1 := by
    apply RowUnitFiniteness.norm_prime cp hp
    rw [←form]; exact_mod_cast pn
  by_cases rd : 3 ∣ D
  · have hd : (3:ℤ) ∣ b-a := root_congr_three (E ▸ (by exact_mod_cast rd : (3:ℤ) ∣ D))
    have hdn : 3 ∣ h := by exact_mod_cast diff.symm ▸ hd
    obtain ⟨k,hk,hk3⟩ := Q_three (no Nat.prime_three hdn) (u:=a) (v:=b)
      ((dvd_sub_comm).mp hd)
    have fn : (N:ℤ)=3*k := form.trans hk
    have nd : 3∣N := by exact_mod_cast (show (3:ℤ)∣N from ⟨k,fn⟩)
    obtain ⟨w,hw⟩ := hdn
    obtain ⟨v,hv⟩ := nd
    have vk : (v:ℤ)=k := by rw [hv,Nat.cast_mul] at fn; omega
    have nt : ¬3∣v := fun h => hk3 (vk ▸ (by exact_mod_cast h : (3:ℤ) ∣ (v:ℤ)))
    refine ⟨w,v,by simpa [ram,rd] using hw,by simpa [ram,rd] using hv,by omega,?_,?_,?_⟩
    · rw [hw,hv] at sz
      nlinarith only [sz,Nat.zero_le (w^2)]
    · apply Nat.coprime_of_dvd
      intro p hp pw pv
      exact exclusive hp (by rintro rfl; exact nt pv) (hw ▸ dvd_mul_of_dvd_right pw _)
        (hv ▸ dvd_mul_of_dvd_right pv _)
    · intro p hp pv
      exact (ns hp (hv ▸ dvd_mul_of_dvd_right pv _)).resolve_left (by rintro rfl; exact nt pv)
  · have nt : ¬3∣N := fun dv => rd (gap ▸ dvd_mul_of_dvd_right dv _)
    exact ⟨h,N,by simp [ram,rd],by simp [ram,rd],pos,sz,
      Nat.coprime_of_dvd (fun p hp ph pn => exclusive hp (by rintro rfl; exact nt pn) ph pn),
      fun p hp pn => (ns hp pn).resolve_left (by rintro rfl; exact nt pn)⟩

/-- All three large complementary unitary divisors have a common split prime.
Two more distinct split primes are necessary to distinguish the three divisors. -/
theorem three_primes {D : ℕ} {w v : Fin 3 → ℕ} (wp : ∀ i, 0<w i)
    (large : ∀ i, (w i)^2<v i) (prod : ∀ i, D=w i*v i) (cop : ∀ i, (w i).Coprime (v i))
    (split : ∀ i p, Nat.Prime p → p ∣ v i → p%3=1) (inj : Function.Injective v) :
    ∃ p, Nat.Prime p ∧ p%3=1 ∧ (∀ i, p ∣ v i) ∧
      ∀ q : ℕ, ∃ t, Nat.Prime t ∧ t%3=1 ∧ t∣D ∧ t≠p ∧ t≠q ∧
        ∃ i j, t∣v i ∧ ¬t∣v j := by
  have vp (i) : 0<v i := lt_of_le_of_lt (Nat.zero_le _) (large i)
  have dp : 0<D := (prod 0).symm ▸ Nat.mul_pos (wp 0) (vp 0)
  let W := ∏ i, w i
  have wpos : 0<W := Finset.prod_pos fun i _ => wp i
  obtain ⟨k,_,maxi⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 3)) w Finset.univ_nonempty
  have Wlt : W<D := calc
    W ≤ ∏ _ : Fin 3, w k := Finset.prod_le_prod' fun i hi => maxi i hi
    _ = (w k)^3 := by simp
    _ < D := by rw [prod k,pow_succ,mul_comm (w k^2)]; exact Nat.mul_lt_mul_of_pos_left (large k) (wp k)
  have nd : ¬ D∣W := fun h => Wlt.not_ge (Nat.le_of_dvd wpos h)
  have fv := mt (Nat.factorization_le_iff_dvd dp.ne' wpos.ne').mp nd
  change ¬∀ p, D.factorization p ≤ W.factorization p at fv
  push Not at fv
  obtain ⟨p,loss⟩ := fv
  have hp : p.Prime := by
    by_contra no
    rw [Nat.factorization_eq_zero_of_not_prime D no] at loss
    omega
  have common (i) : p∣v i := by
    by_contra h
    have eq := congrArg (fun z : ℕ => z.factorization p) (prod i)
    simp only [Nat.factorization_mul (wp i).ne' (vp i).ne',Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd h,add_zero] at eq
    have below := (Nat.factorization_le_iff_dvd (wp i).ne' wpos.ne').mpr
      (Finset.dvd_prod_of_mem w (Finset.mem_univ i)) p
    omega
  refine ⟨p,hp,split 0 p hp (common 0),common,?_⟩
  intro q
  by_contra! no
  have pigeon : ∀ f : Fin 3 → Bool, ∃ i j, i≠j ∧ f i=f j := by decide
  obtain ⟨i,j,ne,same⟩ := pigeon (fun i => decide (q∣v i))
  have sameq : q∣v i ↔ q∣v j := by simpa using same
  apply ne
  apply inj
  apply Nat.factorization_inj (vp i).ne' (vp j).ne'
  ext t
  by_cases pr : t.Prime
  · have dt (k) (hv : t∣v k) : t∣D := prod k ▸ dvd_mul_of_dvd_right hv _
    have mem : t∣v i ↔ t∣v j := by
      by_cases tp : t=p
      · subst t; simp [common]
      by_cases tq : t=q
      · subst t; exact sameq
      constructor <;> intro h
      · exact no t pr (split i t pr h) (dt i h) tp tq i j h
      · exact no t pr (split j t pr h) (dt j h) tp tq j i h
    by_cases vi : t∣v i
    · have eq (k) (vk : t∣v k) : D.factorization t=(v k).factorization t := by
        have noW : ¬t∣w k := fun wk => pr.not_dvd_one ((cop k).gcd_eq_one ▸ Nat.dvd_gcd wk vk)
        rw [prod k,Nat.factorization_mul (wp k).ne' (vp k).ne',Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd noW,zero_add]
      exact (eq i vi).symm.trans (eq j (mem.mp vi))
    · simp [Nat.factorization_eq_zero_of_not_dvd vi,Nat.factorization_eq_zero_of_not_dvd (mt mem.mpr vi)]
  · simp [Nat.factorization_eq_zero_of_not_prime _ pr]

#print axioms reduced_pair
#print axioms three_primes

end OMA.SemiMagicCubes.WholeSquareIntegralTwistSupport
