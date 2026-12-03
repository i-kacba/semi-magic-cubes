import WitnessTwoShiftBand
import WitnessTransposedSecants
import WitnessFixedSumFactor

/-! Complete joins on the two adjacent difference curves at selected exact denominators. -/

namespace OMA.WitnessComplementaryGapKeys

open OMA.WitnessRankTwo (Point)
open OMA.WitnessRankTwoGap (advance mem_advance third)
open OMA.WitnessTwoShiftBand (IsRepresentation candidate firstRoot_exact
  common_denominator numerator_gap)
open OMA.WitnessGapJoin (cofactor factor)
open OMA.WitnessFixedSum (prodPow)
open OMA.WitnessTransposedSecants (Rows Aligned gap offset)

def anchors (E : Rows) (right : Bool) : List Point :=
  if right then [(E.c,E.b),(E.f,E.e),(-E.b,-E.c),(-E.e,-E.f)]
  else [(E.b,E.a),(E.e,E.d),(-E.a,-E.b),(-E.d,-E.e)]

def points (E : Rows) (right : Bool) : List Point := advance (1,1) (anchors E right)

theorem points_exact {E : Rows} {right : Bool} {p : Point} :
    p ∈ points E right ↔ p ∈ anchors E right ∨
      ∃ a ∈ anchors E right, ∃ b ∈ anchors E right, third (1,1) a b = some p :=
  mem_advance

def grid (E : Rows) (u v w : ℚ) : Fin 3 → Fin 3 → ℚ :=
  ![![E.f^3,E.b^3,u],![E.a^3,w,E.e^3],![v,E.d^3,E.c^3]]

theorem six_sums_iff {E : Rows} (h : Aligned E) {u v w : ℚ} :
    (∃ S, (∀ i, ∑ j, grid E u v w i j = S) ∧ (∀ j, ∑ i, grid E u v w i j = S)) ↔
      u + gap E = v ∧ v + (offset E - gap E) = w := by
  obtain ⟨h₁,h₂⟩ := h
  unfold gap offset at *
  constructor
  · rintro ⟨S,hr,_⟩
    have h0 := hr 0
    have h1 := hr 1
    have h2 := hr 2
    norm_num [grid,Fin.sum_univ_three,Matrix.cons_val_two,Matrix.head_cons,
      Matrix.tail_cons] at h0 h1 h2
    constructor <;> linarith only [h0,h1,h2,h₁,h₂]
  · rintro ⟨h0,h1⟩
    refine ⟨E.f^3+E.b^3+u,?_,?_⟩ <;> intro i <;> fin_cases i <;>
      norm_num [grid,Fin.sum_univ_three,Matrix.cons_val_two,Matrix.head_cons,
        Matrix.tail_cons] <;> linarith only [h0,h1,h₁,h₂]

def keys (E : Rows) (right : Bool) : List ℕ :=
  ((points E right).filterMap fun p =>
    if 0 < p.2 ∧ p.2 < p.1 ∧ 1 < p.2.den then some p.2.den else none).eraseDups

theorem keys_exact {E : Rows} {right : Bool} {d : ℕ} :
    d ∈ keys E right ↔ ∃ p ∈ points E right, 0 < p.2 ∧ p.2 < p.1 ∧
      1 < p.2.den ∧ p.2.den = d := by
  simp only [keys,List.mem_eraseDups,List.mem_filterMap]
  constructor
  · rintro ⟨p,hp,he⟩
    split at he
    · rename_i h
      exact ⟨p,hp,h.1,h.2.1,h.2.2,Option.some.inj he⟩
    · contradiction
  · rintro ⟨p,hp,ha,hb,hd,rfl⟩
    exact ⟨p,hp,if_pos ⟨ha,hb,hd⟩⟩

def allKeys (E : Rows) : List ℕ :=
  (keys E false ++ keys E true).eraseDups

theorem mem_allKeys {E : Rows} {d : ℕ} :
    d ∈ allKeys E ↔ d ∈ keys E false ∨ d ∈ keys E true := by
  simp [allKeys]

-- Discard an exponent branch as soon as the partial product reaches the cube bound.
def powers (D p : ℕ) : ℕ → ℕ → List ℕ
  | 0, t => if t^3 < D then [t] else []
  | e+1, t => if t^3 < D then t :: powers D p e (t*p) else []

theorem mem_powers {D p : ℕ} (hp : 0 < p) :
    ∀ e t i, i ≤ e → (t*p^i)^3 < D → t*p^i ∈ powers D p e t := by
  intro e
  induction e with
  | zero =>
    intro t i hi h
    obtain rfl : i = 0 := by omega
    simpa [powers] using h
  | succ e ih =>
    intro t i hi h
    have ht : t^3 < D := lt_of_le_of_lt
      (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right t (Nat.pow_pos hp)) 3) h
    rw [powers,if_pos ht]
    cases i with
    | zero => simp
    | succ i =>
      have he : t*p^(i+1) = (t*p)*p^i := by ring
      rw [he] at h ⊢
      exact .tail _ (ih _ _ (by omega) h)

def smallDivs (D : ℕ) : List (ℕ × ℕ) → List ℕ
  | [] => [1]
  | (p,e) :: fs => (smallDivs D fs).flatMap (powers D p e)

theorem mem_smallDivs {D : ℕ} {fs : List (ℕ × ℕ)} (primes : ∀ q ∈ fs, q.1.Prime)
    {t : ℕ} (ht : t ∣ prodPow fs) (bound : t^3 < D) : t ∈ smallDivs D fs := by
  induction fs generalizing t with
  | nil => simpa [prodPow,smallDivs] using ht
  | cons q fs ih =>
    obtain ⟨p,e⟩ := q
    obtain ⟨a,b,ha,hb,rfl⟩ := Nat.dvd_mul.mp ht
    have hp := primes (p,e) (by simp)
    obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow hp).mp ha
    have hb' : b^3 < D := lt_of_le_of_lt
      (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left b (Nat.pow_pos hp.pos)) 3) bound
    refine List.mem_flatMap.mpr ⟨b,ih (fun q hq => primes q (by simp [hq])) hb hb',?_⟩
    rw [Nat.mul_comm] at bound ⊢
    exact mem_powers hp.pos _ _ _ hi bound

def pairs (G d : ℕ) (fs : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  ((smallDivs (G*d^3) fs).filterMap (candidate (G*d^3))).filter (fun p => decide (p.1.Coprime d))

theorem pairs_exact {G d : ℕ} {fs : List (ℕ × ℕ)}
    (primes : ∀ q ∈ fs, q.1.Prime) (product : prodPow fs = G*d^3) {a b : ℕ} :
    (a,b) ∈ pairs G d fs ↔ IsRepresentation (G*d^3) a b ∧ a.Coprime d := by
  simp only [pairs,List.mem_filter,List.mem_filterMap,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨t,_,ht⟩,hc⟩
    unfold candidate at ht
    split at ht
    · dsimp only at ht
      split at ht
      · next h => cases ht; exact ⟨h,hc⟩
      · contradiction
    · contradiction
  · rintro ⟨h,hc⟩
    let t := b-a
    have ht : 0 < t := Nat.sub_pos_of_lt h.2.1
    have hb : a+t=b := by dsimp [t]; omega
    have hf : G*d^3=t*cofactor a t := by
      have he := factor a t
      rw [hb] at he
      exact Nat.add_left_cancel (h.2.2.trans he.symm)
    have hd : t ∣ G*d^3 := ⟨cofactor a t,hf⟩
    have hbnd : t^3 < G*d^3 := by
      rw [hf]
      have hs : t*t < cofactor a t := by
        have ha := h.1
        have hpos : 0 < 3*a*a := by positivity
        unfold cofactor
        omega
      calc
        t^3 = t*(t*t) := by ring
        _ < t*cofactor a t := Nat.mul_lt_mul_of_pos_left hs ht
    exact ⟨⟨t,mem_smallDivs primes (by rwa [product]) hbnd,
      by simp [candidate,Nat.mod_eq_zero_of_dvd hd,firstRoot_exact ht hf,hb,h]⟩,hc⟩

def joined (L R : List (ℕ × ℕ)) : List (ℕ × ℕ × ℕ) :=
  L.flatMap fun p => R.filterMap fun q => if p.2 = q.1 then some (p.1,p.2,q.2) else none

theorem joined_exact {a b c : ℕ} {L R : List (ℕ × ℕ)} :
    (a,b,c) ∈ joined L R ↔ (a,b) ∈ L ∧ (b,c) ∈ R := by
  simp only [joined,List.mem_flatMap,List.mem_filterMap]
  constructor
  · rintro ⟨⟨x,y⟩,hp,⟨u,v⟩,hq,he⟩
    dsimp only at he
    split at he
    · next h => cases Option.some.inj he; subst u; exact ⟨hp,hq⟩
    · contradiction
  · rintro ⟨hp,hq⟩
    exact ⟨(a,b),hp,(b,c),hq,by simp⟩

theorem pair_of_rational {G : ℕ} (hG : 0 < G)
    {d : ℕ} {fs : List (ℕ × ℕ)} (primes : ∀ q ∈ fs, q.1.Prime)
    (product : prodPow fs = G*d^3)
    {x y : ℚ} (hx : 0 < x) (hy : 0 < y)
    (hd : x.den = d) (he : x^3+(G:ℚ)=y^3) :
    (x.num.natAbs,y.num.natAbs) ∈ pairs G d fs := by
  have hg := numerator_gap hx hy he
  rw [hd] at hg
  have ha : 0 < x.num.natAbs := by
    have hn : 0 < (x.num.natAbs : ℚ) := by
      rw [OMA.WitnessTwoShiftBand.scale_num hx]
      positivity
    exact_mod_cast hn
  have hp : 0 < G*d^3 := Nat.mul_pos hG (Nat.pow_pos (hd ▸ x.pos))
  have hb : x.num.natAbs^3 < y.num.natAbs^3 := by omega
  exact (pairs_exact primes product).mpr
    ⟨⟨ha,(Nat.pow_left_strictMono (n := 3) (by decide)).lt_iff_lt.mp hb,hg⟩,hd ▸ x.reduced⟩

theorem no_completion {H J d : ℕ} (hH : 0 < H) (hJ : 0 < J)
    {fs gs : List (ℕ × ℕ)} (pf : ∀ q ∈ fs, q.1.Prime) (pg : ∀ q ∈ gs, q.1.Prime)
    (hf : prodPow fs = H*d^3) (hg : prodPow gs = J*d^3)
    (empty : joined (pairs H d fs) (pairs J d gs) = [])
    {x y z : ℚ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hd : x.den = d) (hxy : x^3+(H:ℚ)=y^3) (hyz : y^3+(J:ℚ)=z^3) : False := by
  have hl := pair_of_rational hH pf hf hx hy hd hxy
  have hr := pair_of_rational hJ pg hg hy hz ((common_denominator hxy).symm.trans hd) hyz
  have h := joined_exact.mpr ⟨hl,hr⟩
  rw [empty] at h
  exact List.not_mem_nil h

structure Case where
  den : ℕ
  fs : List (ℕ × ℕ)
  gs : List (ℕ × ℕ)
  left : List (ℕ × ℕ)
  right : List (ℕ × ℕ)

def sortPairs (P : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  P.mergeSort (fun a b => decide (a.1 ≤ b.1))

def primeCheck (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range (p.sqrt+1)).all (fun n => decide (n < 2 ∨ p % n ≠ 0))

theorem prime_of_check {p : ℕ} (ok : primeCheck p = true) : p.Prime := by
  obtain ⟨h₂,h⟩ := Bool.and_eq_true_iff.mp ok
  refine Nat.prime_def_le_sqrt.mpr ⟨of_decide_eq_true h₂,?_⟩
  intro n hn hs hd
  have h' := of_decide_eq_true (List.all_eq_true.mp h n (List.mem_range.mpr (by omega)))
  exact (h'.resolve_left (by omega)) (Nat.mod_eq_zero_of_dvd hd)

def Check (H J : ℕ) (C : Case) : Prop :=
  ((C.fs ++ C.gs).all (fun q => primeCheck q.1) = true) ∧
  prodPow C.fs = H*C.den^3 ∧ prodPow C.gs = J*C.den^3 ∧
  sortPairs (pairs H C.den C.fs) = C.left ∧
  sortPairs (pairs J C.den C.gs) = C.right ∧
  joined (pairs H C.den C.fs) (pairs J C.den C.gs) = []

instance (H J : ℕ) (C : Case) : Decidable (Check H J C) := by unfold Check; infer_instance

theorem case_excludes {H J : ℕ} (hH : 0 < H) (hJ : 0 < J) {C : Case} (ok : Check H J C)
    {x y z : ℚ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hd : x.den = C.den) (hxy : x^3+(H:ℚ)=y^3) (hyz : y^3+(J:ℚ)=z^3) : False := by
  have p q h := prime_of_check (List.all_eq_true.mp ok.1 q h)
  exact no_completion hH hJ (fun q h => p q (List.mem_append_left _ h))
    (fun q h => p q (List.mem_append_right _ h)) ok.2.1 ok.2.2.1 ok.2.2.2.2.2
    hx hy hz hd hxy hyz

theorem no_completion_on_keys {E : Rows} {H J : ℕ}
    (hH : 0 < H) (hJ : 0 < J) (aligned : Aligned E)
    (he : gap E = (H:ℚ)) (hj : offset E - gap E = (J:ℚ))
    {L : List Case} (scope : ∀ d ∈ allKeys E, d ∈ L.map Case.den)
    (verified : L.all (fun c => decide (Check H J c)) = true)
    {x y z : ℚ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hd : x.den ∈ allKeys E) :
    ¬ ∃ S, (∀ i, ∑ j, grid E (x^3) (y^3) (z^3) i j = S) ∧
      (∀ j, ∑ i, grid E (x^3) (y^3) (z^3) i j = S) := by
  intro hs
  obtain ⟨C,hC,hden⟩ := List.mem_map.mp (scope _ hd)
  have hc := of_decide_eq_true (List.all_eq_true.mp verified C hC)
  have h := (six_sums_iff aligned).mp hs
  rw [hj,he] at h
  exact case_excludes hH hJ hc hx hy hz hden.symm h.1 h.2

end OMA.WitnessComplementaryGapKeys

#print axioms OMA.WitnessComplementaryGapKeys.points_exact
#print axioms OMA.WitnessComplementaryGapKeys.six_sums_iff
#print axioms OMA.WitnessComplementaryGapKeys.keys_exact
#print axioms OMA.WitnessComplementaryGapKeys.pairs_exact
#print axioms OMA.WitnessComplementaryGapKeys.prime_of_check
#print axioms OMA.WitnessComplementaryGapKeys.joined_exact
#print axioms OMA.WitnessComplementaryGapKeys.no_completion
#print axioms OMA.WitnessComplementaryGapKeys.case_excludes
#print axioms OMA.WitnessComplementaryGapKeys.no_completion_on_keys
