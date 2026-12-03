import WholeSquareSexticMixedCredit
import WholeSquareCyclicContent

/-! Prime-power divisibility of the fixed mixed minor, with the private strip depth retained. -/
namespace OMA.SemiMagicCubes.WholeSquareSexticWeightedLocal

open ResearchClaims WholeSquareRunge WholeSquareMixedMinor WholeSquareSexticMixedCredit
open WholeSquareCyclicContent (strip same_axis_coprime transverse_coprime product_eq_content)

private def det (x y : Fin 2 → ℤ) := x 0*y 1-x 1*y 0

private def rebase (g : Grid ℤ) (r u v : I) :=
  det (fun j => step g u j-step g v j) (fun j => step g u j-step g r j)

private theorem rebase_sign (g : Grid ℤ) {r u v : I} (ru : r≠u) (rv : r≠v) (uv : u≠v) :
    rebase g r u v=minor g ∨ rebase g r u v= -minor g := by
  fin_cases r <;> fin_cases u <;> fin_cases v <;> try contradiction
  all_goals first
    | left; simp [rebase,det,step,minor,m]; ring; done
    | right; simp [rebase,det,step,minor,m]; ring

private theorem rebase_credit (g : Grid ℤ) {r u v : I} (ru : r≠u) (rv : r≠v) (uv : u≠v)
    {A B C : ℤ} (deep : ∀ j, A ∣ C*(step g u j-step g v j))
    (shallow : ∀ j, B ∣ step g u j-step g r j) : A*B ∣ C*minor g := by
  have eq : C*rebase g r u v=
      (C*(step g u 0-step g v 0))*(step g u 1-step g r 1)-
      (C*(step g u 1-step g v 1))*(step g u 0-step g r 0) := by
    unfold rebase det
    ring
  have d : A*B ∣ C*rebase g r u v := eq ▸
    dvd_sub (mul_dvd_mul (deep 0) (shallow 1)) (mul_dvd_mul (deep 1) (shallow 0))
  rcases rebase_sign g ru rv uv with h | h
  · rwa [h] at d
  · rwa [h,mul_neg,dvd_neg] at d

theorem strip_dvd_minor (g : Grid ℤ) (r : I) :
    (WholeSquareCyclicContent.strip g r:ℤ) ∣ minor g := by
  let u := leftCol r
  let v := rightCol r
  have ru : r≠u := by dsimp [u]; fin_cases r <;> decide
  have rv : r≠v := by dsimp [v]; fin_cases r <;> decide
  have uv : u≠v := by dsimp [u,v]; fin_cases r <;> decide
  have d := (WholeSquareCyclicContent.strip_iff g r _).mp dvd_rfl
  have steps (i : I) (ne : i≠r) (j : Fin 2) :
      (WholeSquareCyclicContent.strip g r:ℤ) ∣ step g i j :=
    dvd_sub (d i j.succ ne) (d i j.castSucc ne)
  have out := rebase_credit g ru rv uv (B:=1) (C:=1)
    (fun j => by simpa using dvd_sub (steps u ru.symm j) (steps v rv.symm j))
    (fun _ => one_dvd _)
  simpa using out

theorem minor_flip (g : Grid ℤ) : minor (fun i j => g j i)=minor g := by
  simp [minor,m]
  ring

theorem strips_dvd_minor {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g) :
    (WholeSquareCanonicalFibres.content g:ℤ) ∣ minor g := by
  let t := fun i j => g j i
  let S : Sum I I → ℕ := Sum.elim (strip g) (strip t)
  have tp : PrimitiveRoots.Primitive t := fun p hp d => prim p hp (fun i j => d j i)
  have cop : Pairwise fun i j => (S i).Coprime (S j) := by
    intro i j ij
    cases i with
    | inl i =>
      cases j with
      | inl j => exact same_axis_coprime prim (fun h => ij (congrArg Sum.inl h))
      | inr j => exact transverse_coprime hg prim i j
    | inr i =>
      cases j with
      | inl j => exact (transverse_coprime hg prim j i).symm
      | inr j => exact same_axis_coprime tp (fun h => ij (congrArg Sum.inr h))
  have d (i : Sum I I) : (S i:ℤ) ∣ minor g := by
    cases i with
    | inl i => exact strip_dvd_minor g i
    | inr j => rw [←minor_flip g]; exact strip_dvd_minor t j
  have all : (∏ i : Sum I I, (S i:ℤ)) ∣ minor g := Finset.prod_dvd_of_coprime
    (fun i _ j _ ij => (cop ij).isCoprime) (fun i _ => d i)
  have e : (∏ i : Sum I I, (S i:ℤ)) = (WholeSquareCanonicalFibres.content g:ℤ) := by
    rw [←product_eq_content hg prim,Fintype.prod_sum_type,Nat.cast_mul,Nat.cast_prod,Nat.cast_prod]
    rfl
  rwa [e] at all

/-- At an active overlap prime, the marked row is divisible by p^(k+f),
and the two other rows have exact depths zero and f. -/
structure Profile (g : Grid ℤ) (p : ℕ) (r : I) (k f : ℕ) where
  u : I
  v : I
  ru : r≠u
  rv : r≠v
  uv : u≠v
  a : I → ℤ
  b : I → ℤ
  rowA : ∀ j, g u j=a j
  rowB : ∀ j, g v j=(p:ℤ)^f*b j
  mark : ∀ j, (p:ℤ)^(k+f) ∣ g r j
  aUnit : ∀ j, ¬ (p:ℤ) ∣ a j
  bUnit : ∀ j, ¬ (p:ℤ) ∣ b j

namespace Profile

variable {g : Grid ℤ} {p : ℕ} {r : I} {k f : ℕ}
variable (Q : Profile g p r k f)

theorem a_cube (hg : SortedRootGrid g) (j l : I) :
    (p:ℤ)^(3*(k+f)) ∣ (Q.a l)^3-(Q.a j)^3 := by
  rw [show (Q.a l)^3-(Q.a j)^3=(g r l)^3-(g r j)^3 by
    rw [←Q.rowA,←Q.rowA]
    have h := AxialSearch.rectangle hg Q.u r l j
    linear_combination h]
  rw [mul_comm 3, pow_mul]
  exact dvd_sub (pow_dvd_pow_of_dvd (Q.mark l) 3) (pow_dvd_pow_of_dvd (Q.mark j) 3)

theorem b_cube (hg : SortedRootGrid g) (hp : p.Prime) (j l : I) :
    (p:ℤ)^(3*k) ∣ (Q.b l)^3-(Q.b j)^3 := by
  apply (mul_dvd_mul_iff_left (pow_ne_zero (3*f) (by exact_mod_cast hp.ne_zero : (p:ℤ)≠0))).mp
  have h : (p:ℤ)^(3*(k+f)) ∣ (g r l)^3-(g r j)^3 := by
    rw [mul_comm 3,pow_mul]
    exact dvd_sub (pow_dvd_pow_of_dvd (Q.mark l) 3) (pow_dvd_pow_of_dvd (Q.mark j) 3)
  have e := AxialSearch.rectangle hg Q.v r l j
  rw [Q.rowB,Q.rowB] at e
  rw [show 3*(k+f)=3*f+3*k by omega,pow_add] at h
  rw [mul_pow,mul_pow,←pow_mul,mul_comm f 3] at e
  have eq : (p:ℤ)^(3*f)*(Q.b l^3-Q.b j^3)=(g r l)^3-(g r j)^3 := by
    linear_combination e
  rw [eq]
  exact h

theorem stepA (j : Fin 2) : step g Q.u j=Q.a j.succ-Q.a j.castSucc := by
  unfold step
  rw [Q.rowA,Q.rowA]

theorem stepB (j : Fin 2) : step g Q.v j=(p:ℤ)^f*(Q.b j.succ-Q.b j.castSucc) := by
  unfold step
  rw [Q.rowB,Q.rowB,mul_sub]

include Q in
theorem stepMarked (j : Fin 2) : (p:ℤ)^(k+f) ∣ step g r j :=
  dvd_sub (Q.mark _) (Q.mark _)

end Profile

private theorem pow_dvd_of_three_mul {p n : ℕ} (hp : p.Prime) {x : ℤ}
    (h : (p:ℤ)^(n+1) ∣ 3*x) : (p:ℤ)^n ∣ x := by
  by_cases e : p=3
  · subst p
    obtain ⟨z,hz⟩ := h
    refine ⟨z,mul_left_cancel₀ (by decide : (3:ℤ)≠0) ?_⟩
    rw [pow_succ'] at hz
    linear_combination hz
  · have c := ((Nat.coprime_primes hp Nat.prime_three).mpr e).isCoprime.pow_left (m:=n)
    exact c.dvd_of_dvd_mul_left ((pow_dvd_pow _ (Nat.le_succ n)).trans h)

theorem nonsplit_lift {p n : ℕ} (hp : p.Prime) (ns : p%3≠1) {x y : ℤ}
    (ux : ¬ (p:ℤ)∣x) (uy : ¬ (p:ℤ)∣y) (cube : (p:ℤ)^(3*n) ∣ x^3-y^3) :
    (p:ℤ)^(3*n) ∣ 3*(x-y) := by
  let D := p^n
  have cs := OneGapDenominator.cN_spec D
  have cm : (OneGapDenominator.cN D:ℤ)*(D^3/OneGapDenominator.cN D:ℕ)=(D:ℤ)^3 := by
    exact_mod_cast cs.1
  have lift := OneGapDenominator.inert_dvd (I:=D)
    (fun q hq hqD => by
      have qp := hq.dvd_of_dvd_pow (by simpa only [D] using hqD)
      have := (Nat.prime_dvd_prime_iff_eq hq hp).mp qp
      simpa only [this] using ns)
    (fun q hq hqD => by
      have qp := hq.dvd_of_dvd_pow (by simpa only [D] using hqD)
      have := (Nat.prime_dvd_prime_iff_eq hq hp).mp qp
      simpa only [this] using And.intro ux uy)
    (by simpa only [D,Nat.cast_pow,←pow_mul,mul_comm n 3] using cube) cm cs.2.2
  have d3 : (OneGapDenominator.cN D:ℤ)∣3 := by
    rcases cs.2.2 with ⟨e,_⟩|⟨e,_⟩ <;> simp [e]
  rw [show (p:ℤ)^(3*n)=(D:ℤ)^3 by simp [D, ←pow_mul, mul_comm 3 n],←cm]
  exact mul_dvd_mul d3 lift

def flat (p : ℕ) (a : I → ℤ) : Prop :=
  ∀ j l, (p:ℤ) ∣ a l-a j

def agrees (p : ℕ) (a b : I → ℤ) (j l : I) : Prop :=
  (p:ℤ) ∣ b l*a j-b j*a l

/-- Fourth-power credit plus twice the private depth, with the single
global factor 3 accounting for the ramified prime. -/
theorem ordinary_credit {g : Grid ℤ} (hg : SortedRootGrid g) {p : ℕ} (hp : p.Prime)
    {r : I} {k f : ℕ} (kn : 0<k) (Q : Profile g p r k f)
    (case : p%3≠1 ∨ (p≠3 ∧ flat p Q.a ∧ flat p Q.b)) :
    (p:ℤ)^(4*k+2*f) ∣ 3*minor g := by
  have lift {n : ℕ} {a : I → ℤ} (au : ∀ j, ¬ (p:ℤ)∣a j)
      (ac : ∀ j l, (p:ℤ)^(3*n)∣a l^3-a j^3)
      (fl : p%3≠1 ∨ (p≠3 ∧ flat p a)) (j l : I) :
      (p:ℤ)^(3*n)∣3*(a l-a j) := by
    rcases fl with ns | ⟨h3,fa⟩
    · exact nonsplit_lift hp ns (au l) (au j) (ac j l)
    · exact ((WholeSquareSexticCrossOverlap.corner_phase_factors hp h3 (au l) (ac j l)).1
        (fa j l)).mul_left _
  have ua (j : Fin 2) : (p:ℤ)^(3*(k+f)) ∣ 3*step g Q.u j := by
    rw [Q.stepA]
    exact lift Q.aUnit (Q.a_cube hg) (case.imp id (fun ⟨h,a,_⟩ => ⟨h,a⟩)) _ _
  have vb (j : Fin 2) : (p:ℤ)^(3*k+f) ∣ 3*step g Q.v j := by
    rw [Q.stepB, pow_add,show 3*((p:ℤ)^f*(Q.b j.succ-Q.b j.castSucc))=
      (3*(Q.b j.succ-Q.b j.castSucc))*(p:ℤ)^f by ring]
    exact mul_dvd_mul (lift Q.bUnit (Q.b_cube hg hp) (case.imp id (fun ⟨h,_,b⟩ => ⟨h,b⟩)) _ _) dvd_rfl
  have deep (j : Fin 2) : (p:ℤ)^(3*k+f) ∣ 3*(step g Q.u j-step g Q.v j) := by
    rw [mul_sub]
    exact dvd_sub ((pow_dvd_pow _ (by omega : 3*k+f≤3*(k+f))).trans (ua j)) (vb j)
  have shallow (j : Fin 2) : (p:ℤ)^(k+f) ∣ step g Q.u j-step g r j :=
    dvd_sub (pow_dvd_of_three_mul hp ((pow_dvd_pow _ (by omega : k+f+1≤3*(k+f))).trans (ua j)))
      (Q.stepMarked j)
  have d := rebase_credit g Q.ru Q.rv Q.uv deep shallow
  rwa [←pow_add,show 3*k+f+(k+f)=4*k+2*f by omega] at d

/-- Exact agreement on a pair lifts for its cross products, after
removing the individual row depths. -/
theorem pair_cube {g : Grid ℤ} (hg : SortedRootGrid g) {p : ℕ} (hp : p.Prime)
    {r : I} {k f : ℕ} (Q : Profile g p r k f) (j l : I) :
    (p:ℤ)^(3*k) ∣ (Q.b l*Q.a j)^3-(Q.b j*Q.a l)^3 := by
  rw [show (Q.b l*Q.a j)^3-(Q.b j*Q.a l)^3=
        (Q.b l^3-Q.b j^3)*Q.a j^3-(Q.a l^3-Q.a j^3)*Q.b j^3 by ring]
  exact dvd_sub ((Q.b_cube hg hp j l).mul_right _)
    (((pow_dvd_pow _ (by omega : 3*k≤3*(k+f))).trans (Q.a_cube hg j l)).mul_right _)

private theorem unit_coprime {p : ℕ} (hp : p.Prime) {x : ℤ} (h : ¬ (p:ℤ)∣x) :
    IsCoprime (p:ℤ) x := (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr h

/-- One full overlap power is credited on top of the strip depth
when either row is flat, or when their relative phase agrees everywhere. -/
theorem one_power_credit {g : Grid ℤ} (hg : SortedRootGrid g) {p : ℕ} (hp : p.Prime)
    (h3 : p≠3) {r : I} {k f : ℕ} (Q : Profile g p r k f)
    (case : flat p Q.a ∨ flat p Q.b ∨ ∀ j l, agrees p Q.a Q.b j l) :
    (p:ℤ)^(k+f) ∣ minor g := by
  let D := (p:ℤ)^(k+f)
  rcases case with fa | fb | rel
  · have d (j : Fin 2) : D ∣ step g Q.u j := by
      rw [Q.stepA]
      exact (pow_dvd_pow _ (by omega : k+f≤3*(k+f))).trans
        ((WholeSquareSexticCrossOverlap.corner_phase_factors hp h3 (Q.aUnit j.succ)
          (Q.a_cube hg _ _)).1 (fa _ _))
    simpa using rebase_credit g Q.ru Q.rv Q.uv (A:=1) (C:=1) (fun _ => one_dvd _)
      (fun j => dvd_sub (d j) (Q.stepMarked j))
  · have d (j : Fin 2) : D ∣ step g Q.v j := by
      rw [Q.stepB]
      unfold D
      rw [pow_add,mul_comm ((p:ℤ)^k)]
      exact mul_dvd_mul dvd_rfl ((pow_dvd_pow _ (by omega : k≤3*k)).trans
        ((WholeSquareSexticCrossOverlap.corner_phase_factors hp h3 (Q.bUnit j.succ)
          (Q.b_cube hg hp _ _)).1 (fb _ _)))
    simpa using rebase_credit g Q.rv Q.ru Q.uv.symm (A:=1) (C:=1) (fun _ => one_dvd _)
      (fun j => dvd_sub (d j) (Q.stepMarked j))
  · let P := (p:ℤ)^(3*k)
    have co : IsCoprime P (Q.a 0) := (unit_coprime hp (Q.aUnit 0)).pow_left
    obtain ⟨x,y,hxy⟩ := co
    let c := y*Q.b 0
    have root (j : I) : P ∣ Q.b j-c*Q.a j := by
      have unit : ¬ (p:ℤ) ∣ Q.b j*Q.a 0 :=
        fun d => ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd d).elim (Q.bUnit j) (Q.aUnit 0)
      have cross := (WholeSquareSexticCrossOverlap.corner_phase_factors hp h3 unit
        (pair_cube hg hp Q 0 j)).1 (rel 0 j)
      rw [show Q.b j-c*Q.a j=y*(Q.b j*Q.a 0-Q.b 0*Q.a j)+P*(x*Q.b j) by
        dsimp [c]; linear_combination -Q.b j*hxy]
      exact dvd_add (cross.mul_left _) (dvd_mul_right _ _)
    let t := (p:ℤ)^f*c
    have prop (j : Fin 2) : D ∣ step g Q.v j-t*step g Q.u j := by
      have h := dvd_sub (root j.succ) (root j.castSucc)
      have h' := mul_dvd_mul (dvd_refl ((p:ℤ)^f)) h
      rw [show step g Q.v j-t*step g Q.u j=(p:ℤ)^f*
          ((Q.b j.succ-c*Q.a j.succ)-(Q.b j.castSucc-c*Q.a j.castSucc)) by
        rw [Q.stepA,Q.stepB]; dsimp [t]; ring]
      change (p:ℤ)^(k+f) ∣ _
      rw [pow_add,mul_comm ((p:ℤ)^k)]
      exact (mul_dvd_mul dvd_rfl (pow_dvd_pow _ (by omega : k≤3*k))).trans h'
    let s (j : Fin 2) := step g Q.u j-step g r j
    let d (j : Fin 2) := -(step g Q.v j-t*step g Q.u j)+(1-t)*step g r j
    have dd (j : Fin 2) : D ∣ d j :=
      dvd_add (dvd_neg.mpr (prop j)) ((Q.stepMarked j).mul_left _)
    have rb : rebase g r Q.u Q.v=d 0*s 1-d 1*s 0 := by
      dsimp [rebase,det,d,s]
      ring
    have out : D ∣ rebase g r Q.u Q.v := rb ▸ dvd_sub ((dd 0).mul_right _) ((dd 1).mul_right _)
    rcases rebase_sign g Q.ru Q.rv Q.uv with h | h
    · rwa [h] at out
    · rwa [h,dvd_neg] at out

#print axioms strip_dvd_minor
#print axioms strips_dvd_minor
#print axioms ordinary_credit
#print axioms pair_cube
#print axioms one_power_credit

end OMA.SemiMagicCubes.WholeSquareSexticWeightedLocal
