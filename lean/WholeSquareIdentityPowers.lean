import WholeSquareIdentityHesse

/-! Removing fourth powers from the binary cubic and squares from the cyclic
sum denominator. The resultant controls the numerator of the resulting twist. -/
namespace OMA.SemiMagicCubes.WholeSquareIdentityPowers
open ResearchClaims WholeSquarePrimitiveFiniteness WholeSquareIdentityHesse

def lin (m n a b : ℤ) := n*a+m*b
def cub (m n a b : ℤ) := -n*a^3+3*m*a^2*b-4*n*b^3
def bad (m n : ℤ) := 12*n*(m^3-n^3)

theorem resultant (m n a b : ℤ) :
    n^2*cub m n a b + lin m n a b*(n*a-2*m*b)^2 = 4*(m^3-n^3)*b^3 := by
  unfold lin cub
  ring

theorem cleared_square {m n a b : ℤ} {y : ℚ} (nn : n≠0) (bn : b≠0)
    (hy : y^2=quartic ((m:ℚ)/n) ((a:ℚ)/b)) :
    IsSquare (lin m n a b*(3*cub m n a b)) := by
  apply Rat.isSquare_intCast_iff.mp
  refine ⟨(n:ℚ)*(b:ℚ)^2*y,?_⟩
  have hn : (n:ℚ)≠0 := by exact_mod_cast nn
  have hb : (b:ℚ)≠0 := by exact_mod_cast bn
  unfold quartic at hy
  field_simp [hn,hb] at hy
  unfold lin cub
  push_cast
  linear_combination -hy

theorem common_prime {p : ℕ} (hp : p.Prime) {m n a b : ℤ}
    (co : IsCoprime a b) (ph : (p:ℤ) ∣ lin m n a b) (pf : (p:ℤ) ∣ 3*cub m n a b) :
    (p:ℤ) ∣ bad m n := by
  have pr := Nat.prime_iff_prime_int.mp hp
  rcases pr.dvd_or_dvd pf with d|d
  · exact d.trans ⟨4*n*(m^3-n^3),by unfold bad; ring⟩
  have z : (p:ℤ) ∣ 4*(m^3-n^3)*b^3 := by
    rw [←resultant m n a b]
    exact dvd_add (dvd_mul_of_dvd_right d _) (ph.mul_right _)
  rcases pr.dvd_or_dvd z with c|bp
  · exact c.trans ⟨3*n,by unfold bad; ring⟩
  have pb := pr.dvd_of_dvd_pow bp
  have pa : (p:ℤ) ∣ n*a := by
    simpa only [lin,add_sub_cancel_right] using dvd_sub ph (dvd_mul_of_dvd_right pb m)
  rcases pr.dvd_or_dvd pa with dn|da
  · exact dn.trans ⟨12*(m^3-n^3),by unfold bad; ring⟩
  exact False.elim (pr.not_isUnit (co.isUnit_of_dvd' da pb))

private theorem odd_requires_other {p : ℕ} {h f : ℤ} (odd : Odd (h.natAbs.factorization p))
    (sq : IsSquare (h*f)) : (p:ℤ) ∣ f := by
  by_contra nf
  have fn : f≠0 := fun e => nf (e ▸ dvd_zero _)
  have hn : h≠0 := by rintro rfl; simp at odd
  obtain ⟨z,hz⟩ := sq
  have e : h.natAbs*f.natAbs=z.natAbs^2 := by
    simpa only [Int.natAbs_mul,pow_two] using congrArg Int.natAbs hz
  have v := congrArg (fun t : ℕ => t.factorization p) e
  have no : ¬p ∣ f.natAbs := fun d => nf (Int.natCast_dvd.mpr d)
  simp only [Nat.factorization_mul (Int.natAbs_ne_zero.mpr hn) (Int.natAbs_ne_zero.mpr fn),
    Finsupp.add_apply,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,
    Nat.factorization_eq_zero_of_not_dvd no,add_zero] at v
  obtain ⟨k,hk⟩ := odd
  omega

theorem numerator_class {m n a b : ℤ} (co : IsCoprime a b) (bn : bad m n≠0)
    (hp : 0<lin m n a b) (sq : IsSquare (lin m n a b*(3*cub m n a b))) :
    ∃ c v : ℕ, c ∈ (bad m n).natAbs.divisors ∧ 0<c ∧ 0<v ∧
      lin m n a b=(v:ℤ)^2*(c:ℤ) := by
  have hn := Int.natAbs_pos.mpr hp.ne'
  obtain ⟨c,v,cp,vp,e,sf⟩ := Nat.sq_mul_squarefree_of_pos hn
  have bn' := Int.natAbs_ne_zero.mpr bn
  have div : c ∣ (bad m n).natAbs := by
    rw [←Nat.prod_primeFactors_of_squarefree sf,Nat.prod_primeFactors_dvd_iff bn']
    intro p pm
    obtain ⟨pr,pc,_⟩ := Nat.mem_primeFactors.mp pm
    have hc := pr.factorization_pos_of_dvd cp.ne' pc
    have hi := sf.natFactorization_le_one p
    have oh : Odd ((lin m n a b).natAbs.factorization p) := by
      rw [←e,Nat.factorization_mul (pow_ne_zero _ vp.ne') cp.ne',Finsupp.add_apply,
        Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
      exact ⟨v.factorization p,by omega⟩
    have pd : p ∣ (lin m n a b).natAbs := by rw [←e]; exact dvd_mul_of_dvd_right pc _
    have bound := common_prime pr co (Int.natCast_dvd.mpr pd) (odd_requires_other oh sq)
    exact (Nat.mem_primeFactors_of_ne_zero bn').mpr ⟨pr,Int.natCast_dvd.mp bound⟩
  refine ⟨c,v,Nat.mem_divisors.mpr ⟨div,bn'⟩,cp,vp,?_⟩
  have ee := congrArg (fun z : ℕ => (z:ℤ)) e
  simpa only [Int.natCast_mul,Int.natCast_pow,Int.natCast_natAbs,abs_of_pos hp] using ee.symm

def fibre (t c : ℚ) : Set (ℚ × ℚ) := {s |
  s.2^2=3*c*(-(c*s.1^2-t)^3+3*t*(c*s.1^2-t)^2-4)}

theorem sextic_lift {t w y c s : ℚ} (sn : s≠0) (hy : y^2=quartic t w)
    (tw : w+t=c*s^2) : (s,y/s) ∈ fibre t c := by
  have e : w=c*s^2-t := by linarith
  change (y/s)^2=_
  rw [div_pow,div_eq_iff (pow_ne_zero _ sn),←e]
  unfold quartic at hy
  rw [tw] at hy
  linear_combination hy

/-- A fixed fourth-power cofactor gives the hyperbolic signature (3,3,4). -/
theorem hyperbolic : (1/3:ℚ)+1/3+1/4<1 ∧ (1/3:ℚ)+1/3+1/3=1 := by norm_num

/-- Exact second-order factor at the repeated-row specialization. -/
theorem hesse_tangent {K : Type*} [CommRing K] (t a b c : K) :
    2*((1+t*a)^3+(1+t*b)^3+(1+t*c)^3-3*(1+t*a)*(1+t*b)*(1+t*c)) =
    t^2*(3+t*(a+b+c))*((a-b)^2+(b-c)^2+(c-a)^2) := by ring

def squareDen (B : ℕ) (w : ℚ) := ∃ e s : ℕ, 0<e ∧ e≤B ∧ w.den=e*s^2
def twistCap (t : ℚ) (B : ℕ) := (bad t.num t.den).natAbs*t.den*B

theorem twist_menu {t w y : ℚ} (tp : 1<t) (wp : 0<w) (hy : y^2=quartic t w)
    {B : ℕ} (limit : squareDen B w) :
    ∃ c : ℕ, 0<c ∧ c≤twistCap t B ∧ ∃ s : ℚ, s≠0 ∧ w+t=(c:ℚ)*s^2 := by
  have tn : (0:ℤ)<t.den := by exact_mod_cast t.den_pos
  have wn : (0:ℤ)<w.den := by exact_mod_cast w.den_pos
  have tnq : (0:ℚ)<t.den := by exact_mod_cast t.den_pos
  have lt : (t.den:ℤ)<t.num := by
    have h := mul_lt_mul_of_pos_right tp tnq
    rw [one_mul,Rat.mul_den_eq_num] at h
    exact_mod_cast h
  have bp : 0<bad t.num t.den :=
    mul_pos (mul_pos (by decide) tn) (sub_pos.mpr ((Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)) lt))
  have hp : 0<lin t.num t.den w.num w.den :=
    add_pos (mul_pos tn (Rat.num_pos.mpr wp)) (mul_pos (tn.trans lt) wn)
  have sq := cleared_square (m:=t.num) (n:=(t.den:ℤ)) (a:=w.num) (b:=(w.den:ℤ))
    tn.ne' wn.ne' (y:=y) (by simpa only [Int.cast_natCast,Rat.num_div_den] using hy)
  obtain ⟨a,v,div,ap,vp,eq⟩ := numerator_class (Rat.isCoprime_num_den w) bp.ne' hp sq
  obtain ⟨e,h,ep,eb,ws⟩ := limit
  have hn : h≠0 := by intro z; simp [z] at ws
  have lbound := Nat.le_of_dvd (Int.natAbs_pos.mpr bp.ne') (Nat.mem_divisors.mp div).1
  refine ⟨a*t.den*e,by positivity, Nat.mul_le_mul (Nat.mul_le_mul_right _ lbound) eb,
    (v:ℚ)/((t.den:ℚ)*e*h),by positivity,?_⟩
  have hlin : (w+t)*((t.den:ℚ)*w.den)=(v:ℚ)^2*a := by
    calc _ = (t.den:ℚ)*(w*(w.den:ℚ))+(t*(t.den:ℚ))*(w.den:ℚ) := by ring
         _ = _ := by rw [Rat.mul_den_eq_num,Rat.mul_den_eq_num]; exact_mod_cast eq
  have ds : (w.den:ℚ)=(e:ℚ)*h^2 := by exact_mod_cast ws
  rw [ds] at hlin
  push_cast
  field_simp
  first | linear_combination (t.den:ℚ)*(e:ℚ)*hlin | nlinarith only [hlin]

def sexticPair (t c : ℚ) (z : Pair) : Pair :=
  let w := c*z.1^2-t
  let delta := z.1*z.2/(3*(w+t))
  ((w+delta)/2,(w-delta)/2)

/-- External Faltings input for the smooth genus-two hyperelliptic model. -/
def SexticFinite := ∀ t c : ℚ, 1<t → 0<c → (fibre t c).Finite
def powerPairs (t : ℚ) (B : ℕ) : Set Pair := {x |
  0<x.1 ∧ 0<x.2 ∧ parameter x=t ∧ squareDen B (x.1+x.2)}

theorem finite_power_pairs (F : SexticFinite) {t : ℚ} (tp : 1<t) (B : ℕ) :
    (powerPairs t B).Finite := by
  let C := Set.Icc (1:ℕ) (twistCap t B)
  have f : (⋃ c ∈ C, sexticPair t c '' fibre t c).Finite := by
    apply (Set.finite_Icc _ _).biUnion
    intro c hc
    have cp : 0<c := hc.1
    exact (F t c tp (by exact_mod_cast cp)).image _
  apply f.subset
  rintro x ⟨up,vp,par,den⟩
  let w := x.1+x.2
  let y := 3*(w+t)*(x.1-x.2)
  have h : y^2=quartic t w := by
    apply sum_quartic
    unfold parameter at par
    have z := (div_eq_iff (show 3*x.1*x.2≠0 by positivity)).mp par
    linear_combination z
  have wp : 0<w := add_pos up vp
  obtain ⟨c,cp,cb,s,sn,eq⟩ := twist_menu tp wp h den
  refine Set.mem_iUnion₂.mpr ⟨c,⟨cp,cb⟩,(s,y/s),sextic_lift sn h eq,?_⟩
  have wt : w+t≠0 := (add_pos wp (by linarith)).ne'
  have sub : (c:ℚ)*s^2-t=w := by linarith
  have delta : s*(y/s)/(3*(w+t))=x.1-x.2 := by dsimp only [y]; field_simp [wt,sn]
  apply Prod.ext
  · change (((c:ℚ)*s^2-t)+s*(y/s)/(3*((c:ℚ)*s^2-t+t)))/2=x.1
    rw [sub,delta]; dsimp [w]; ring
  · change (((c:ℚ)*s^2-t)-s*(y/s)/(3*((c:ℚ)*s^2-t+t)))/2=x.2
    rw [sub,delta]; dsimp [w]; ring

def quarticParameter (c : ℕ) : Set ℚ := {t |
  1<t ∧ ∃ z : ℤ, t.num^3-(t.den:ℤ)^3=(c:ℤ)*z^4}
/-- External Darmon–Granville input, applied to the reduced pair of t. -/
def DarmonGranville := ∀ c : ℕ, 0<c → (quarticParameter c).Finite

theorem power_finiteness (DG : DarmonGranville) (F : SexticFinite)
    (g10 : CompanionFinite) (g82 : TransversalFinite) (B : ℕ) :
    {g ∈ candidates | (∃ c : ℕ, 0<c ∧ c≤B ∧ parameter (evenKey g) ∈ quarticParameter c) ∧
      squareDen B ((evenKey g).1+(evenKey g).2)}.Finite := by
  let menu := ⋃ c ∈ Set.Icc (1:ℕ) B, quarticParameter c
  have fmenu : menu.Finite := (Set.finite_Icc _ _).biUnion (fun c hc => DG c hc.1)
  let full (x : Pair) := ⋃ z ∈ companions x,
    {g ∈ candidates | evenKey g=x ∧ oddKey g=z}
  have fin : (⋃ t ∈ menu, ⋃ x ∈ powerPairs t B, full x).Finite := by
    apply fmenu.biUnion
    intro t ht
    obtain ⟨c,_,qt⟩ := Set.mem_iUnion₂.mp ht
    have tp : 1<t := qt.1
    apply (finite_power_pairs F tp B).biUnion
    intro x hx
    apply (g10 x hx.1 hx.2.1 (hx.2.2.1.symm ▸ tp)).biUnion
    exact fun z _ => g82 x z
  apply fin.subset
  rintro g ⟨hg,⟨c,cp,cb,shape⟩,den⟩
  obtain ⟨u,v,_,odd⟩ := key_equations hg
  exact Set.mem_iUnion₂.mpr ⟨_,Set.mem_iUnion₂.mpr ⟨c,⟨cp,cb⟩,shape⟩,
    Set.mem_iUnion₂.mpr ⟨_,⟨u,v,rfl,den⟩,Set.mem_iUnion₂.mpr ⟨_,odd,hg,rfl,rfl⟩⟩⟩

#print axioms twist_menu
#print axioms finite_power_pairs
#print axioms power_finiteness
#print axioms resultant
#print axioms cleared_square
#print axioms common_prime
#print axioms numerator_class
#print axioms sextic_lift
#print axioms hyperbolic
#print axioms hesse_tangent
end OMA.SemiMagicCubes.WholeSquareIdentityPowers
