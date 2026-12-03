import WholeSquareSexticFormalPullback
import Mathlib.Analysis.Normed.Group.Ultra

/-! Concrete rational marked divisors, their two elliptic pushforwards, and the
standard local elliptic logarithm input on each integral Weierstrass model. -/
namespace OMA.SemiMagicCubes.WholeSquareSexticDivisorLog
universe u
open WholeSquareSexticEllipticMark WholeSquareSexticFormalPullback WholeSquareSexticLogSeries
open WholeSquareSexticLogRank PowerSeries
open scoped Classical

structure RationalChart (h k : ℤ) where
  s : ℚ
  t : ℚ
  eqn : t^2+((h:ℚ)*s^3-1)*t-(k:ℚ)*s^3=0

def fromRoots {h k : ℤ} {x y z : ℚ} (xn : x≠0) (yn : y≠0) (_zn : z≠0)
    (hy : y^3=x^3+h) (hz : z^3=x^3+k) : RationalChart h k where
  s := z/(x*y)
  t := x^3*(z/(x*y))^3
  eqn := by
    let s := z/(x*y)
    have core : x^3*(x^3+(h:ℚ))*s^3=x^3+k := by
      dsimp [s]; rw [←hy,←hz,div_pow,mul_pow]; field_simp [xn,yn]
    change (x^3*s^3)^2+((h:ℚ)*s^3-1)*(x^3*s^3)-(k:ℚ)*s^3=0
    linear_combination s^3*core

section Divisors
variable {K : Type*} [Field K] [CharZero K] {h k : ℤ} {a b d : K}

structure Pair (h k : ℤ) (a b : K) extends RationalChart h k where
  left_reg : 1+a*(s:K)≠0
  right_reg : 1+b*(s:K)≠0

def atRoot (P : RationalChart h k) (ah : a^3=(h:K)) (ak : a^3+d=(k:K))
    (reg : 1+a*(P.s:K)≠0) : Chart a d where
  s := P.s
  t := P.t
  regular := reg
  eqn := by rw [ak,ah]; exact_mod_cast P.eqn

noncomputable def pairMark (ah : a^3=(h:K)) (ak : a^3+d=(k:K))
    (bh : b^3=(h:K)) (bk : b^3+d=(k:K)) (dn : d≠0) (kn : (k:K)≠0)
    (P : Pair h k a b) : (E a d).Point × (E b d).Point :=
  (mark dn (ak.trans_ne kn) (atRoot P.toRationalChart ah ak P.left_reg),
   mark dn (bk.trans_ne kn) (atRoot P.toRationalChart bh bk P.right_reg))

/-- The basis element indexed by P represents the rational divisor P-infinity. -/
noncomputable def push (ah : a^3=(h:K)) (ak : a^3+d=(k:K))
    (bh : b^3=(h:K)) (bk : b^3+d=(k:K)) (dn : d≠0) (kn : (k:K)≠0) :
    FreeAbelianGroup (Pair h k a b) →+ (E a d).Point × (E b d).Point :=
  FreeAbelianGroup.lift (pairMark ah ak bh bk dn kn)

/-- Any chosen subgroup of principal relations killed by the two pushforwards
has a concrete induced map on the quotient. -/
noncomputable def divisorMap (ah : a^3=(h:K)) (ak : a^3+d=(k:K))
    (bh : b^3=(h:K)) (bk : b^3+d=(k:K)) (dn : d≠0) (kn : (k:K)≠0)
    (R : AddSubgroup (FreeAbelianGroup (Pair h k a b)))
    (principal : R≤(push ah ak bh bk dn kn).ker) :
    (FreeAbelianGroup (Pair h k a b) ⧸ R) →+ (E a d).Point × (E b d).Point :=
  QuotientAddGroup.lift R (push ah ak bh bk dn kn) principal

theorem divisorMap_mark (ah : a^3=(h:K)) (ak : a^3+d=(k:K))
    (bh : b^3=(h:K)) (bk : b^3+d=(k:K)) (dn : d≠0) (kn : (k:K)≠0)
    (R : AddSubgroup (FreeAbelianGroup (Pair h k a b)))
    (principal : R≤(push ah ak bh bk dn kn).ker) (P : Pair h k a b) :
    divisorMap ah ak bh bk dn kn R principal (QuotientAddGroup.mk' R (FreeAbelianGroup.of P))
      =pairMark ah ak bh bk dn kn P := by
  simp [divisorMap,push]

end Divisors

section Local
variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [CharZero K]

noncomputable def block (L : PowerSeries K) (y : K) (n : ℕ) :=
  coeff (3*n+1) L*y^(3*n+1)+coeff (3*n+2) L*y^(3*n+2)+coeff (3*n+3) L*y^(3*n+3)

/-- Standard Weierstrass log theorem in the coordinate Z=s/(1+a*s)^2.
This signature contains no sextic point, Jacobian or chosen pair of marks. -/
structure ModelLog (a d : K) where
  hom : (E a d).Point →+ K
  F : PowerSeries K
  standard : Standard a d F
  eval : ∀ (Q : (E a d).Point) (s : K), s≠0 → ‖s‖<1 → ‖a*s‖<1 → ‖formalW Q‖<1 →
    formalZ Q=s/(1+a*s)^2 → HasSum (block (pull a F) s) (hom Q)

/-- A logarithm on the open formal group extends across a finite index
by dividing the log of a fixed multiple in characteristic zero. -/
noncomputable def extendLocal {J : Type*} [AddCommGroup J] (D : AddSubgroup J)
    (N : ℕ) (all_mem : ∀ x : J, N • x ∈ D) (l : D →+ K) : J →+ K where
  toFun x := l ⟨N • x,all_mem x⟩/(N:K)
  map_zero' := by
    have e : (⟨N • (0:J),all_mem 0⟩ : D)=0 := Subtype.ext (nsmul_zero _)
    rw [e,map_zero,zero_div]
  map_add' x y := by
    have e : (⟨N • (x+y),all_mem _⟩ : D)=⟨N • x,all_mem _⟩+⟨N • y,all_mem _⟩ :=
      Subtype.ext (nsmul_add ..)
    rw [e,map_add,add_div]

theorem extendLocal_eq {J : Type*} [AddCommGroup J] (D : AddSubgroup J)
    {N : ℕ} (hn : N≠0) (all_mem : ∀ x : J, N • x ∈ D) (l : D →+ K) (x : D) :
    extendLocal D N all_mem l x=l x := by
  have e : (⟨N • (x:J),all_mem _⟩ : D)= N • x := rfl
  change l _ / _=_
  rw [e,map_nsmul,nsmul_eq_mul]
  field_simp [show (N:K)≠0 by exact_mod_cast hn]

/-- Supply ordinary local elliptic log evaluation in the reparametrized
coordinate and one finite-index exponent. No global homomorphism is needed. -/
noncomputable def modelOfLocal {a d : K} (D : AddSubgroup (E a d).Point)
    {N : ℕ} (hn : N≠0) (all_mem : ∀ Q, N • Q ∈ D) (l : D →+ K)
    (F : PowerSeries K) (std : Standard a d F)
    (ev : ∀ (Q : (E a d).Point) (s : K), s≠0 → ‖s‖<1 → ‖a*s‖<1 → ‖formalW Q‖<1 →
      formalZ Q=s/(1+a*s)^2 → ∃ mem : Q∈D, HasSum (block (pull a F) s) (l ⟨Q,mem⟩)) :
    ModelLog a d where
  hom := extendLocal D N all_mem l
  F := F
  standard := std
  eval Q s sn hs ha hw hz := by
    obtain ⟨mem,h⟩ := ev Q s sn hs ha hw hz
    rw [show extendLocal D N all_mem l Q=l ⟨Q,mem⟩ from extendLocal_eq D hn all_mem l ⟨Q,mem⟩]
    exact h

theorem block_sum (ι : ℚ_[p] →+* K) (cont : Continuous ι) {a d : K} {h k : ℤ_[p]}
    (ah : ι (h:ℚ_[p])=a^3) (ak : ι (k:ℚ_[p])=a^3+d) (F : PowerSeries K)
    (std : Standard a d F) {s : ℚ_[p]} (hs : ‖s‖≤radius p) :
    HasSum (block (pull a F) (ι s)) (ι (integral (coeffs h k) 1 s)-a*ι (integral (coeffs h k) 2 s)) := by
  have intg {j : ℕ} (jp : 0<j) (jb : j≤2) : HasSum
      (fun n => ((coeffs h k n:ℚ_[p])*s^(3*n+j)/(↑(3*n+j):ℚ_[p])))
      (integral (coeffs h k) j s) :=
    (primitive_hasSum (coeffs h k) jp jb hs).summable.hasSum
  have A := (intg (j:=1) (by decide) (by decide)).map ι.toAddMonoidHom cont
  have B := (intg (j:=2) (by decide) (by decide)).map ι.toAddMonoidHom cont
  refine (A.sub (B.mul_left a)).congr_fun fun n => ?_
  obtain ⟨e,f,z⟩ := three_coeffs ι (branchG h k) (physical_slope ι ah ak std) n
  have n1 : ((3*n+1:ℕ):K)≠0 := by exact_mod_cast (show 3*n+1≠0 by omega)
  have n2 : ((3*n+2:ℕ):K)≠0 := by exact_mod_cast (show 3*n+2≠0 by omega)
  simp only [Function.comp_apply,RingHom.toAddMonoidHom_eq_coe,AddMonoidHom.coe_coe,
    map_div₀,map_mul,map_pow,map_natCast,block,z,zero_mul,add_zero]
  change _=_
  rw [(eq_div_iff n1).mpr e,(eq_div_iff n2).mpr f]
  unfold coeffs
  ring

variable [IsUltrametricDist K]

omit [CharZero K] in
private theorem unit_norm {v : K} (small : ‖v‖<1) : ‖1+v‖=1 := by
  apply le_antisymm
  · simpa [max_eq_left small.le] using IsUltrametricDist.norm_add_le_max (1:K) v
  · by_contra! h
    have low := (IsUltrametricDist.norm_add_le_max (1+v) (-v)).trans_lt
      (max_lt_iff.mpr ⟨h,by simpa using small⟩)
    simp at low

theorem physical_value (ι : ℚ_[p] →+* K) (cont : Continuous ι)
    (norm_map : ∀ x, ‖ι x‖=‖x‖) {a d : K} {h k : ℤ_[p]}
    (ah : ι (h:ℚ_[p])=a^3) (ak : ι (k:ℚ_[p])=a^3+d)
    (dn : d≠0) (kn : a^3+d≠0) (law : ModelLog a d) (P : Chart a d)
    {s : ℚ_[p]} (par : P.s=ι s) (sn : s≠0) (hs : ‖s‖<1) (plus : ‖P.t-1‖<1) :
    law.hom (mark dn kn P)=ι (integral (coeffs h k) 1 s)-a*ι (integral (coeffs h k) 2 s) := by
  have ipa := congrArg norm ah
  rw [norm_map,norm_pow] at ipa
  have aa : ‖a‖≤1 := by
    by_contra! neg
    have big : (1:ℝ)<‖a‖^3 := one_lt_pow₀ neg (by decide)
    exact big.not_ge (ipa ▸ (show ‖(h:ℚ_[p])‖≤1 from PadicInt.norm_le_one h))
  have hs' : ‖P.s‖<1 := by simpa [par,norm_map] using hs
  have ra : ‖a*P.s‖<1 := (norm_mul a P.s) ▸
    (mul_le_of_le_one_left (norm_nonneg _) aa).trans_lt hs'
  have one := unit_norm ra
  have ax : ‖a^3*P.s^3‖<1 := by
    rw [←mul_pow,norm_pow]; exact pow_lt_one₀ (norm_nonneg _) ra (by decide)
  have nn : P.s≠0 := by rw [par]; simpa only [map_zero] using ι.injective.ne sn
  have uu : ‖U P‖=1 := by
    rw [show U P=1+((P.t-1)+a^3*P.s^3) by unfold U; ring]
    exact unit_norm ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt_iff.mpr ⟨plus,ax⟩))
  have ww : ‖formalW (mark dn kn P)‖<1 := by
    rw [formal_w dn kn P nn,norm_div,norm_mul,norm_pow,norm_pow,one,uu]
    simpa using pow_lt_one₀ (norm_nonneg _) hs' (by decide : (3:ℕ)≠0)
  have geometric := law.eval _ P.s nn hs' ra ww (parameter dn kn P nn)
  rw [par] at geometric
  exact geometric.unique (block_sum ι cont ah ak law.F law.standard ((mem_disk s).mp hs))

/-- The two conjugate logarithms are evaluated on a rational chart point after
base change. The two summands still lie in the original Q_p. -/
theorem atRoot_value (ι : ℚ_[p] →+* K) (cont : Continuous ι)
    (norm_map : ∀ x, ‖ι x‖=‖x‖) {h k : ℤ} {a d : K}
    (ah : a^3=(h:K)) (ak : a^3+d=(k:K)) (dn : d≠0) (kn : (k:K)≠0)
    (law : ModelLog a d) (P : RationalChart h k) (reg : 1+a*(P.s:K)≠0)
    (sn : P.s≠0) (hs : ‖(P.s:ℚ_[p])‖<1) (plus : ‖(P.t:ℚ_[p])-1‖<1) :
    law.hom (mark dn (ak.trans_ne kn) (atRoot P ah ak reg)) =
      ι (integral (coeffs h k) 1 P.s)-a*ι (integral (coeffs h k) 2 P.s) := by
  apply physical_value ι cont norm_map (h:=(h:ℤ_[p])) (k:=(k:ℤ_[p]))
  · simpa using ah.symm
  · simpa using ak.symm
  · simp [atRoot]
  · exact_mod_cast sn
  · exact hs
  · have e := norm_map ((P.t:ℚ_[p])-1)
    simp only [map_sub,map_one,map_ratCast] at e
    change ‖(P.t:K)-1‖<1
    rwa [e]

/-- This is the earlier rank theorem's actual interface for the group of
rational marked divisors modulo any relations killed by the elliptic maps. -/
noncomputable def identification (ι : ℚ_[p] →+* K) (cont : Continuous ι)
    (norm_map : ∀ x, ‖ι x‖=‖x‖) {h k : ℤ} {a b d : K}
    (ah : a^3=(h:K)) (ak : a^3+d=(k:K)) (bh : b^3=(h:K)) (bk : b^3+d=(k:K))
    (dn : d≠0) (kn : (k:K)≠0) (ab : a≠b) (la : ModelLog a d) (lb : ModelLog b d)
    (R : AddSubgroup (FreeAbelianGroup (Pair h k a b)))
    (principal : R≤(push ah ak bh bk dn kn).ker)
    (P Q : Pair h k a b)
    (sn : P.s≠0) (hs : ‖(P.s:ℚ_[p])‖<1) (ps : ‖(P.t:ℚ_[p])-1‖<1)
    (tn : Q.s≠0) (ht : ‖(Q.s:ℚ_[p])‖<1) (pt : ‖(Q.t:ℚ_[p])-1‖<1) :
    FormalLogIdentification ι (QuotientAddGroup.mk' R (FreeAbelianGroup.of P))
      (QuotientAddGroup.mk' R (FreeAbelianGroup.of Q)) (coeffs h k) P.s Q.s := by
  let D := FreeAbelianGroup (Pair h k a b) ⧸ R
  let f := divisorMap ah ak bh bk dn kn R principal
  refine { domain := ⊤, P_mem := trivial, Q_mem := trivial, tau := a, sigma := b,
           distinct := ab,
           logTau := la.hom.comp ((AddMonoidHom.fst _ _).comp (f.comp (⊤ : AddSubgroup D).subtype)),
           logSigma := lb.hom.comp ((AddMonoidHom.snd _ _).comp (f.comp (⊤ : AddSubgroup D).subtype)),
           tau_P := ?_, tau_Q := ?_, sigma_P := ?_, sigma_Q := ?_ }
  all_goals simp only [AddMonoidHom.comp_apply,AddSubgroup.subtype_apply,f,divisorMap_mark,
    pairMark]
  · exact atRoot_value ι cont norm_map ah ak dn kn la _ _ sn hs ps
  · exact atRoot_value ι cont norm_map ah ak dn kn la _ _ tn ht pt
  · exact atRoot_value ι cont norm_map bh bk dn kn lb _ _ sn hs ps
  · exact atRoot_value ι cont norm_map bh bk dn kn lb _ _ tn ht pt

/-- Recover a common ordered pair of additive coordinates directly from
the two elliptic logarithms. -/
def splitLogs {J K : Type*} [AddCommGroup J] [Field K] (a b : K) (la lb : J →+ K) :
    J →+ K × K where
  toFun P := ((b*la P-a*lb P)/(b-a),(la P-lb P)/(b-a))
  map_zero' := by simp
  map_add' P Q := by ext <;> simp <;> ring

theorem split_values {J K : Type*} [AddCommGroup J] [Field K] {a b A B : K}
    (ab : a≠b) (la lb : J →+ K) (P : J) (va : la P=A-a*B) (vb : lb P=A-b*B) :
    splitLogs a b la lb P=(A,B) := by
  ext <;> simp only [splitLogs,AddMonoidHom.coe_mk,ZeroHom.coe_mk,va,vb]
      <;> field_simp [sub_ne_zero.mpr ab.symm] <;> ring

/-- A reciprocal chart recovers the *same* two coordinates in swapped order,
with one rational common scaling. -/
theorem reciprocal_value {K : Type*} [Field K] {a h : K} (an : a≠0) (ah : a^3=h)
    (A B : K) : (A-(1/a)*B)/a^2=(-B/h)-a*(-A/h) := by
  subst h
  field_simp
  ring

theorem divisor_rank (ι : ℚ_[p] →+* K) (cont : Continuous ι)
    (norm_map : ∀ x, ‖ι x‖=‖x‖) {h k : ℤ} {a b d : K}
    (ah : a^3=(h:K)) (ak : a^3+d=(k:K)) (bh : b^3=(h:K)) (bk : b^3+d=(k:K))
    (dn : d≠0) (kn : (k:K)≠0) (ab : a≠b) (la : ModelLog a d) (lb : ModelLog b d)
    (R : AddSubgroup (FreeAbelianGroup (Pair h k a b)))
    (principal : R≤(push ah ak bh bk dn kn).ker)
    (P Q : Pair h k a b) (st : P.s≠Q.s)
    (sn : P.s≠0) (hs : ‖(P.s:ℚ_[p])‖<1) (ps : ‖(P.t:ℚ_[p])-1‖<1)
    (tn : Q.s≠0) (ht : ‖(Q.s:ℚ_[p])‖<1) (pt : ‖(Q.t:ℚ_[p])-1‖<1) :
    2 ≤ Module.rank ℤ (FreeAbelianGroup (Pair h k a b) ⧸ R) := by
  apply rank_at_least_two (identification ι cont norm_map ah ak bh bk dn kn ab la lb
    R principal P Q sn hs ps tn ht pt) (coeffs_zero _ _) ((mem_disk _).mp hs) ((mem_disk _).mp ht)
  · exact_mod_cast sn
  · exact_mod_cast tn
  · exact_mod_cast st

/-- With the principal relations identified as the kernel of the actual
Abel map, the checked quotient bound also holds in the ambient group. -/
theorem ambient_rank {D J : Type u} [AddCommGroup D] [AddCommGroup J] (i : D →+ J)
    (low : 2≤Module.rank ℤ (D ⧸ i.ker)) : 2≤Module.rank ℤ J := by
  let e := QuotientAddGroup.quotientKerEquivRange i
  let f := i.range.subtype.comp e.toAddMonoidHom
  let lin : (D ⧸ i.ker) →ₗ[ℤ] J :=
    { toFun := f, map_add' := f.map_add, map_smul' := fun n x => f.map_zsmul n x }
  exact low.trans (LinearMap.rank_le_of_injective lin (Subtype.val_injective.comp e.injective))

#print axioms ambient_rank
#print axioms modelOfLocal
#print axioms split_values
#print axioms reciprocal_value
#print axioms divisor_rank
#print axioms identification
#print axioms atRoot_value
#print axioms fromRoots
#print axioms divisorMap_mark
#print axioms block_sum
#print axioms physical_value
end Local
end OMA.SemiMagicCubes.WholeSquareSexticDivisorLog

