import SingleSplitPhase
import AxialGapSearch

/-! Positive rows supported on one split prime. -/
namespace OMA.SemiMagicCubes.SingleSplitRow

open RowUnitEquation

section Geometry
variable {K : Type*} [Field K] [CharZero K] (z : K) (hz : z^2+z+1=0)

private def N (a b : ℚ) : K := (a : K)-(b : K)*z
private def D (a b : ℚ) : K := (a : K)+(b : K)+(b : K)*z

include hz

private theorem norm_id (a b : ℚ) : N z a b*D z a b=((a^2+a*b+b^2 : ℚ) : K) := by
  simp only [N,D,Rat.cast_add,Rat.cast_pow,Rat.cast_mul]
  linear_combination -(b : K)^2*hz

private theorem endpoints_ne {a b : ℚ} (ha : 0<a) (hb : 0<b) :
    N z a b ≠ 0 ∧ D z a b ≠ 0 := by
  have h : (0 : ℚ)<a^2+a*b+b^2 := by positivity
  have p := norm_id z hz a b
  have nz : N z a b*D z a b ≠ 0 := p ▸ (by exact_mod_cast h.ne')
  exact mul_ne_zero_iff.mp nz

private theorem phase_link {a b : ℚ} (ha : 0<a) (hb : 0<b) :
    phase z a b * D z a b = N z a b :=
  div_mul_cancel₀ _ (endpoints_ne z hz ha hb).2

/-- The six rational lines on which an Eisenstein phase has sixth power one. -/
theorem sixth_lines {s t : ℚ} (he : ((s : K)-(t : K)*z)^6=((s : K)+(t : K)+(t : K)*z)^6) :
    s=0 ∨ t=0 ∨ s=t ∨ s= -t ∨ 2*s+t=0 ∨ s+2*t=0 := by
  change (N z s t)^6=(D z s t)^6 at he
  have z2 : z^2= -1-z := by linear_combination hz
  have z3 : z^3=1 := by linear_combination (z-1)*hz
  have z4 : z^4=z := by linear_combination z*(z-1)*hz
  have z5 : z^5=z^2 := by linear_combination z^2*(z-1)*hz
  have poly : (N z s t)^6-(D z s t)^6 =
      (-3*(1+2*z))*((s*t*(s-t)*(s+t)*(2*s+t)*(s+2*t) : ℚ) : K) := by
    simp [N,D]
    ring_nf
    simp only [z5,z4,z3,z2]
    ring
  have n : -3*(1+2*z) ≠ 0 := by
    intro zero
    have e : z= -1/2 := by linear_combination zero / (-6)
    rw [e] at hz
    norm_num at hz
  rw [he,sub_self] at poly
  have v : s*t*(s-t)*(s+t)*(2*s+t)*(s+2*t)=0 := by
    exact_mod_cast (mul_eq_zero.mp poly.symm).resolve_left n
  simp only [mul_eq_zero] at v
  rcases v with (((((e|e)|e)|e)|e)|e) <;> grind

theorem phase_not_sixth {a b : ℚ} (ha : 0<a) (hab : a<b) : (phase z a b)^6 ≠ 1 := by
  intro eq
  have link := phase_link z hz ha (ha.trans hab)
  have same : (N z a b)^6=(D z a b)^6 := by rw [←link,mul_pow,eq,one_mul]
  rcases sixth_lines z hz same with h|h|h|h|h|h <;> linarith

/-- Two phases of an ordered triple with equal sixth powers are equal, forcing
the middle entry to be the geometric mean of its neighbors. -/
theorem phase_equal_sixth {a b c : ℚ} (ha : 0<a) (ab : a<b) (bc : b<c)
    (e : (phase z a b)^6=(phase z b c)^6) : b^2=a*c := by
  let s := a*b+a*c+b*c
  let t := b^2-a*c
  have h₁ : N z s t=N z a b * D z b c := by
    simp [N,D,s,t]; linear_combination (b : K)*(c : K)*hz
  have h₂ : D z s t=D z a b * N z b c := by
    simp [N,D,s,t]; linear_combination (b : K)*(c : K)*hz
  have lb := phase_link z hz ha (ha.trans ab)
  have lc := phase_link z hz (ha.trans ab) (ha.trans (ab.trans bc))
  have same : (N z s t)^6=(D z s t)^6 := by
    rw [h₁,h₂,←lb,←lc]; simp only [mul_pow]; rw [e]; ring
  have hb := ha.trans ab
  have hc := hb.trans bc
  have p : 0<s := by dsimp [s]; positivity
  have upper : t<s := by dsimp [s,t]; nlinarith [mul_pos hb (sub_pos.mpr bc),mul_pos ha hb,mul_pos ha hc]
  have lower : 0<s+2*t := by dsimp [s,t]; nlinarith [mul_pos hc (sub_pos.mpr ab),mul_pos ha hb,sq_nonneg b]
  rcases sixth_lines z hz same with h|h|h|h|h|h <;> linarith

/-- A product of the first and outer phases of an ordered triple can be a
sixth root only on the real locus 2a²+a(b+c)−bc=0. -/
theorem product_sixth {a b c : ℚ} (ha : 0<a) (ab : a<b) (bc : b<c)
    (e : (phase z a b*phase z a c)^6=1) : 2*a^2+a*(b+c)-b*c=0 := by
  let s := a^2-b*c
  let t := a*(b+c)+b*c
  have h₁ : N z s t=N z a b * N z a c := by
    simp [N,s,t]; linear_combination -(b : K)*(c : K)*hz
  have h₂ : D z s t=D z a b * D z a c := by
    simp [D,s,t]; linear_combination -(b : K)*(c : K)*hz
  have lb := phase_link z hz ha (ha.trans ab)
  have lc := phase_link z hz ha (ha.trans (ab.trans bc))
  have same : (N z s t)^6=(D z s t)^6 := by
    rw [h₁,h₂,←lb,←lc,show phase z a b*D z a b*(phase z a c*D z a c)=
      (phase z a b*phase z a c)*(D z a b*D z a c) by ring,mul_pow,e,one_mul]
  have hb := ha.trans ab
  have hc := hb.trans bc
  have p : 0<t := by dsimp [t]; positivity
  have q : s<0 := by dsimp [s]; nlinarith [mul_lt_mul_of_pos_right ab hc,mul_lt_mul_of_pos_left (ab.trans bc) ha]
  have r : 0<s+t := by dsimp [s,t]; nlinarith [sq_nonneg a,mul_pos ha (add_pos hb hc)]
  have line : 2*s+t=0 := by rcases sixth_lines z hz same with h|h|h|h|h|h <;> linarith
  dsimp [s,t] at line
  linarith

theorem classify_sixth {a b c : ℚ} (ha : 0<a) (ab : a<b) (bc : b<c)
    (uv : (phase z a b)^6=(phase z b c)^6) (uw : (phase z a b*phase z a c)^6=1) :
    b=2*a ∧ c=4*a := by
  have eq := phase_equal_sixth z hz ha ab bc uv
  have line := product_sixth z hz ha ab bc uw
  have hprod : (2*a-b)*(a^2+a*b+b^2)=0 := by
    linear_combination a*line + (a-b)*eq
  have hb := ha.trans ab
  have b2 := (mul_eq_zero.mp hprod).resolve_right (by positivity)
  constructor
  · linarith
  · have h : a*(4*a-c)=0 := by linear_combination eq + (b+2*a)*b2
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left ha.ne') |>.symm

/-- For the exceptional shape the third phase is minus the inverse of the
first and the middle phase equals the first. -/
theorem exceptional_phases {a : ℚ} (ha : 0<a) :
    phase z a (2*a)=phase z (2*a) (4*a) ∧ phase z a (2*a)*phase z a (4*a)= -1 := by
  have h2 : 0<2*a := by positivity
  have h4 : 0<4*a := by positivity
  have n1 := (endpoints_ne z hz ha h2).2
  have n2 := (endpoints_ne z hz h2 h4).2
  have n3 := (endpoints_ne z hz ha h4).2
  have eq (s t : ℚ) : phase z s t = N z s t / D z s t := rfl
  constructor
  · rw [eq,eq,div_eq_div_iff n1 n2]
    simp [N,D]; ring
  · rw [eq,eq,div_mul_div_comm,div_eq_iff (mul_ne_zero n1 n3)]
    simp [N,D]
    linear_combination 16*(a : K)^2*hz

#print axioms exceptional_phases

end Geometry

#print axioms sixth_lines
#print axioms phase_not_sixth
#print axioms phase_equal_sixth
#print axioms product_sixth
#print axioms classify_sixth

section Local
variable {p : ℕ} [Fact p.Prime]

/-- Two normalized nonzero sixth-power-equal terms cannot cancel only after
reduction at p>3. The alternating quotient specializes to six times a unit. -/
private theorem pair_reduction (hp : 6<p) {x y : ℤ_[p]} (h6 : x^6=y^6)
    (nx : PadicInt.toZMod x ≠ 0) (ns : x+y≠0) : PadicInt.toZMod x+PadicInt.toZMod y ≠ 0 := by
  intro bad
  have q : x^5-x^4*y+x^3*y^2-x^2*y^3+x*y^4-y^5=0 :=
    (mul_eq_zero.mp (show (x+y)*(x^5-x^4*y+x^3*y^2-x^2*y^3+x*y^4-y^5)=0 by linear_combination h6)).resolve_left ns
  have e := congrArg (PadicInt.toZMod (p := p)) q
  have r : PadicInt.toZMod y = -PadicInt.toZMod x := by linear_combination bad
  simp only [map_sub,map_pow,map_add,map_mul,map_zero,r] at e
  have six : (6 : ZMod p)≠0 := by
    change ((6 : ℕ) : ZMod p)≠0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) hp
  exact (mul_ne_zero six (pow_ne_zero 5 nx)) (by linear_combination e)

private theorem red_zero {x : ℤ_[p]} : PadicInt.toZMod x=0 ↔ ‖x‖<1 := by
  rw [←RingHom.mem_ker,PadicInt.ker_toZMod,IsLocalRing.mem_maximalIdeal,PadicInt.mem_nonunits]

/-- The minima of a nondegenerate six-term vanishing sum with sixth-power-equal
leading terms occur at least three times. -/
theorem three_minima (hp : 6<p) (t : Fin 6 → ℚ_[p]) (nz : ∀ i, t i≠0)
    (all : ∑ i, t i=0)
    (nondeg : ∀ s : Finset (Fin 6), s.Nonempty → s ≠ Finset.univ → ∑ i ∈ s, t i ≠ 0)
    (tor : ∀ i j, (t i).valuation=(t j).valuation → (t i)^6=(t j)^6)
    (k : Fin 6) (minimal : ∀ i, (t k).valuation≤(t i).valuation) :
    3 ≤ (Finset.univ.filter fun i => (t i).valuation=(t k).valuation).card := by
  let v (i : Fin 6) := t i / t k
  have val (i : Fin 6) : (v i).valuation=(t i).valuation-(t k).valuation := by
    dsimp only [v]
    rw [div_eq_mul_inv,Padic.valuation_mul (nz i) (inv_ne_zero (nz k)),Padic.valuation_inv,sub_eq_add_neg]
  let a (i : Fin 6) : ℤ_[p] := ⟨v i,(Padic.norm_le_one_iff_val_nonneg _).mpr (by rw [val]; exact sub_nonneg.mpr (minimal i))⟩
  let r (i : Fin 6) := PadicInt.toZMod (a i)
  have zero (i) : r i=0 ↔ (t k).valuation<(t i).valuation := by
    dsimp only [r]
    rw [red_zero]
    change ‖v i‖ < 1 ↔ _
    rw [Padic.norm_eq_zpow_neg_valuation (div_ne_zero (nz i) (nz k)),val]
    have p1 : 1<(p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
    rw [←zpow_zero (p : ℝ),zpow_lt_zpow_iff_right₀ p1]
    omega
  have asum : ∑ i, a i=0 := by
    apply PadicInt.ext
    push_cast
    change ∑ i, t i/t k=0
    rw [←Finset.sum_div,all,zero_div]
  let S := Finset.univ.filter fun i => (t i).valuation=(t k).valuation
  have mem (i : Fin 6) : i ∈ S ↔ (t i).valuation=(t k).valuation := by simp [S]
  have nzr {i} (hi : i∈S) : r i ≠ 0 := fun eq => (lt_irrefl _ ((mem i).mp hi ▸ (zero i).mp eq))
  have sum : ∑ i ∈ S, r i=0 := by
    calc _ = ∑ i, r i := Finset.sum_subset (Finset.subset_univ S) (fun i _ hi =>
                                (zero i).mpr (lt_of_le_of_ne (minimal i) (fun e => hi ((mem i).mpr e.symm))))
         _ = 0 := by simpa only [map_sum,map_zero,r] using congrArg (PadicInt.toZMod (p := p)) asum
  have nonempty : S.Nonempty := ⟨k,(mem k).mpr rfl⟩
  change 3≤S.card
  by_contra small
  have e : S.card=1 ∨ S.card=2 := by have := Finset.card_pos.mpr nonempty; omega
  rcases e with c|c
  · obtain ⟨i,hi⟩ := Finset.card_eq_one.mp c
    exact nzr (i:=i) (by simp [hi]) (by simpa [hi] using sum)
  · obtain ⟨i,j,ij,hij⟩ := Finset.card_eq_two.mp c
    have si : i∈S := by simp [hij]
    have sj : j∈S := by simp [hij]
    have eq6 : (a i)^6=(a j)^6 := by
      apply PadicInt.ext
      push_cast
      change (t i/t k)^6=(t j/t k)^6
      rw [div_pow,div_pow,tor i j (((mem i).mp si).trans ((mem j).mp sj).symm)]
    have ns : a i+a j≠0 := by
      intro bad
      have sum0 := congrArg (fun (x : ℤ_[p]) => (x : ℚ_[p])) bad
      push_cast at sum0
      change t i/t k +t j/t k=0 at sum0
      rw [←add_div,div_eq_zero_iff] at sum0
      have nope := nondeg S nonempty (by intro e; rw [e] at c; simp at c)
      exact nope (by simpa [hij,ij] using (sum0.resolve_right (nz k)))
    exact pair_reduction hp eq6 (nzr si) ns (by simpa [hij,ij,r] using sum)

def levels (i j k : ℤ) : Fin 6 → ℤ := ![0,i+j+k,i+k,j+k,i,j]

set_option maxHeartbeats 1800000 in
/-- In this centrally symmetric six-term multiset, three minima leave at most
two levels. The three nonzero phase valuations must be i, i and −i. -/
theorem levels_classify {i j k m : ℤ} (ni : i≠0) (nj : j≠0) (nk : k≠0)
    (low : ∀ n, m≤levels i j k n) (cnt : 3≤(Finset.univ.filter fun n => levels i j k n=m).card) :
    i=j ∧ i+k=0 := by
  have l0 := low 0
  have l1 := low 1
  have l2 := low 2
  have l3 := low 3
  have l4 := low 4
  have l5 := low 5
  obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := Finset.two_lt_card_iff.mp cnt
  simp only [Finset.mem_filter,Finset.mem_univ,true_and] at ha hb hc
  clear cnt low
  simp [levels] at l0 l1 l2 l3 l4 l5
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all [levels] <;> omega

/-- Classification for any multiplicative monoid of phases on which equality
of p-adic valuations implies equality of sixth powers. -/
theorem classify_kernel (hp : 6<p) (z : ℚ_[p]) (hz : z^2+z+1=0)
    {a b c : ℚ} (ha : 0<a) (ab : a<b) (bc : b<c) (M : Submonoid ℚ_[p])
    (zm : z∈M) (um : phase z a b∈M) (vm : phase z b c∈M) (wm : phase z a c∈M)
    (ker : ∀ {x y : ℚ_[p]}, x∈M → y∈M → x.valuation=y.valuation → x^6=y^6) :
    b=2*a ∧ c=4*a := by
  let U := phase z a b
  let V := phase z b c
  let W := phase z a c
  have nzp {x y : ℚ} (x0 : 0<x) (xy : x<y) : phase z x y≠0 := by
    have nn := endpoints_ne z hz x0 (x0.trans xy)
    exact div_ne_zero nn.1 nn.2
  have un : U≠0 := nzp ha ab
  have vn : V≠0 := nzp (ha.trans ab) bc
  have wn : W≠0 := nzp ha (ab.trans bc)
  have zn : z≠0 := by rintro rfl; norm_num at hz
  have z3 : z^3=1 := by linear_combination (z-1)*hz
  have zv : z.valuation=0 := by
    have e := congrArg Padic.valuation z3
    rw [Padic.valuation_pow,Padic.valuation_one] at e
    norm_num at e
    exact e
  let t := terms z a b c
  have tdef : t=![1,U*V*W,z*U*W,z*V*W,z^2*U,z^2*V] := rfl
  have tm (n) : t n∈M := by
    rw [tdef]; fin_cases n <;> first
      | exact M.one_mem
      | exact M.mul_mem (M.mul_mem um vm) wm
      | exact M.mul_mem (M.mul_mem zm um) wm
      | exact M.mul_mem (M.mul_mem zm vm) wm
      | exact M.mul_mem (M.pow_mem zm 2) um
      | exact M.mul_mem (M.pow_mem zm 2) vm
  have tn (n) : t n≠0 := by
    rw [tdef]; fin_cases n <;> simp [un,vn,wn,zn]
  have tv (n) : (t n).valuation=levels U.valuation V.valuation W.valuation n := by
    rw [tdef]; fin_cases n <;> simp [levels,Padic.valuation_one,Padic.valuation_mul,Padic.valuation_pow,un,vn,wn,zn,zv]
  have neval {x y : ℚ} (x0 : 0<x) (xy : x<y) (hm : phase z x y∈M) : (phase z x y).valuation≠0 := by
    intro zero
    exact phase_not_sixth z hz x0 xy (by simpa using ker hm M.one_mem (zero.trans Padic.valuation_one.symm))
  obtain ⟨l,_,ml⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin 6)) (fun n => (t n).valuation) Finset.univ_nonempty
  have lo (n) := ml n (Finset.mem_univ n)
  obtain ⟨total,nd⟩ := nondegenerate z hz ha ab bc
  have count := three_minima hp t tn total nd (fun i j => ker (tm i) (tm j)) l lo
  simp_rw [tv] at lo count
  obtain ⟨ij,ik⟩ := levels_classify (neval ha ab um) (neval (ha.trans ab) bc vm) (neval ha (ab.trans bc) wm) lo count
  apply classify_sixth z hz ha ab bc (ker um vm ij)
  exact (ker (x:=U*W) (M.mul_mem um wm) M.one_mem (by rw [Padic.valuation_mul un wn,ik,Padic.valuation_one])).trans (one_pow _)

#print axioms classify_kernel

/-- An arbitrary generator detected at p cannot generate the three phases
modulo sixth roots of unity unless the row has shape (1,2,4). -/
theorem classify_cyclic_at (hp : 6<p) (z : ℚ_[p]) (hz : z^2+z+1=0)
    {a b c : ℚ} (ha : 0<a) (ab : a<b) (bc : b<c)
    (g : ℚ_[p]) (ng : g.valuation≠0)
    (hu : ∃ e : ℤ, (phase z a b)^6=g^e)
    (hv : ∃ e : ℤ, (phase z b c)^6=g^e)
    (hw : ∃ e : ℤ, (phase z a c)^6=g^e) : b=2*a ∧ c=4*a := by
  have gn : g≠0 := by rintro rfl; exact ng Padic.valuation_zero
  let M : Submonoid ℚ_[p] :=
    { carrier := {x | ∃ e : ℤ, x^6=g^e}
      one_mem' := ⟨0,by simp⟩
      mul_mem' := by
        rintro x y ⟨i,hi⟩ ⟨j,hj⟩
        exact ⟨i+j,by rw [mul_pow,hi,hj,zpow_add₀ gn]⟩ }
  have z3 : z^3=1 := by linear_combination (z-1)*hz
  have zm : z∈M := ⟨0,by rw [show (6:ℕ)=3*2 by decide,pow_mul,z3,one_pow,zpow_zero]⟩
  apply classify_kernel hp z hz ha ab bc M zm hu hv hw
  rintro x y ⟨i,hi⟩ ⟨j,hj⟩ eq
  have vi := congrArg Padic.valuation hi
  have vj := congrArg Padic.valuation hj
  rw [Padic.valuation_pow,Padic.valuation_zpow,eq] at vi
  rw [Padic.valuation_pow,Padic.valuation_zpow] at vj
  have same := mul_right_cancel₀ ng (vi.symm.trans vj)
  exact hi.trans (same ▸ hj.symm)

#print axioms classify_cyclic_at

end Local

#print axioms three_minima
#print axioms levels_classify

/-- Three integer cube gaps counted on a single row. -/
def gaps (a b c : ℤ) := (b^3-a^3)*(c^3-b^3)*(c^3-a^3)

/-- The split prime support of L is contained in the singleton {p}. -/
def OnlySplit (p : ℕ) (L : ℤ) : Prop :=
  ∀ q : ℕ, q.Prime → q%3=1 → (q : ℤ) ∣ L → q=p

theorem integer_row {p : ℕ} (hp : p.Prime) (sp : p%3=1) {a b c : ℤ}
    (ha : 0<a) (ab : a<b) (bc : b<c) (support : OnlySplit p (gaps a b c)) :
    b=2*a ∧ c=4*a ∧ p=7 := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨z,hz⟩ := SingleSplitPhase.exists_root sp
  have h7 : 6<p := by
    by_contra l
    have : p≤6 := by omega
    have check : ∀ q : Fin 7, q.val.Prime → q.val%3≠1 := by decide
    exact check ⟨p,by omega⟩ hp sp
  obtain ⟨M,zm,um,vm,wm,ker⟩ := SingleSplitPhase.row_kernel hz sp ha (ha.trans ab) (ha.trans (ab.trans bc))
    (fun q hq hs d => support q hq hs <| dvd_mul_of_dvd_left (dvd_mul_of_dvd_left d _) _)
    (fun q hq hs d => support q hq hs <| dvd_mul_of_dvd_left (dvd_mul_of_dvd_right d _) _)
    (fun q hq hs d => support q hq hs <| dvd_mul_of_dvd_right d _)
  have ⟨eqb,eqc⟩ := classify_kernel h7 z hz (by exact_mod_cast ha) (by exact_mod_cast ab)
    (by exact_mod_cast bc) M zm um vm wm ker
  have eb : b=2*a := by exact_mod_cast eqb
  have ec : c=4*a := by exact_mod_cast eqc
  refine ⟨eb,ec,(support 7 (by decide) (by decide) ?_).symm⟩
  apply dvd_mul_of_dvd_left
  apply dvd_mul_of_dvd_left
  exact ⟨a^3,by rw [eb]; ring⟩

/-- Including all common integer factors gives the exact (unnormalized) criterion. -/
theorem integer_iff {p : ℕ} (hp : p.Prime) (sp : p%3=1) {a b c : ℤ}
    (ha : 0<a) (ab : a<b) (bc : b<c) : OnlySplit p (gaps a b c) ↔
    b=2*a ∧ c=4*a ∧ p=7 ∧ OnlySplit 7 a := by
  constructor
  · intro hs
    obtain ⟨rfl,rfl,rfl⟩ := integer_row hp sp ha ab bc hs
    refine ⟨rfl,rfl,rfl,fun q hq h1 d => hs q hq h1 (d.trans ?_)⟩
    exact ⟨24696*a^8,by unfold gaps; ring⟩
  · rintro ⟨rfl,rfl,rfl,hs⟩ q hq h1 d
    have qz := Nat.prime_iff_prime_int.mp hq
    rw [show gaps a (2*a) (4*a)=(2:ℤ)^3*3^2*7^3*a^9 by unfold gaps; ring] at d
    rcases qz.dvd_or_dvd d with df|da
    · rcases qz.dvd_or_dvd df with de|d7
      · rcases qz.dvd_or_dvd de with d2|d3
        · have dd : q∣2 := by exact_mod_cast qz.dvd_of_dvd_pow d2
          have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp dd
          omega
        · have dd : q∣3 := by exact_mod_cast qz.dvd_of_dvd_pow d3
          have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp dd
          omega
      · have dd : q∣7 := by exact_mod_cast qz.dvd_of_dvd_pow d7
        exact (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp dd
    · exact hs q hq h1 (qz.dvd_of_dvd_pow da)

theorem example_seven : OnlySplit 7 (gaps 1 2 4) := by
  apply (integer_iff (by decide : Nat.Prime 7) (by decide) (by decide) (by decide) (by decide)).mpr
  refine ⟨by decide,by decide,rfl,?_⟩
  intro p hp _ h
  have d : p∣1 := by exact_mod_cast h
  exact False.elim (hp.one_lt.ne' (Nat.dvd_one.mp d))

/-- Projective support for a rational row means support after scaling it to an
integer row, equivalently support of its primitive positive integer representative. -/
def SupportedRatio (p : ℕ) (x y z : ℚ) : Prop :=
  ∃ t : ℚ, 0<t ∧ ∃ a b c : ℤ, x=t*a ∧ y=t*b ∧ z=t*c ∧ OnlySplit p (gaps a b c)

theorem rational_iff {p : ℕ} (hp : p.Prime) (sp : p%3=1) {x y z : ℚ}
    (hx : 0<x) (xy : x<y) (yz : y<z) : SupportedRatio p x y z ↔ y=2*x ∧ z=4*x ∧ p=7 := by
  constructor
  · rintro ⟨t,ht,a,b,c,rfl,rfl,rfl,hs⟩
    have ha : 0<a := by exact_mod_cast (pos_of_mul_pos_right hx ht.le)
    have ab : a<b := by exact_mod_cast (lt_of_mul_lt_mul_left xy ht.le)
    have bc : b<c := by exact_mod_cast (lt_of_mul_lt_mul_left yz ht.le)
    obtain ⟨rfl,rfl,rfl⟩ := integer_row hp sp ha ab bc hs
    push_cast; exact ⟨by ring,by ring,trivial⟩
  · rintro ⟨rfl,rfl,rfl⟩
    exact ⟨x,hx,1,2,4,by simp,by push_cast; ring,by push_cast; ring,example_seven⟩

open ResearchClaims

private theorem row_gap {g : Grid ℤ} (hg : SortedRootGrid g) (r s j k : Fin 3) :
    g r k^3-g r j^3=g s k^3-g s j^3 := by
  linarith only [hg.2.2.2.2 r j,hg.2.2.2.2 s j,hg.2.2.2.2 r k,hg.2.2.2.2 s k]

/-- Even the condition b=2a alone can hold on at most one row. -/
theorem doubled_row_unique {g : Grid ℤ} (hg : SortedRootGrid g) {r s : Fin 3}
    (hr : g r 1=2*g r 0) (hs : g s 1=2*g s 0) : r=s := by
  have e := row_gap hg r s 0 1
  rw [hr,hs] at e
  have eq : g r 0^3=g s 0^3 := by nlinarith only [e]
  exact (hg.1 ((Odd.strictMono_pow (R := ℤ) (by decide : Odd 3)).injective eq)).1

def TwoSplit (L : ℤ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p%3=1 ∧ q%3=1 ∧ p≠q ∧ (p : ℤ) ∣ L ∧ (q : ℤ) ∣ L

theorem two_horizontal {g : Grid ℤ} (hg : SortedRootGrid g) (r : Fin 3) :
    TwoSplit (gaps (g r 0) (g r 1) (g r 2)) := by
  let L := gaps (g r 0) (g r 1) (g r 2)
  have no (p : ℕ) (hp : p.Prime) (sp : p%3=1) : ¬ OnlySplit p L := by
    intro hs
    have row (i : Fin 3) : g i 1=2*g i 0 := by
      have eq : gaps (g i 0) (g i 1) (g i 2)=L := by
        dsimp only [L,gaps]; rw [row_gap hg i r 0 1,row_gap hg i r 1 2,row_gap hg i r 0 2]
      exact (integer_row hp sp (hg.2.1 i 0) (hg.2.2.1 i (by decide : (0 : Fin 3)<1))
        (hg.2.2.1 i (by decide : (1 : Fin 3)<2)) (eq ▸ hs)).1
    exact (by decide : (0 : Fin 3) ≠ 1) (doubled_row_unique hg (row 0) (row 1))
  have first := no 7 (by decide) (by decide)
  unfold OnlySplit at first
  push Not at first
  obtain ⟨p,hp,sp,dp,_⟩ := first
  have second := no p hp sp
  unfold OnlySplit at second
  push Not at second
  obtain ⟨q,hq,sq,dq,ne⟩ := second
  exact ⟨p,q,hp,hq,sp,sq,ne.symm,dp,dq⟩

theorem two_vertical {g : Grid ℤ} (hg : SortedRootGrid g) (c : Fin 3) :
    TwoSplit (gaps (g 0 c) (g 1 c) (g 2 c)) :=
  two_horizontal (AxialSearch.transpose_grid hg) c

#print axioms integer_row
#print axioms integer_iff
#print axioms example_seven
#print axioms rational_iff
#print axioms doubled_row_unique
#print axioms two_horizontal
#print axioms two_vertical

end OMA.SemiMagicCubes.SingleSplitRow
