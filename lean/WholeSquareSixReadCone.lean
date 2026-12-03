import Mathlib

/-! Plane approximations for a tuple in a Néron--Tate height space and
the consequences of the small-height-cone bound at codimension n-k. -/
namespace OMA.SemiMagicCubes.WholeSquareSixReadCone

open Finset
open scoped BigOperators
variable {n : ℕ}

theorem rational_approx {x ε : ℝ} (pos : 0<ε) : ∃ q : ℚ, |x-(q:ℝ)|<ε := by
  obtain ⟨q,h₀,h₁⟩ := exists_rat_btwn (show x-ε<x+ε by linarith)
  exact ⟨q,abs_lt.mpr ⟨by linarith,by linarith⟩⟩

/-- Single-point projection. The residual is the principal pair regulator
divided by the height of the anchor plus the rational approximation error. -/
theorem projection_error {a b d : ℝ} (pos : 0<a) (q : ℝ) :
    b-2*q*d+q^2*a=(a*b-d^2)/a+a*(q-d/a)^2 := by
  field_simp [pos.ne']; ring

/-- Trace of the orthogonal spectral tail. The formal input 'approx' is
approximability by rational k-planes, with arbitrary positive margin. -/
theorem spectral_escape {H U ε : ℝ} (ep : 0<ε)
    (approx : ∀ δ : ℝ, 0<δ → ∃ A B : ℝ, A+B=H ∧ B<U+δ ∧ ε*(1+A)<B) :
    ε/(1+ε)*H ≤ U := by
  have pos : 0<1+ε := by linarith
  by_contra! h
  have hh : U*(1+ε)<ε*H := by
    rwa [div_mul_eq_mul_div,lt_div_iff₀ pos] at h
  let δ := (ε*H-U*(1+ε))/(2*(1+ε))
  have dp : 0<δ := div_pos (sub_pos.mpr hh) (by linarith)
  obtain ⟨A,B,sum,near,esc⟩ := approx δ dp
  have d : δ*(2*(1+ε))=ε*H-U*(1+ε) := by
    unfold δ; field_simp
  have less := mul_lt_mul_of_pos_right near pos
  rw [←sum] at hh d
  nlinarith only [less,d,esc,hh,ep]

theorem eigen_floor {H U v η m : ℝ} (pos : 0 < m)
    (lower : η*H≤U) (upper : U ≤ m*v) : η/m*H≤v := by
  rw [div_mul_eq_mul_div,div_le_iff₀ pos]
  linarith

/-- Pair and higher principal Gram minors. The input equality is the
coefficient identity det(I+tG), or equivalently Cauchy--Binet. -/
theorem large_physical_minor {I : Type*} [Fintype I] (minor : I → ℝ)
    (eig : Fin n → ℝ) {k : ℕ} (hk : k≤n) {b : ℝ} (hb : 0≤b)
    (ep : ∀ i, 0≤eig i) (head : ∀ i : Fin n, i.val<k → b≤eig i)
    (coeff : ∑ i, minor i = ∑ s ∈ (univ : Finset (Fin n)).powersetCard k, ∏ i∈s, eig i)
    (nonempty : Nonempty I) :
    ∃ i, b^k ≤ Fintype.card I * minor i := by
  classical
  let t : Finset (Fin n) := (univ : Finset (Fin k)).map (Fin.castLEEmb hk)
  have size : t.card=k := by simp [t]
  have mem : t ∈ (univ : Finset (Fin n)).powersetCard k :=
    mem_powersetCard.mpr ⟨subset_univ _,size⟩
  have hprod : b^k ≤ ∏ i∈t, eig i := by
    rw [←size,←Finset.prod_const]
    apply Finset.prod_le_prod (fun _ _ => hb)
    intro i hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
    exact head _ j.isLt
  have l := Finset.single_le_sum (f:=fun s : Finset (Fin n) => ∏ i∈s, eig i)
    (fun s _ => Finset.prod_nonneg (fun i _ => ep i)) mem
  rw [←coeff] at l
  let _ : Nonempty I := nonempty
  obtain ⟨m,_,hm⟩ := Finset.exists_max_image (univ : Finset I) minor univ_nonempty
  refine ⟨m,hprod.trans (l.trans ?_)⟩
  simpa using (Finset.sum_le_sum (s:=(univ : Finset I)) (fun i hi => hm i hi))

theorem all_rank_finite {P : Type*} {physical : Set P} (height minor : P → ℝ)
    (northcott : ∀ B, {p∈physical | height p≤B}.Finite)
    {exception : Set P} (fe : exception.Finite) {η : ℝ} (k : ℕ)
    (lower : ∀ p∈physical, p∉exception → η*height p^k ≤ minor p)
    {layer : Set P} (phys : layer⊆physical)
    (deficit : ∃ B, ∀ p∈layer, B<height p → minor p<η*height p^k) : layer.Finite := by
  obtain ⟨B,h⟩ := deficit
  apply (fe.union (northcott B)).subset
  intro p hp
  by_cases e : p∈exception
  · exact Or.inl e
  · exact Or.inr ⟨phys hp,le_of_not_gt (fun l =>
      (not_lt_of_ge (lower p (phys hp) e)) (h p hp l))⟩

theorem pair_cutoff {L c C B : ℝ} (cp : 0<c) (lp : 0<L)
    (lo : c*L^2≤B) (up : B≤C*L) : L≤C/c := by
  rw [le_div_iff₀ cp]; nlinarith only [le_of_mul_le_mul_right
    (show (c*L)*L≤C*L by nlinarith only [lo,up]) lp]

theorem minkowski_last {l : Fin (n+1) → ℝ} {μ M : ℝ} (pos : 0<μ)
    (low : ∀ i, μ ≤ l i) (budget : ∏ i, l i ≤ M) :
    ∀ j, l j ≤ M/μ^n := by
  classical
  intro j
  have q : ∏ i ∈ (univ.erase j), μ ≤ ∏ i ∈ (univ.erase j), l i := by
    apply Finset.prod_le_prod (fun _ _ => pos.le) (fun i _ => low i)
  simp at q
  rw [le_div_iff₀ (pow_pos pos _)]
  calc
    l j * μ^n ≤ l j * ∏ i ∈ univ.erase j, l i :=
      mul_le_mul_of_nonneg_left q (pos.le.trans (low j))
    _ = ∏ i, l i := Finset.mul_prod_erase _ _ (mem_univ j)
    _ ≤ M := budget

/-- For real points conjugation splits a CM relation into two integral
relations. The squared length over the Eisenstein integers has the same
minimum as over the integers. -/
theorem eisenstein_minimum {a b : Fin n → ℤ} {m : ℤ} 
    (nonzero : a≠0 ∨ b≠0)
    (one : a≠0 → m≤∑ i, a i^2)
    (two : b≠0 → m≤∑ i, b i^2)
    (diff : a≠b → m≤∑ i, (a i-b i)^2) :
    m≤∑ i, (a i^2-a i*b i+b i^2) := by
  have e : 2*(∑ i, (a i^2-a i*b i+b i^2))=
      (∑ i, a i^2)+(∑ i, b i^2)+(∑ i, (a i-b i)^2) := by
    rw [Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _; ring
  have nn (f : Fin n → ℤ) := Finset.sum_nonneg (s:=(univ : Finset (Fin n)))
    (fun i _ => sq_nonneg (f i))
  by_cases az : a=0
  · have bz := nonzero.resolve_left (not_not.mpr az)
    have ne : a≠b := by intro h; exact bz (h.symm.trans az)
    linarith only [e,two bz,diff ne,nn a]
  by_cases bz : b=0
  · have ne : a≠b := by simpa [bz] using az
    linarith only [e,one az,diff ne,nn b]
  linarith only [e,one az,two bz,nn (fun i => a i-b i)]

/-- Bounded-index short vectors give a bounded generating set: subtract
integer parts of coefficients to put each coset into a bounded box. -/
theorem reduced_coeff {r : ℕ} (a : Fin r → ℝ) :
    ∃ z : Fin r → ℤ, ∀ i, 0≤a i-z i ∧ a i-z i<1 := by
  refine ⟨fun i => ⌊a i⌋, fun i => ⟨sub_nonneg.mpr (Int.floor_le _),?_⟩⟩
  linarith only [Int.lt_floor_add_one (a i)]

/-- Ordinary finite-group-cover transfer for a moving marked lattice
whose generators all lie in one Northcott set. -/
theorem bounded_generators {A P : Type*} [AddCommGroup A]
    (point : P → Fin n → A) (eligible : Set P) (menu : Set A) (finite : menu.Finite)
    (carrier : ∀ p∈eligible, ∃ S : Set A, S⊆menu ∧ ∀ i, point p i∈AddSubgroup.closure S)
    (lang : ∀ S : Set A, S.Finite →
      {p∈eligible | ∀ i, point p i∈AddSubgroup.closure S}.Finite) : eligible.Finite := by
  apply (lang _ finite).subset
  intro p hp
  obtain ⟨S,sub,inc⟩ := carrier p hp
  exact ⟨hp,fun i => AddSubgroup.closure_mono sub (inc i)⟩

/-- All six physical heights have scale at most log Z. The principal
Gram determinants obey Hadamard; here is the resulting uniform budget. -/
theorem hadamard_budget {r : ℕ} (h : Fin r → ℝ) {R B : ℝ} (pos : ∀ i, 0≤h i)
    (bound : ∀ i, h i≤B) (had : R≤∏ i, h i) : R≤B^r := by
  apply had.trans
  simpa using (Finset.prod_le_prod (s:=(univ : Finset (Fin r))) (fun i _ => pos i)
    (fun i _ => bound i))

/-- The three integral factors representing the twist from T=m/n. -/
theorem twist_integer {m n : ℚ} (nz : n≠0) :
    (m/n)*(1-m/n)*n^3=m*(n-m)*n := by field_simp

/-- Trace identities for the actual covariance matrix of an orthogonal
projection of the tuple in coordinate space. -/
theorem projected_trace (B G : Matrix (Fin n) (Fin n) ℝ)
    (sym : B.transpose=B) (idem : B*B=B) :
    (B*G*B.transpose).trace=(B*G).trace ∧
    ((1-B)*G*(1-B).transpose).trace=G.trace-(B*G).trace := by
  have tr (A : Matrix (Fin n) (Fin n) ℝ) (s : A.transpose=A) (h : A*A=A) :
      (A*G*A.transpose).trace=(A*G).trace := by
    rw [Matrix.trace_mul_comm (A*G) A.transpose,s,←Matrix.mul_assoc,h]
  refine ⟨tr B sym idem,?_⟩
  have s : (1-B).transpose=1-B := by simp [sym]
  have h : (1-B)*(1-B)=1-B := by noncomm_ring [idem]
  rw [tr (1-B) s h,sub_mul,one_mul,Matrix.trace_sub]

theorem relation_budget {r k : ℕ} {R H D u C : ℝ} (rp : 0<R)
    (identity : R*D=u) (upper : u≤H^r) (short : C^k≤D) :
    C^k≤H^r/R := by
  rw [le_div_iff₀ rp]; calc
    C^k*R ≤ D*R := mul_le_mul_of_nonneg_right short rp.le
    _ = u := (mul_comm D R).trans identity
    _ ≤ H^r := upper

/-- The extra regulator estimate needed to use a small common
discriminant. L is log Z and D the logarithm of the common radical. -/
theorem discriminant_cutoff {L D R a b ε C : ℝ} (lp : 0<L) (bp : 0<b)
    (margin : 0<a-b*ε) (large : a*L^2≤R) (bridge : R≤b*L*(1+D))
    (small : D≤ε*L+C) : L≤b*(1+C)/(a-b*ε) := by
  have t := mul_le_mul_of_nonneg_left (add_le_add_left small 1) (mul_pos bp lp).le
  have cancel : a*L≤b*(1+(ε*L+C)) := le_of_mul_le_mul_right
    (show (a*L)*L≤(b*(1+(ε*L+C)))*L by nlinarith only [large,bridge,t]) lp
  rw [le_div_iff₀ margin]
  linarith only [cancel]

#print axioms discriminant_cutoff
#print axioms projected_trace
#print axioms relation_budget
#print axioms reduced_coeff
#print axioms bounded_generators
#print axioms hadamard_budget
#print axioms twist_integer
#print axioms rational_approx
#print axioms projection_error
#print axioms spectral_escape
#print axioms eigen_floor
#print axioms large_physical_minor
#print axioms all_rank_finite
#print axioms pair_cutoff
#print axioms minkowski_last
#print axioms eisenstein_minimum
end OMA.SemiMagicCubes.WholeSquareSixReadCone
