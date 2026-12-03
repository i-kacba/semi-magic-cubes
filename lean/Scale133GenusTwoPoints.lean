import Scale133GenusTwo

/-! Signed known points, uniqueness of the recovered positive base, and the elliptic map. -/

namespace OMA.SemiMagicCubes.Scale133GenusTwo

open ThreeRationalTranslates

/-- Distinct offsets give a separable sextic over every field of characteristic zero. -/
theorem sextic_simple {F : Type*} [Field F] [CharZero F] (a b c u : F)
    (ab : a≠b) (ca : c≠a) (cb : c≠b)
    (root : u^6+(4*c-2*a-2*b)*u^3+(a-b)^2=0) :
    6*u^5+3*(4*c-2*a-2*b)*u^2≠0 := by
  intro der
  have up : u≠0 := by
    rintro rfl
    simp [sub_ne_zero.mpr ab] at root
  have eq : 2*u^3+(4*c-2*a-2*b)=0 := by
    apply mul_left_cancel₀ (mul_ne_zero (show (3:F)≠0 by norm_num) (pow_ne_zero 2 up))
    linear_combination der
  have hyp : 16*(c-a)*(c-b)≠0 := mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr ca)) (sub_ne_zero.mpr cb)
  apply hyp
  linear_combination (2*u^3+(4*c-2*a-2*b))*eq-4*root

/-- The two values of the recovered base at one abscissa are interchanged by
the hyperelliptic involution. -/
theorem same_u {a b c s t u : ℚ} (e : Fiber a b c s u) (f : Fiber a b c t u) :
    s=t ∨ (s+c)*(t+c)=(a-c)*(b-c) := by
  by_cases eq : s=t
  · exact Or.inl eq
  · right
    have q := (fiber_iff ..).mp e
    have q' := (fiber_iff ..).mp f
    have rel : s+t+a+b-u^3=0 := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr eq)
      linear_combination q-q'
    linear_combination (s+c)*rel-q

/-- For distinct recovered bases on a fiber, the other shifted value is in a
cube class fixed by the offsets. -/
theorem conjugate_shift {a b c s t u : ℚ} (e : Fiber a b c s u) (f : Fiber a b c t u)
    (st : s≠t) : (t+a)*(s+c)=(a-c)*(s+b) := by
  have h := (same_u e f).resolve_left st
  linear_combination h

/-- Ordered as XY/Z, XZ/Y, YZ/X. -/
def offsets : Fin 3 → ℚ × ℚ × ℚ := ![(0,H,K),(0,K,H),(H,K,0)]

def atX (i : Fin 3) (s u : ℚ) : Prop :=
  Fiber (offsets i).1 (offsets i).2.1 (offsets i).2.2 s u

theorem cube_gap_ne (r : ℚ) : r^3≠H := by
  have e := OMA.WitnessSearch.not_rat_cube_of_zmod (p:=13) (M:=152551) (by decide)
  intro h; exact e ⟨r,h.symm⟩

/-- Even forgetting the ordinate, each quotient is injective on positive
rational row starts. For the third quotient both conjugate starts are positive;
a second lift would make 152551 a rational cube. -/
theorem unique_abscissa {s t u : ℚ} (hs : s∈starts H K) (ht : t∈starts H K)
    (i : Fin 3) (es : atX i s u) (et : atX i t u) : s=t := by
  obtain ⟨sp,⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩⟩ := hs
  obtain ⟨tp,⟨A,hA⟩,⟨B,hB⟩,⟨C,hC⟩⟩ := ht
  by_contra ne
  fin_cases i
  · have h := conjugate_shift (a:=0) (b:=H) (c:=K) es et ne
    norm_num [H,K] at h
    nlinarith only [sp,tp,mul_pos sp tp,h]
  · have h := conjugate_shift (a:=0) (b:=K) (c:=H) es et ne
    norm_num [H,K] at h
    nlinarith only [sp,tp,mul_pos sp tp,h]
  · have h := conjugate_shift (a:=H) (b:=K) (c:=0) es et ne
    norm_num [H,K] at h
    apply cube_gap_ne (B*a/c)
    rw [div_pow,mul_pow,hB,ha,hc]
    apply (div_eq_iff (by linarith : s+K≠0)).mpr
    linear_combination h

def knownU : Fin 3 → ℚ := ![660/103,4944/55,5665/12]
def otherU : Fin 3 → ℚ := ![20470/1857,71185/534,110182/345]
def knownY : Fin 3 → ℚ := ![196620816673/1092727,1335872740616/166375,-166409100577/1728]
def otherY : Fin 3 → ℚ := ![1689756230382193/6403769793,985478843514943/152273304,-968324127868943/41063625]

def knownA : ℚ := 13824
def knownB : ℚ := 1520875/27

theorem known_starts : knownA∈starts H K ∧ knownB∈starts H K := by
  constructor
  · exact ⟨by norm_num [knownA,H,K],⟨24,by norm_num [knownA,H,K]⟩,⟨55,by norm_num [knownA,H,K]⟩,
      ⟨206,by norm_num [knownA,H,K]⟩⟩
  · exact ⟨by norm_num [knownB,H,K],⟨115/3,by norm_num [knownB,H,K]⟩,⟨178/3,by norm_num [knownB,H,K]⟩,
      ⟨619/3,by norm_num [knownB,H,K]⟩⟩

theorem known_points (i : Fin 3) :
    Mark (offsets i).1 (offsets i).2.1 (offsets i).2.2 knownA (knownU i) (knownY i) ∧
    Mark (offsets i).1 (offsets i).2.1 (offsets i).2.2 knownB (otherU i) (otherY i) := by
  fin_cases i <;> norm_num [Mark,On,start,offsets,knownA,knownB,knownU,knownY,otherU,otherY,H,K]

theorem only_known_at_known_u {s u : ℚ} (row : s∈starts H K) (i : Fin 3) (onQ : atX i s u)
    (known : u=knownU i ∨ u=otherU i) : s=knownA ∨ s=knownB := by
  rcases known with rfl|rfl
  · exact Or.inl (unique_abscissa row known_starts.1 i onQ ((mark_iff ..).mp (known_points i).1).2.1)
  · exact Or.inr (unique_abscissa row known_starts.2 i onQ ((mark_iff ..).mp (known_points i).2).2.1)

/-- Degree-two map over the pure cubic field, on the chart used by the local sieve.
For H₁ one has τ³=H and k=4(K-H)/H. -/
theorem elliptic_image {F : Type*} [Field F] {u y τ k : F} (pole : u+τ≠0)
    (e : y^2=u^6+(k+2)*τ^3*u^3+τ^6) :
    (k*y/(u+τ)^3)^2 = (k*τ*u/(u+τ)^2)^3+(3*(k*τ*u/(u+τ)^2)-k)^2 := by
  have eq : (k*y)^2 = (k*τ*u)^3+(3*k*τ*u-k*(u+τ)^2)^2*(u+τ)^2 := by
    linear_combination k^2*e
  calc
    _ = (k*y)^2/(u+τ)^6 := by rw [div_pow, ←pow_mul]
    _ = _ := congrArg (fun z => z/(u+τ)^6) eq
    _ = _ := by field_simp [pole]

/-- The discriminant used to enumerate all inverse abscissae over a good residue field. -/
theorem elliptic_inverse_discriminant {F : Type*} [Field F] {u τ k x : F}
    (e : x*(u+τ)^2=k*τ*u) : (2*x*u+τ*(2*x-k))^2=τ^2*k*(k-4*x) := by
  linear_combination 4*x*e

#print axioms elliptic_image
#print axioms elliptic_inverse_discriminant

#print axioms sextic_simple
#print axioms same_u
#print axioms conjugate_shift
#print axioms unique_abscissa
#print axioms known_points
#print axioms only_known_at_known_u

end OMA.SemiMagicCubes.Scale133GenusTwo
