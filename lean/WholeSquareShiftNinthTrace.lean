import WholeSquareGenusTenCharacters
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! The elliptic abscissa sees the field of the missing positive cube. -/
namespace OMA.SemiMagicCubes.WholeSquareShiftNinthTrace
open IntermediateField Polynomial Module CubeProgressions
open scoped IntermediateField

/-- On the positive chart a quadratic reciprocal ambiguity disappears when
the rational cube of the parameter is retained. -/
theorem inverse_coordinate {z : ℝ} (pos : 0<z) :
    let c := z+1/z
    2≤c ∧ c^2-1≠0 ∧ z=(z^3+c)/(c^2-1) := by
  dsimp only
  have two : 2≤z+1/z := by
    have e : z*(z+1/z-2)=(z-1)^2 := by field_simp; ring
    exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left pos).mp (e.symm ▸ sq_nonneg _))
  have dn : (z+1/z)^2-1≠0 := by nlinarith [sq_nonneg (z+1/z-2)]
  refine ⟨two,dn,(eq_div_iff dn).mpr ?_⟩
  field_simp [pos.ne']; ring

noncomputable def abscissa (k : ℚ) (z : ℝ) : ℝ := k*z/(1+z)^2

theorem coordinate_field {k w : ℚ} (kn : k≠0) {z : ℝ} (pos : 0<z)
    (cube : z^3=(w:ℝ)) : ℚ⟮abscissa k z⟯=ℚ⟮z⟯ := by
  have mem (L : IntermediateField ℚ ℝ) (t : ℚ) : (t:ℝ)∈L := L.algebraMap_mem t
  apply le_antisymm
  · apply adjoin_simple_le_iff.mpr
    have h := mem_adjoin_simple_self ℚ z
    exact div_mem (mul_mem (mem _ k) h) (pow_mem (add_mem (one_mem _) h) _)
  · apply adjoin_simple_le_iff.mpr
    let L := ℚ⟮abscissa k z⟯
    have e : z+1/z=(k:ℝ)/abscissa k z-2 := by
      unfold abscissa
      field_simp [pos.ne',show (k:ℝ)≠0 by exact_mod_cast kn,show 1+z≠0 by positivity]; ring
    have c : z+1/z∈L := e ▸ sub_mem (div_mem (mem L k) (mem_adjoin_simple_self ℚ _)) (mem L 2)
    have inv := (inverse_coordinate pos).2.2
    rw [cube] at inv
    exact (congrArg (fun q : ℝ => q ∈ L) inv).mpr
      (div_mem (add_mem (mem L w) c) (sub_mem (pow_mem c _) (one_mem _)))

/-- The noncube gap provides the actual three-element power basis. -/
theorem cubic_basis {h : ℚ} {t : ℝ} (non : ¬ CubeValue h) (ht : t^3=(h:ℝ)) :
    ∃ B : Basis (Fin 3) ℚ ℚ⟮t⟯, ∀ i, ((B i : ℚ⟮t⟯) : ℝ)=t^(i:ℕ) := by
  let f : ℚ[X] := X^3-C h
  have mon : f.Monic := monic_X_pow_sub_C _ (by decide)
  have root : aeval t f=0 := by simp [f,ht]
  have irr : Irreducible f := X_pow_sub_C_irreducible_of_prime (by decide : Nat.Prime 3)
    (fun a e => non ⟨a,e⟩)
  have eq := minpoly.eq_of_irreducible_of_monic irr root mon
  let pb := adjoin.powerBasis (K:=ℚ) (x:=t) (show IsIntegral ℚ t from ⟨f,mon,root⟩)
  have dim : pb.dim=3 := by
    change (minpoly ℚ t).natDegree=3
    rw [←eq]; exact natDegree_X_pow_sub_C
  refine ⟨pb.basis.reindex (finCongr dim),fun i => ?_⟩
  rw [Basis.reindex_apply,pb.basis_eq_pow]
  rfl

theorem expansion {t : ℝ} (B : Basis (Fin 3) ℚ ℚ⟮t⟯)
    (hp : ∀ i, ((B i : ℚ⟮t⟯):ℝ)=t^(i:ℕ)) {e : ℝ} (he : e∈ℚ⟮t⟯) :
    ∃ a b c : ℚ, e=(a:ℝ)+b*t+c*t^2 := by
  let v : ℚ⟮t⟯ := ⟨e,he⟩
  let a := B.repr v
  refine ⟨a 0,a 1,a 2,?_⟩
  have z := congrArg (fun w : ℚ⟮t⟯ => (w:ℝ)) (B.sum_repr v)
  simpa [a,v,Fin.sum_univ_three,Algebra.smul_def,hp] using z.symm

theorem unique_coefficients {t : ℝ} (B : Basis (Fin 3) ℚ ℚ⟮t⟯)
    (hp : ∀ i, ((B i : ℚ⟮t⟯):ℝ)=t^(i:ℕ)) {a b c : ℚ}
    (zero : (a:ℝ)+b*t+c*t^2=0) : a=0 ∧ b=0 ∧ c=0 := by
  let v : Fin 3 → ℚ := ![a,b,c]
  have eq : ∑ i, v i • B i=0 := by
    apply Subtype.ext
    simpa [v,Fin.sum_univ_three,Algebra.smul_def,hp] using zero
  have all := Fintype.linearIndependent_iff.mp B.linearIndependent v eq
  exact ⟨all 0,all 1,all 2⟩

theorem pure_radicals {h m : ℚ} {t e : ℝ} (non : ¬ CubeValue h) (hn : h≠0)
    (ht : t^3=(h:ℝ)) (he : e^3=(m:ℝ)) (inside : e∈ℚ⟮t⟯) :
    (∃ a : ℚ, e=(a:ℝ)) ∨ (∃ b : ℚ, e=(b:ℝ)*t) ∨ ∃ c : ℚ, e=(c:ℝ)*t^2 := by
  obtain ⟨B,hp⟩ := cubic_basis non ht
  obtain ⟨a,b,c,repr⟩ := expansion B hp inside
  let v : ℚ := a^3+h*b^3+h^2*c^3+6*h*a*b*c-m
  let l : ℚ := 3*(a^2*b+h*a*c^2+h*b^2*c)
  let r : ℚ := 3*(a^2*c+a*b^2+h*b*c^2)
  have poly : (v:ℝ)+l*t+r*t^2=0 := by
    dsimp [v,l,r]; push_cast
    rw [repr] at he
    linear_combination he - ((c:ℝ)^3*(t^3+h)+3*b*c^2*t^2+
      (3*a*c^2+3*b^2*c)*t+(b^3+6*a*b*c))*ht
  obtain ⟨_,L,R⟩ := unique_coefficients B hp poly
  dsimp [l,r] at L R
  have eq : a*(b^3-h*c^3)=0 := by linear_combination (b*R-c*L)/3
  rcases mul_eq_zero.mp eq with az|bc
  · subst a
    have z : h*b^2*c=0 := by linear_combination L/3
    rcases mul_eq_zero.mp z with hb|hc
    · have bz : b=0 := by simpa using (mul_eq_zero.mp hb).resolve_left hn
      exact Or.inr (Or.inr ⟨c,by simpa [bz] using repr⟩)
    · exact Or.inr (Or.inl ⟨b,by simpa [hc] using repr⟩)
  · have cz : c=0 := by
      by_contra cn
      apply non
      exact ⟨b/c,by rw [div_pow,div_eq_iff (pow_ne_zero 3 cn)]; linear_combination bc⟩
    have bz : b=0 := by simpa [cz] using bc
    exact Or.inl ⟨a,by simpa [bz,cz] using repr⟩

/-- Exactly the false inverse cubic class is ruled out by the rational
neighbor and Fermat for exponent three. -/
theorem no_reciprocal {x m h : ℚ} (xp : 0<x) (hp : 0<h) (gap : h=m-x^3) :
    ¬∃ c : ℚ, m=c^3*h^2 := by
  rintro ⟨c,eq⟩
  have higher : x ^ 3 < m := by linarith
  apply WholeSquareGenusTen.gap_triple_product_noncube (pow_pos xp 3) higher
  refine ⟨x*c*h,?_⟩
  rw [←gap,eq]; ring

/-- One observed elliptic field signature recovers the ninth rational root.
Here z = u/t, where u is the sextic abscissa and t is the cube root of the gap. -/
theorem ninth_iff {x m h k d : ℚ} (xp : 0<x) (hp : 0<h) (gap : h=m-x^3)
    (non : ¬ CubeValue h) (kn : k≠0) (dp : 0<d) {t e z : ℝ} (tp : 0<t) (ep : 0<e)
    (ht : t^3=(h:ℝ)) (he : e^3=(m:ℝ)) (ze : z=(d:ℝ)*e/t) :
    (∃ a : ℚ, e=(a:ℝ)) ↔ ℚ⟮abscissa k z⟯=ℚ⟮t⟯ := by
  have dn : d≠0 := dp.ne'
  have zp : 0<z := by rw [ze]; positivity
  have zcube : z^3=((d^3*m/h:ℚ):ℝ) := by
    rw [ze,div_pow,mul_pow,ht,he]; push_cast; rfl
  rw [coordinate_field kn zp zcube]
  have mem (L : IntermediateField ℚ ℝ) (a : ℚ) : (a:ℝ)∈L := L.algebraMap_mem a
  constructor
  · rintro ⟨a,ea⟩
    have tsol : t=(d:ℝ)*a/z := by rw [ze,ea]; field_simp [tp.ne',ep.ne',show (a:ℝ)≠0 by simpa [←ea] using ep.ne',show (d:ℝ)≠0 by exact_mod_cast dn]
    exact le_antisymm (adjoin_simple_le_iff.mpr (ze ▸ ea ▸ div_mem (mul_mem (mem _ d) (mem _ a)) (mem_adjoin_simple_self ℚ t)))
      (adjoin_simple_le_iff.mpr (tsol ▸ div_mem (mul_mem (mem _ d) (mem _ a)) (mem_adjoin_simple_self ℚ z)))
  · intro equality
    have zm : z∈ℚ⟮t⟯ := equality ▸ mem_adjoin_simple_self ℚ z
    have esol : e=z*t/d := by rw [ze]; field_simp [tp.ne',show (d:ℝ)≠0 by exact_mod_cast dn]
    have em : e∈ℚ⟮t⟯ := esol ▸ div_mem (mul_mem zm (mem_adjoin_simple_self ℚ t)) (mem _ d)
    rcases pure_radicals non hp.ne' ht he em with ra|⟨b,hb⟩|⟨c,hc⟩
    · exact ra
    · exfalso
      have zr : z=((d*b:ℚ):ℝ) := by rw [ze,hb]; push_cast; field_simp [tp.ne']
      have tq : t∈(⊥ : IntermediateField ℚ ℝ) :=
        (adjoin_simple_le_iff.mp (equality ▸ adjoin_simple_le_iff.mpr (zr ▸ mem _ (d*b))))
      obtain ⟨a,ae⟩ := IntermediateField.mem_bot.mp tq
      exact non ⟨a,by exact_mod_cast (show (a:ℝ)^3=(h:ℝ) by rw [show (a:ℝ)=t from ae,ht])⟩
    · exfalso
      apply no_reciprocal xp hp gap
      refine ⟨c,?_⟩
      have z' : (m:ℝ)=(c:ℝ)^3*(h:ℝ)^2 := by rw [←he,hc,←ht]; ring
      exact_mod_cast z'

#print axioms inverse_coordinate
#print axioms coordinate_field
#print axioms cubic_basis
#print axioms expansion
#print axioms unique_coefficients
#print axioms pure_radicals
#print axioms no_reciprocal
#print axioms ninth_iff
end OMA.SemiMagicCubes.WholeSquareShiftNinthTrace
