import WholeSquareCornerRatioLine

/-! A fixed nontrivial power class works when the observed ratio
pins one completion coordinate to a finite set. -/
namespace OMA.SemiMagicCubes.WholeSquareCornerRatioPower

open WholeSquareCornerRatioLine

/-- External Faltings input for Y^3 = k T^(3n) + d. Its smooth
projective model has genus 3n-2 when k and d are nonzero. -/
def PowerFinite : Prop :=
  ∀ (n : ℕ) (k d : ℚ), 2≤n → k≠0 → d≠0 →
    {t : ℚ | ∃ y : ℚ, y^3=k*t^(3*n)+d}.Finite

/-- An exterior entry on a side, compared to a fixed corner. The two
positions on this side differ by the fixed nonzero offset b-a. -/
theorem finite_value_power (fp : PowerFinite) {n : ℕ} (hn : 2≤n)
    {k a b : ℚ} (kn : k≠0) (ab : a≠b) :
    {x : ℚ | ∃ t z : ℚ, x+a=k*t^(3*n) ∧ z^3=x+b}.Finite := by
  apply ((fp n k (b-a) hn kn (sub_ne_zero.mpr ab.symm)).image
    (fun t => k*t^(3*n)-a)).subset
  rintro x ⟨t,z,e,h⟩
  refine ⟨t,⟨z,?_⟩,?_⟩ <;> linarith only [e,h]

/-- A ratio within one exterior side. The selected orientation is
x/(x+B); inversion of the root ratio replaces the power class by its inverse. -/
theorem finite_pair_power (fp : PowerFinite) {n : ℕ} (hn : 2≤n)
    {k B : ℚ} (kn : k≠0) (Bn : B≠0) :
    {x : ℚ | (∃ v : ℚ, v^3=x+B) ∧ ∃ t : ℚ, x=k*t^(3*n)*(x+B)}.Finite := by
  have c0 : -(k/B)≠0 := neg_ne_zero.mpr (div_ne_zero kn Bn)
  have f := fp n (-(k/B)) (1/B) hn c0 (div_ne_zero one_ne_zero Bn)
  apply (f.image (fun t => k*t^(3*n)*B/(1-k*t^(3*n)))).subset
  rintro x ⟨⟨v,ev⟩,t,rel⟩
  have e : B=(1-k*t^(3*n))*v^3 := by
    rw [ev]
    linear_combination -rel
  have v0 : v≠0 := by
    intro h
    exact Bn (by simpa [h] using e)
  have d0 : 1-k*t^(3*n)≠0 := by
    intro h
    exact Bn (by simpa [h] using e)
  refine ⟨t,⟨1/v,?_⟩,((eq_div_iff d0).2 ?_).symm⟩
  · rw [div_pow,one_pow,show -(k/B)*t^(3*n)+1/B=(1-k*t^(3*n))/B by ring]
    exact (div_eq_div_iff (pow_ne_zero _ v0) Bn).2 (by simpa using e)
  · linear_combination rel

theorem finite_completions_x (fg : GenusTwoFinite) {A H V : ℚ}
    (ap : 0<A) (hp : 0<H) (vp : 0<V) {S : Set ℚ} (fs : S.Finite) :
    {p ∈ completions A H V | p.1∈S}.Finite := by
  apply (fs.biUnion (t:=fun s => slice A H V 1 0 s) (fun s _ =>
    line_finite fg ap hp vp (Or.inl one_ne_zero))).subset
  rintro p ⟨h,hs⟩
  exact Set.mem_iUnion₂.mpr ⟨p.1,hs,h,by simp⟩

theorem finite_completions_u (fg : GenusTwoFinite) {A H V : ℚ}
    (ap : 0<A) (hp : 0<H) (vp : 0<V) {S : Set ℚ} (fs : S.Finite) :
    {p ∈ completions A H V | p.2∈S}.Finite := by
  apply (fs.biUnion (t:=fun s => slice A H V 0 1 s) (fun s _ =>
    line_finite fg ap hp vp (Or.inr one_ne_zero))).subset
  rintro p ⟨h,hs⟩
  exact Set.mem_iUnion₂.mpr ⟨p.2,hs,h,by simp⟩

theorem finite_side_value_completions (fp : PowerFinite) (fg : GenusTwoFinite)
    {n : ℕ} (hn : 2≤n) {A H V k : ℚ} (ap : 0<A) (hp : 0<H) (vp : 0<V)
    (kn : k≠0) (upper : Bool) :
    {p ∈ completions A H V | ∃ t : ℚ, p.1+(if upper then H else 0)=k*t^(3*n)}.Finite := by
  cases upper
  · apply (finite_completions_x fg ap hp vp (finite_value_power fp hn
      (a:=0) (b:=H) kn hp.ne)).subset
    rintro p ⟨hc,t,ht⟩
    obtain ⟨z,hz⟩ := hc.2 1
    exact ⟨hc,t,z,ht,hz⟩
  · apply (finite_completions_x fg ap hp vp (finite_value_power fp hn
      (a:=H) (b:=0) kn hp.ne')).subset
    rintro p ⟨hc,t,ht⟩
    obtain ⟨z,hz⟩ := hc.2 0
    exact ⟨hc,t,z,ht,by simpa [values] using hz⟩

theorem finite_side_pair_completions (fp : PowerFinite) (fg : GenusTwoFinite)
    {n : ℕ} (hn : 2≤n) {A H V k : ℚ} (ap : 0<A) (hp : 0<H) (vp : 0<V) (kn : k≠0) :
    {p ∈ completions A H V | ∃ t : ℚ, p.1=k*t^(3*n)*(p.1+H)}.Finite := by
  apply (finite_completions_x fg ap hp vp (finite_pair_power fp hn kn hp.ne')).subset
  rintro p ⟨hc,t,ht⟩
  exact ⟨hc,hc.2 1,t,ht⟩

#print axioms finite_value_power
#print axioms finite_pair_power
#print axioms finite_completions_x
#print axioms finite_completions_u
#print axioms finite_side_value_completions
#print axioms finite_side_pair_completions

end OMA.SemiMagicCubes.WholeSquareCornerRatioPower
