import WholeSquarePolarGrid
import WholeSquarePolarComplement
import WholeSquareCyclicWeighted

/-! The two inverse-content regimes and their exact product on the diagonal. -/
namespace OMA.SemiMagicCubes.WholeSquarePolarFar

open ResearchClaims PrimitiveRoots WholeSquarePhysicalScale
open WholeSquarePolarGrid WholeSquarePolarHeight WholeSquarePolarSharpness
open WholeSquareReverseRowConjugate

def loss (h : Fin 3 → ℤ) := polarV h*polarD h + (2*polarV h-polarD h)*polarTail h
def terminal (h : Fin 3 → ℤ) := 3*(polarV h)^2-loss h
def inverseContent (h : Fin 3 → ℤ) := terminal h / h 2

theorem inverse_exact {h : Fin 3 → ℤ} (pos : ∀ b, 0 < h b) (ord : StrictMono h)
    (prim : content (h 0) (h 1) (h 2)=1) :
    0 < inverseContent h ∧ h 2 * inverseContent h=terminal h ∧
      terminal h<3*(polarV h)^2 := by
  let c := polarV h
  let a := polar (h 0) (h 1) (h 2)/polarContent (h 0) (h 1) (h 2)
  let b := polar (h 1) (h 2) (h 0)/polarContent (h 0) (h 1) (h 2)
  have e : terminal h=c^2-a*b := by
    change 3*c^2-(c*(2*c+a)+(2*c-(2*c+a))*(c-b))=c^2-a*b
    ring
  have inv := inverse_height (pos 0) (ord (by decide : (0:Fin 3)<1))
    (ord (by decide : (1:Fin 3)<2))
  dsimp only at inv
  rw [prim,Int.ediv_one] at inv
  have p : h 2 ∣ terminal h := by rw [e]; exact inv.2.1
  have pe : h 2*inverseContent h=terminal h := Int.mul_ediv_cancel' p
  have zpos : 0 < terminal h := by rw [e]; exact (pos 2).trans_le inv.2.2.1
  have bound : terminal h<3*c^2 := by rw [e]; exact inv.2.2.2.1
  exact ⟨pos_of_mul_pos_right (pe ▸ zpos) (pos 2).le,pe,bound⟩

/-- Failing the strict threshold is exactly one of these two mechanisms.
The inverse-content case always fails it strictly. -/
theorem far_iff {h : Fin 3 → ℤ} (pos : ∀ b, 0 < h b) (ord : StrictMono h)
    (prim : content (h 0) (h 1) (h 2)=1) :
    2*h 2 ≤ 3*(polarV h)^2 ↔
      2 ≤ inverseContent h ∨ (inverseContent h=1 ∧ 3*(polarV h)^2 ≤ 2*loss h) := by
  obtain ⟨ip,eq,bound⟩ := inverse_exact pos ord prim
  constructor
  · intro l
    by_cases large : 2 ≤ inverseContent h
    · exact Or.inl large
    · have one : inverseContent h=1 := by omega
      refine Or.inr ⟨one,?_⟩
      rw [one,mul_one,terminal] at eq
      linarith only [eq,l]
  · rintro (large|⟨one,l⟩)
    · have le := mul_le_mul_of_nonneg_left large (pos 2).le
      linarith only [le,eq,bound]
    · rw [one,mul_one,terminal] at eq
      linarith only [l,eq]

theorem real_far_defect {h : Fin 3 → ℤ} (pos : ∀ b, 0 < h b) (ord : StrictMono h)
    (l : 3*(polarV h)^2 ≤ 2*loss h) : polarV h ≤ 2*polarD h := by
  obtain ⟨cp,vp,rp,dp⟩ := polar_signs pos ord
  have vd : polarTail h ≤ polarD h := by omega
  have d0 : 0 ≤ polarD h := vp.le.trans vd
  have t := mul_le_mul_of_nonneg_left vd (sub_nonneg.mpr dp.le)
  have lt : 3*polarV h*polarV h ≤ 6*polarV h*polarD h := by
    unfold loss at l
    nlinarith only [l,t,sq_nonneg (polarD h)]
  have l' : (3*polarV h)*polarV h ≤ (3*polarV h)*(2*polarD h) := by linarith only [lt]
  exact (mul_le_mul_iff_right₀ (show 0<3*polarV h by positivity)).mp l'

/-- The selected crossing retains both inverse multiplicities and both
exact real loss factors. -/
theorem crossing_product {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    (i j : Fin 3) :
    let h := rowPrimitive g i
    let k := colPrimitive g j
    g 2 2*(crossGcd g i j:ℤ)*(inverseContent h*inverseContent k) ≤ terminal h*terminal k := by
  dsimp only
  obtain ⟨_,_,_,_,_,_,⟨hp,ho,hc⟩,⟨kp,ko,kc⟩⟩ := grid_lines hg prim i j
  obtain ⟨ih,eh,_⟩ := inverse_exact hp ho hc
  obtain ⟨ik,ek,_⟩ := inverse_exact kp ko kc
  have t := WholeSquarePolarComplement.crossed_with_inverse_contents hg prim i j ih.le ik.le
    (A:=terminal (rowPrimitive g i)) (B:=terminal (colPrimitive g j))
    (by simpa only [mul_comm,rowPrimitive] using eh.le)
    (by simpa only [mul_comm,colPrimitive] using ek.le)
  rwa [Int.natAbs_of_nonneg (hg.2.1 2 2).le] at t

/-- The arithmetic and real alternatives for a crossing are disjoint.
Either a second polar has extra content, or both inverse scales
are one and at least one exact real loss is large. -/
theorem crossing_far_iff {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    (i j : Fin 3) :
    let h := rowPrimitive g i
    let k := colPrimitive g j
    (2*h 2 ≤ 3*(polarV h)^2 ∨ 2*k 2 ≤ 3*(polarV k)^2) ↔
      (2 ≤ inverseContent h ∨ 2 ≤ inverseContent k) ∨
      (inverseContent h=1 ∧ inverseContent k=1 ∧
        (3*(polarV h)^2 ≤ 2*loss h ∨ 3*(polarV k)^2 ≤ 2*loss k)) := by
  dsimp only
  obtain ⟨_,_,_,_,_,_,⟨hp,ho,hc⟩,⟨kp,ko,kc⟩⟩ := grid_lines hg prim i j
  rw [far_iff hp ho hc,far_iff kp ko kc]
  have ph := (inverse_exact hp ho hc).1
  have pk := (inverse_exact kp ko kc).1
  constructor
  · intro l
    by_cases h : 2 ≤ inverseContent (rowPrimitive g i)
    · exact Or.inl (Or.inl h)
    by_cases k : 2 ≤ inverseContent (colPrimitive g j)
    · exact Or.inl (Or.inr k)
    exact Or.inr ⟨by omega,by omega,by tauto⟩
  · rintro (l|l)
    · rcases l with l|l
      · exact Or.inl (Or.inl l)
      · exact Or.inr (Or.inl l)
    · rcases l with ⟨h,k,l|l⟩
      · exact Or.inl (Or.inr ⟨h,l⟩)
      · exact Or.inr (Or.inr ⟨k,l⟩)

/-- Multiplication over the three identity crossings uses every row and
column exactly once. -/
theorem all_line_product {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g) :
    let h := rowPrimitive g
    let k := colPrimitive g
    (g 2 2)^3 * (∏ i : Fin 3, (crossGcd g i i:ℤ)) *
      (∏ i : Fin 3, inverseContent (h i)*inverseContent (k i)) ≤
      ∏ i : Fin 3, terminal (h i)*terminal (k i) := by
  dsimp only
  have t : ∀ i : Fin 3,
      g 2 2*(crossGcd g i i:ℤ)*(inverseContent (rowPrimitive g i)*inverseContent (colPrimitive g i)) ≤
        terminal (rowPrimitive g i)*terminal (colPrimitive g i) :=
    fun i => crossing_product hg prim i i
  have p (i : Fin 3) : 0 ≤
      g 2 2*(crossGcd g i i:ℤ)*(inverseContent (rowPrimitive g i)*inverseContent (colPrimitive g i)) := by
    obtain ⟨_,_,_,_,_,_,⟨hp,ho,hc⟩,⟨kp,ko,kc⟩⟩ := grid_lines hg prim i i
    have gh := (inverse_exact hp ho hc).1
    have gk := (inverse_exact kp ko kc).1
    have zp := hg.2.1 2 2
    positivity
  have prod := Finset.prod_le_prod (s:=Finset.univ) (fun i _ => p i) (fun i _ => t i)
  calc
    _ = ∏ i : Fin 3, g 2 2*(crossGcd g i i:ℤ)*
      (inverseContent (rowPrimitive g i)*inverseContent (colPrimitive g i)) := by
      simp only [Fin.prod_univ_three]
      ring
    _ ≤ _ := prod

/-- Restoring physical scales in the product cancels the exact
inverse contents against the terminal polar factors. -/
theorem all_line_cancel {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g) :
    let h := rowPrimitive g
    let k := colPrimitive g
    (∏ i : Fin 3, (rowScale g i:ℤ)*(colScale g i:ℤ)) *
      (∏ i : Fin 3, terminal (h i)*terminal (k i)) =
    (∏ i : Fin 3, inverseContent (h i)*inverseContent (k i)) *
      (∏ i : Fin 3, g i 2*g 2 i) := by
  dsimp only
  rw [←Finset.prod_mul_distrib,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  obtain ⟨_,ex,ey,_,_,_,⟨hp,ho,hc⟩,⟨kp,ko,kc⟩⟩ := grid_lines hg prim i i
  have he := (inverse_exact hp ho hc).2.1
  have ke := (inverse_exact kp ko kc).2.1
  rw [←he,←ke,ex 2,ey 2]
  ring

open WholeSquareCyclicContent (scale scale_dvd)

private theorem row_scale_dvd {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    (i : Fin 3) : scale g i ∣ (rowScale g i:ℤ) := by
  change scale g i ∣ WholeSquarePolarHeight.content (g i 0) (g i 1) (g i 2)
  have h (j : Fin 3) : scale g i ∣ g i j := (dvd_mul_right ..).trans (scale_dvd hg prim i j)
  exact Int.dvd_coe_gcd (h 0) (Int.dvd_coe_gcd (h 1) (h 2))

/-- The normalized cell retains only the two remaining line multipliers
and the primitive intersection gcd. -/
theorem residual_contents {g u : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    (fac : ∀ i j, g i j=(scale g i*scale (WholeSquareCyclicContent.flip g) j)*u i j) :
    ∃ a b : Fin 3 → ℤ, (∀ i, 0<a i) ∧ (∀ j, 0<b j) ∧
      (∀ i, (rowScale g i:ℤ)=scale g i*a i) ∧ (∀ j, (colScale g j:ℤ)=scale (WholeSquareCyclicContent.flip g) j*b j) ∧
      ∀ i j, u i j=a i*b j*(crossGcd g i j:ℤ) := by
  have fprim : Primitive (WholeSquareCyclicContent.flip g) := fun p hp h => prim p hp (fun i j => h j i)
  choose a ha using row_scale_dvd hg prim
  have cdiv (j : Fin 3) : scale (WholeSquareCyclicContent.flip g) j ∣ (colScale g j:ℤ) :=
    row_scale_dvd (AxialSearch.transpose_grid hg) fprim j
  choose b hb using cdiv
  have s (i : Fin 3) := WholeSquareCyclicContent.scale_pos hg.2.1 i
  have t (j : Fin 3) := WholeSquareCyclicContent.scale_pos (g:=WholeSquareCyclicContent.flip g) (fun i j => hg.2.1 j i) j
  refine ⟨a,b,?_,?_,ha,hb,?_⟩
  · intro i
    have p := (grid_lines hg prim i 0).1.1
    rw [ha] at p
    exact pos_of_mul_pos_right p (s i).le
  · intro j
    have p := (grid_lines hg prim 0 j).1.2.1
    rw [hb] at p
    exact pos_of_mul_pos_right p (t j).le
  · intro i j
    have p := (grid_lines hg prim i j).2.2.2.1
    apply mul_right_cancel₀ (mul_pos (s i) (t j)).ne'
    rw [ha,hb,fac] at p
    linear_combination p

/-- This is the exact part of the strip-normalized identity score seen
by the product of crossing gcds. -/
theorem identity_score {g u : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    (fac : ∀ i j, g i j=(scale g i*scale (WholeSquareCyclicContent.flip g) j)*u i j) :
    ∃ a b : Fin 3 → ℤ, (∀ i, 0<a i) ∧ (∀ j, 0<b j) ∧
      (∀ i, (rowScale g i:ℤ)=scale g i*a i) ∧ (∀ j, (colScale g j:ℤ)=scale (WholeSquareCyclicContent.flip g) j*b j) ∧
      (∏ i, u i i)=(∏ i, a i)*(∏ j, b j)*(∏ i, (crossGcd g i i:ℤ)) := by
  obtain ⟨a,b,ap,bp,ha,hb,eq⟩ := residual_contents hg prim fac
  refine ⟨a,b,ap,bp,ha,hb,?_⟩
  simp only [Fin.prod_univ_three,eq]
  ring

/-- The exact polar product with the strip factors restored is
equivalent to the product of two normalized rectangle bounds. -/
theorem product_iff_rectangle {g u : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    (fac : ∀ i j, g i j=(scale g i*scale (WholeSquareCyclicContent.flip g) j)*u i j) :
    let h := rowPrimitive g
    let k := colPrimitive g
    ((g 2 2)^3 * (∏ i : Fin 3, (crossGcd g i i:ℤ)) *
      (∏ i : Fin 3, inverseContent (h i)*inverseContent (k i)) ≤
      ∏ i : Fin 3, terminal (h i)*terminal (k i)) ↔
      u 0 0*u 1 1*(u 2 2)^2 ≤ u 0 2*u 1 2*u 2 0*u 2 1 := by
  dsimp only
  let W : ℤ := ∏ i : Fin 3, (crossGcd g i i:ℤ)
  let Λ : ℤ := ∏ i : Fin 3, inverseContent (rowPrimitive g i)*inverseContent (colPrimitive g i)
  let F : ℤ := ∏ i : Fin 3, terminal (rowPrimitive g i)*terminal (colPrimitive g i)
  let P : ℤ := ∏ i : Fin 3, (rowScale g i:ℤ)*(colScale g i:ℤ)
  let T : ℤ := ∏ i : Fin 3, g i i
  let G : ℤ := ∏ i : Fin 3, g i 2*g 2 i
  have Pp : 0 < P := Finset.prod_pos fun i _ =>
    mul_pos (grid_lines hg prim i i).1.1 (grid_lines hg prim i i).1.2.1
  have lp : 0 < Λ := Finset.prod_pos fun i _ => by
    obtain ⟨_,_,_,_,_,_,⟨hp,ho,hc⟩,⟨kp,ko,kc⟩⟩ := grid_lines hg prim i i
    exact mul_pos (inverse_exact hp ho hc).1 (inverse_exact kp ko kc).1
  have hit (i : Fin 3) : g i i=(rowScale g i:ℤ)*(colScale g i:ℤ)*(crossGcd g i i:ℤ) :=
    (grid_lines hg prim i i).2.2.2.1
  have pt : P*W=T := by
    dsimp only [P,W,T]
    rw [←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    exact (hit i).symm
  have pf : P*F=Λ*G := all_line_cancel hg prim
  let a := scale g
  let b := scale (WholeSquareCyclicContent.flip g)
  have ap (i : Fin 3) : 0 < a i := WholeSquareCyclicContent.scale_pos hg.2.1 i
  have bp (i : Fin 3) : 0 < b i :=
    WholeSquareCyclicContent.scale_pos (g:=WholeSquareCyclicContent.flip g) (fun i j => hg.2.1 j i) i
  have up : 0 < u 2 2 := pos_of_mul_pos_right (fac 2 2 ▸ hg.2.1 2 2) (mul_pos (ap 2) (bp 2)).le
  let Q := (a 2*b 2)^3*(a 0*b 0)*(a 1*b 1)*(a 2*b 2)*(u 2 2)^2
  have Qp : 0 < Q := by
    dsimp only [Q]
    exact mul_pos (mul_pos (mul_pos (mul_pos (pow_pos (mul_pos (ap 2) (bp 2)) 3)
      (mul_pos (ap 0) (bp 0))) (mul_pos (ap 1) (bp 1))) (mul_pos (ap 2) (bp 2))) (pow_pos up 2)
  have left : (g 2 2)^3*T=Q*(u 0 0*u 1 1*(u 2 2)^2) := by
    dsimp only [T,Q,a,b]
    simp only [Fin.prod_univ_three,fac]
    ring
  have right : G=Q*(u 0 2*u 1 2*u 2 0*u 2 1) := by
    dsimp only [G,Q,a,b]
    simp only [Fin.prod_univ_three,fac]
    ring
  change (g 2 2)^3*W*Λ ≤ F ↔ _
  calc
    _ ↔ P*((g 2 2)^3*W*Λ) ≤ P*F := (mul_le_mul_iff_right₀ Pp).symm
    _ ↔ Λ*((g 2 2)^3*T) ≤ Λ*G := by
      rw [pf,show P*((g 2 2)^3*W*Λ)=Λ*((g 2 2)^3*(P*W)) by ring,pt]
    _ ↔ (g 2 2)^3*T ≤ G := mul_le_mul_iff_right₀ lp
    _ ↔ _ := by rw [left,right,mul_le_mul_iff_right₀ Qp]

#print axioms inverse_exact
#print axioms far_iff
#print axioms real_far_defect
#print axioms crossing_product
#print axioms crossing_far_iff
#print axioms all_line_product
#print axioms all_line_cancel
#print axioms residual_contents
#print axioms identity_score
#print axioms product_iff_rectangle

end OMA.SemiMagicCubes.WholeSquarePolarFar
