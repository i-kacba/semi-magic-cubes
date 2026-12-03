import WholeSquareHesseCuspGrid
import WholeSquareIdentityHesse

/-! Transfer from the explicit score cutoff to primitive grids. -/
namespace OMA.SemiMagicCubes.WholeSquareHesseCusp

open ResearchClaims WholeSquarePrimitiveFiniteness WholeSquareCyclicGrowth
open WholeSquareCanonicalCyclic (cycle trGrid)
open WholeSquareCanonicalFibres (content)
open WholeSquareIdentityHesse (evenKey oddKey TransversalFinite)
open WholeSquareProjectiveUniform (normalize)
open WholeSquareTwistMenuDescent (evenP oddP)

theorem top_score {k u v p q r : ℤ} (s : Scores k u v p q r) : r < 2*u^2 := by
  let D := k*u-p*q
  have pp := s.kp.trans s.kp'
  have qp := pp.trans_le s.pq
  have up := qp.trans s.qu
  have vp := up.trans_le s.uv
  have dp : 0<D := (split_gap s).1
  have g : 3*D*v^3<k*u^4 := (split_gap s).2
  have ku := ((s.kp'.trans_le s.pq).trans s.qu).le
  have mono := Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)
  have vs : v < u^2 := by
    apply mono.lt_iff_lt.mp
    calc v^3 ≤ (3*D)*v^3 := by
            simpa using mul_le_mul_of_nonneg_right (show 1≤3*D by omega) (pow_pos vp 3).le
         _ < k*u^4 := g
         _ ≤ u*u^4 := mul_le_mul_of_nonneg_right ku (pow_pos up 4).le
         _ ≤ _ := by
           have h := pow_le_pow_right₀ (show 1≤u by omega) (show 5≤6 by decide)
           linear_combination h
  have rsmall : r<2*v := by
    apply mono.lt_iff_lt.mp
    nlinarith only [s.cubes,mono s.kp',mono.monotone s.uv,pow_pos vp 3,pow_pos qp 3]
  omega

private def profile (g : Grid ℤ) : Fin 6 → ℤ :=
  ![score a g, score b g, score c g, score x g, score y g, score z g]

private theorem keys {g : Grid ℤ} (hg : g ∈ candidates) :
    let f := fun i : Fin 6 => (profile g i : ℚ)/(profile g 0 : ℚ)
    evenKey g=(f 2,f 1) ∧ oddKey g=(f 4,f 3,f 5) := by
  obtain ⟨ea,eb,ec,ex,ey,ez⟩ := scale_scores hg
  have zn : (g 0 0 : ℚ)≠0 := by exact_mod_cast (hg.1.2.1 0 0).ne'
  have gn : (content g : ℚ)≠0 := by exact_mod_cast (WholeSquareCanonicalFibres.computed_budget hg).1.ne'
  have kn : (score a g : ℚ)≠0 := by exact_mod_cast (grid_scores hg).kp.ne'
  have ratio (f : Grid ℤ → ℤ) (eq : f g=(content g : ℤ)^2*score f g) :
      (((f g:ℚ)/(g 0 0 : ℚ)^3)/((a g:ℚ)/(g 0 0 : ℚ)^3))=(score f g:ℚ)/(score a g:ℚ) := by
    rw [eq,ea]; push_cast; field_simp [gn,zn,kn]
  have normE (i j k : Fin 3) : normalize g 0 i*normalize g 1 j*normalize g 2 k=
      ((g 0 i*g 1 j*g 2 k:ℤ):ℚ)/(g 0 0:ℚ)^3 := by
    dsimp [WholeSquareProjectiveUniform.normalize]; push_cast; field_simp [zn]
  have rc := ratio c ec
  rw [show c g=g 0 1*g 1 2*g 2 0 by dsimp [c,cycle,trGrid]; ring] at rc
  dsimp only [evenKey,oddKey,evenP,oddP]
  simp only [normE]
  refine ⟨Prod.ext ?_ ?_,Prod.ext ?_ (Prod.ext ?_ ?_)⟩ <;>
    first | exact rc | exact ratio b eb | exact ratio x ex | exact ratio y ey | exact ratio z ez

/-- Only the previously described fixed-projective-sextuple Faltings input is used. -/
theorem finite_smaller_cycle (fibres : TransversalFinite) (N : ℤ) :
    {g ∈ candidates | smallerCycle g≤N}.Finite := by
  let I := Set.Icc (1:ℤ) (2*N^2)
  let menus := {v : Fin 6 → ℤ | ∀ i, v i∈I}
  have fm : menus.Finite := Set.Finite.pi' (fun _ => Set.finite_Icc _ _)
  let fibre (v : Fin 6 → ℤ) :=
    let f := fun i : Fin 6 => (v i:ℚ)/(v 0:ℚ)
    {g ∈ candidates | evenKey g=(f 2,f 1) ∧ oddKey g=(f 4,f 3,f 5)}
  apply (fm.biUnion (fun v _ => (show (fibre v).Finite from fibres _ _))).subset
  rintro g ⟨hg,h⟩
  have s := grid_scores hg
  have kp := s.kp
  have pk := s.kp'
  have pq := s.pq
  have qu := s.qu
  have uv := s.uv
  have vr := s.vr
  have up := ((kp.trans pk).trans_le pq).trans qu
  have cap := (top_score s).le.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ up.le h 2) (by decide : (0:ℤ)≤2))
  dsimp only [smallerCycle,largerCycle] at kp pk pq qu uv vr cap
  have mem : profile g ∈ menus := by
    intro i
    fin_cases i
    · change 1 ≤ score a g ∧ score a g≤2*N^2; constructor <;> omega
    · change 1 ≤ score b g ∧ score b g≤2*N^2; constructor <;> omega
    · change 1 ≤ score c g ∧ score c g≤2*N^2; constructor <;> omega
    · change 1 ≤ score x g ∧ score x g≤2*N^2; constructor <;> omega
    · change 1 ≤ score y g ∧ score y g≤2*N^2; constructor <;> omega
    · change 1 ≤ score z g ∧ score z g≤2*N^2; constructor <;> omega
  exact Set.mem_iUnion₂.mpr ⟨_,mem,hg,keys hg⟩

theorem finite_subcritical (fibres : TransversalFinite) {B : ℤ} (bp : 0<B) :
    {g ∈ candidates | (max (score a g) (splitGap g))^97≤B*smallerCycle g}.Finite := by
  apply (finite_smaller_cycle fibres (cutoff*(B*cutoff)^96)).subset
  rintro g ⟨hg,h⟩
  exact ⟨hg,(subcritical hg bp h).2⟩

#print axioms top_score
#print axioms finite_smaller_cycle
#print axioms finite_subcritical
end OMA.SemiMagicCubes.WholeSquareHesseCusp
