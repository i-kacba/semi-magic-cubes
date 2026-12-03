import WholeSquareOuterSlopeCharts

/-! Locating the missing cubic equation and preserving exact crossing contents. -/
namespace OMA.SemiMagicCubes.WholeSquareOuterSlopeChartDefect

open ResearchClaims WholeSquareOuterSlopeCharts WholeSquareConnectedDenominators

abbrev I := Fin 3

def Additive (F : Grid ℤ) : Prop :=
  ∀ i k j l, F i j+F k l=F i l+F k j

def ExactAway (F g : Grid ℤ) (w : Cell) : Prop :=
  ∀ i j, (i,j)≠w → (g i j)^3=F i j

def PrimitiveAway (g : Grid ℤ) (w : Cell) : Prop :=
  ∀ p : ℕ, p.Prime → ¬∀ i j, (i,j)≠w → (p:ℤ)∣g i j

def perimeterCubes (g : Grid ℤ) : Prop :=
  g 2 2^3+g 0 0^3=g 0 2^3+g 2 0^3 ∧
  g 2 1^3+g 0 0^3=g 0 1^3+g 2 0^3 ∧
  g 1 2^3+g 0 0^3=g 0 2^3+g 1 0^3

/-- Across the three perimeter equations, only the chart middle can be
removed. The four corners and four side roots all enter with nonzero coefficient. -/
theorem perimeter_cubes_iff {F g : Grid ℤ} {u v : I} (a : Additive F)
    (b : ExactAway F g (u,v)) :
    perimeterCubes g ↔ (u=1 ∧ v=1) ∨ (g u v)^3=F u v := by
  let d := (g u v)^3-F u v
  have E (i j : I) : (g i j)^3=F i j+(if (i,j)=(u,v) then d else 0) := by
    split
    · rename_i h
      rw [show i=u from congrArg Prod.fst h,show j=v from congrArg Prod.snd h]
      dsimp [d]; ring
    · rename_i h
      rw [b i j h,add_zero]
  have z : ((g u v)^3=F u v) ↔ d=0 := sub_eq_zero.symm
  have x := a 2 0 2 0
  have y := a 2 0 1 0
  have w := a 1 0 2 0
  unfold perimeterCubes
  rw [E 2 2,E 0 0,E 0 2,E 2 0,E 2 1,E 0 1,E 1 2,E 1 0,z]
  have cases : ∀ i : I, i=0 ∨ i=1 ∨ i=2 := by decide +kernel
  rcases cases u with rfl|rfl|rfl <;> rcases cases v with rfl|rfl|rfl <;> simp <;> omega

theorem chart_cubes_iff {F g : Grid ℤ} {u v : I} (a : Additive F)
    (b : ExactAway F g (u,v)) (e f : Axis) :
    perimeterCubes (fun i j => g (e i) (f j)) ↔
      (u=e 1 ∧ v=f 1) ∨ (g u v)^3=F u v := by
  have h : ExactAway (fun i j => F (e i) (f j)) (fun i j => g (e i) (f j))
      (e.symm u,f.symm v) := by
    intro i j k
    apply b
    intro eq
    apply k
    simpa only [Equiv.symm_apply_apply] using
      congrArg (fun z : Cell => (e.symm z.1,f.symm z.2)) eq
  have p := perimeter_cubes_iff (fun i k j l => a (e i) (e k) (f j) (f l)) h
  have eu : e.symm u=1 ↔ u=e 1 := by rw [Equiv.symm_apply_eq]
  have fv : f.symm v=1 ↔ v=f 1 := by rw [Equiv.symm_apply_eq]
  simpa only [eu,fv,Equiv.apply_symm_apply] using p

private theorem other : ∀ i u : I, i≠u → ∃ r : I, r≠i ∧ r≠u := by decide +kernel

/-- One unknown edge cannot disconnect the union of two crossing corners.
Each missing edge can be replaced by the other three edges of its own rectangle. -/
theorem crossing_erase_connect {i j k l u v : I}
    (ui : u≠i) (uk : u≠k) (vj : v≠j) (vl : v≠l) (ik : i≠k) (jl : j≠l) (w : Cell) :
    Connects ((corners i j ∪ corners k l).erase w) := by
  intro r c h x y
  let E := corners i j ∪ corners k l
  have repair (i' j' : I) (inc : corners i' j' ⊆ E) :
      ∀ a ∈ corners i' j', r a.1=c a.2 := by
    rintro ⟨a,b⟩ ab
    by_cases ne : (a,b)≠w
    · exact h _ (Finset.mem_erase.mpr ⟨ne, inc ab⟩)
    · have eq : (a,b)=w := not_ne_iff.mp ne
      have aa := (Finset.mem_filter.mp ab).2
      obtain ⟨r',ri,ra⟩ := other i' a aa.1.symm
      obtain ⟨c',cj,cb⟩ := other j' b aa.2.symm
      have edge (s t : I) (si : s≠i') (tj : t≠j') (different : (s,t)≠(a,b)) : r s=c t :=
        h _ (Finset.mem_erase.mpr ⟨fun z => different (z.trans eq.symm),inc (by simp [corners,si,tj])⟩)
      have A := edge a c' aa.1 cj (fun z => cb (congrArg Prod.snd z))
      have B := edge r' c' ri cj (fun z => ra (congrArg Prod.fst z))
      have C := edge r' b ri aa.2 (fun z => ra (congrArg Prod.fst z))
      exact A.trans (B.symm.trans C)
  have a := repair i j (fun _ z => Finset.mem_union.mpr (Or.inl z))
  have b := repair k l (fun _ z => Finset.mem_union.mpr (Or.inr z))
  have R (s : I) : r s=c v := by
    by_cases si : s=i
    · exact b (s,v) (by simp [corners,si,ik,vl])
    · exact a (s,v) (by simp [corners,si,vj])
  have C (t : I) : r u=c t := by
    by_cases tj : t=j
    · exact b (u,t) (by simp [corners,tj,uk,jl])
    · exact a (u,t) (by simp [corners,tj,ui])
  exact (R x).trans ((R u).symm.trans (C y))

/-- The two clearing scales retain their exact product divisibility even
if the one unavailable cube is replaced by an arbitrary integral root. -/
theorem crossing_content_away {F g : Grid ℤ} {w : Cell} (a : Additive F)
    (b : ExactAway F g w) (prim : PrimitiveAway g w) {i j k l u v : I}
    (ui : u≠i) (uk : u≠k) (vj : v≠j) (vl : v≠l) (ik : i≠k) (jl : j≠l) :
    (content g i j).Coprime (content g k l) ∧
      (content g i j*content g k l:ℕ)∣(g u v).natAbs := by
  have cop : (content g i j).Coprime (content g k l) := by
    change Nat.gcd _ _ = 1
    by_contra ng
    obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd ng
    have d := Nat.dvd_gcd_iff.mp pd
    let r (i : I) : ZMod p := (F i 0 : ℤ)
    let c (j : I) : ZMod p := (F 0 0 : ℤ)-(F 0 j : ℤ)
    have cube (i j : I) : r i-c j=(F i j:ℤ) := by
      have h := congrArg (fun z : ℤ => (z:ZMod p)) (a i 0 j 0)
      dsimp [r,c]
      push_cast at h ⊢
      linear_combination -h
    have e (x : Cell) (hx : x∈(corners i j ∪ corners k l).erase w) : r x.1=c x.2 := by
      have m := Finset.mem_erase.mp hx
      have dv : (p:ℤ)∣g x.1 x.2 := by
        rcases Finset.mem_union.mp m.2 with z|z
        · have u := (Finset.mem_filter.mp z).2
          exact (Int.natCast_dvd_natCast.mpr d.1).trans (content_dvd _ u.1 u.2)
        · have u := (Finset.mem_filter.mp z).2
          exact (Int.natCast_dvd_natCast.mpr d.2).trans (content_dvd _ u.1 u.2)
      apply sub_eq_zero.mp
      rw [cube,←b x.1 x.2 m.1]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (dvd_pow dv (by decide : 3≠0))
    apply prim p hp
    intro s t st
    apply (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow (n:=3)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [b s t st,←cube,sub_eq_zero]
    let colour (z : ZMod p) := decide (r s=z)
    have b := crossing_erase_connect ui uk vj vl ik jl w
      (fun i => colour (r i)) (fun j => colour (c j))
      (fun x hx => congrArg colour (e x hx)) s t
    simpa [colour] using b
  exact ⟨cop, cop.mul_dvd_of_dvd_of_dvd
    (Int.natCast_dvd.mp (content_dvd _ ui vj)) (Int.natCast_dvd.mp (content_dvd _ uk vl))⟩

#print axioms perimeter_cubes_iff
#print axioms chart_cubes_iff
#print axioms crossing_erase_connect
#print axioms crossing_content_away

end OMA.SemiMagicCubes.WholeSquareOuterSlopeChartDefect
