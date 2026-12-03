import WholeSquareCanonicalPrimitive

/-! The critical canonical-height slice reduces to rational points on a
finite collection of explicit genus-four curves. -/
namespace OMA.SemiMagicCubes.WholeSquareCanonicalFibres

open ResearchClaims WholeSquarePrimitiveFiniteness WholeSquareCanonicalPrimitive
open WholeSquareProjectiveUniform (normalize normalize_inj normalize_mem)

def fibre (r : ℚ) : Set (ℚ × ℚ) := {p | p.2^3*((r*p.1)^3-1)=p.1^3-1}

/-- External input from Riemann--Hurwitz and Faltings. -/
def FibreFinite : Prop := ∀ r : ℚ, 0<r → r<1 → (fibre r).Finite

def rect (g : Grid ℤ) (j : Fin 3) : ℚ × ℚ := (normalize g 0 j, normalize g j 0)
def ratio (g : Grid ℤ) (j : Fin 3) : ℚ :=
  (g 0 0:ℚ)*g j j/((g 0 j:ℚ)*g j 0)

theorem rectangle_det {a b c d : ℚ} (h : d^3+a^3=c^3+b^3) :
    (b*c)^3-(a*d)^3=(b^3-a^3)*(c^3-a^3) := by
  linear_combination -a^3*h

theorem ordered_rectangle {a b c d : ℚ} (ap : 0<a) (bp : 0<b) (cp : 0<c) (dp : 0<d)
    (ab : a<b) (ac : a<c) (h : d^3+a^3=c^3+b^3) :
    0<a*d/(b*c) ∧ a*d/(b*c)<1 ∧ (b/a,c/a) ∈ fibre (a*d/(b*c)) := by
  have mono := Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)
  have gap := mul_pos (sub_pos.mpr (mono ab)) (sub_pos.mpr (mono ac))
  rw [← rectangle_det h] at gap
  change 0<a*d/(b*c) ∧ a*d/(b*c)<1 ∧ (c/a)^3*((a*d/(b*c)*(b/a))^3-1)=(b/a)^3-1
  refine ⟨div_pos (mul_pos ap dp) (mul_pos bp cp),
    (div_lt_one (mul_pos bp cp)).mpr (mono.lt_iff_lt.mp (sub_pos.mp gap)),?_⟩
  have cancel : a*d/(b*c)*(b/a)=d/c := by field_simp [bp.ne',cp.ne',ap.ne']
  rw [cancel]
  field_simp [ap.ne',cp.ne']
  first | linear_combination c^3*h | linear_combination h

theorem rectangle_fibre {g : Grid ℤ} (hg : g ∈ candidates) {j : Fin 3} (hj : 0<j) :
    0<ratio g j ∧ ratio g j<1 ∧ rect g j ∈ fibre (ratio g j) := by
  let a : ℚ := g 0 0
  let b : ℚ := g 0 j
  let c : ℚ := g j 0
  let d : ℚ := g j j
  have ap : 0<a := by dsimp [a]; exact_mod_cast hg.1.2.1 0 0
  have bp : 0<b := by dsimp [b]; exact_mod_cast hg.1.2.1 0 j
  have cp : 0<c := by dsimp [c]; exact_mod_cast hg.1.2.1 j 0
  have dp : 0<d := by dsimp [d]; exact_mod_cast hg.1.2.1 j j
  have ab : a<b := by dsimp [a,b]; exact_mod_cast hg.1.2.2.1 0 hj
  have ac : a<c := by dsimp [a,c]; exact_mod_cast hg.1.2.2.2.1 0 hj
  have h : d^3+a^3=c^3+b^3 := by dsimp [a,b,c,d]; exact_mod_cast hg.1.2.2.2.2 j j
  exact ordered_rectangle ap bp cp dp ab ac h

def key (g : Grid ℤ) := (rect g 1,rect g 2)

theorem rect_inj : Set.InjOn key candidates := by
  intro g hg h hh eq
  have a := (normalize_mem hg).2
  have b := (normalize_mem hh).2
  have get1 := congrArg (fun z : (ℚ×ℚ)×(ℚ×ℚ) => z.1.1) eq
  have get2 := congrArg (fun z : (ℚ×ℚ)×(ℚ×ℚ) => z.2.1) eq
  have get3 := congrArg (fun z : (ℚ×ℚ)×(ℚ×ℚ) => z.1.2) eq
  have get4 := congrArg (fun z : (ℚ×ℚ)×(ℚ×ℚ) => z.2.2) eq
  have row (j : Fin 3) : normalize g 0 j=normalize h 0 j := by
    fin_cases j
    · exact a.trans b.symm
    · exact get1
    · exact get2
  have col (i : Fin 3) : normalize g i 0=normalize h i 0 := by
    fin_cases i
    · exact a.trans b.symm
    · exact get3
    · exact get4
  apply normalize_inj hg hh
  funext i j
  apply (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).injective
  have eg := (normalize_mem hg).1.2.2.2.2 i j
  rw [col i,row j,row 0] at eg
  linarith [(normalize_mem hh).1.2.2.2.2 i j]

theorem finite_two_ratios (faltings : FibreFinite) {T : Set ℚ} (ft : T.Finite) :
    {g ∈ candidates | ratio g 1 ∈ T ∧ ratio g 2 ∈ T}.Finite := by
  let good := T ∩ Set.Ioo 0 1
  have fg : good.Finite := ft.subset Set.inter_subset_left
  let vals := ⋃ r ∈ good, fibre r
  have fv : vals.Finite := fg.biUnion fun r hr => faltings r hr.2.1 hr.2.2
  apply Set.Finite.of_injOn (f:=key) (ht:=fv.prod fv)
  · rintro g ⟨hg,h1,h2⟩
    have mem {j : Fin 3} (p : 0<j) (m : ratio g j ∈ T) : rect g j ∈ vals := by
      obtain ⟨rp,rs,fr⟩ := rectangle_fibre hg p
      exact Set.mem_iUnion₂.mpr ⟨ratio g j,⟨m,rp,rs⟩,fr⟩
    exact ⟨mem (by decide) h1,mem (by decide) h2⟩
  · exact rect_inj.mono (fun _ hg => hg.1)

/-- The upper threshold M² ≤ BZ is exactly the squared critical budget. -/
theorem critical_finite (faltings : FibreFinite) (B : ℤ) :
    {g ∈ candidates | ∃ G M : ℤ, 0<G ∧ Budget g G M ∧ M^2≤B*g 2 2}.Finite := by
  let interval := Set.Icc (1:ℤ) B
  let T := (fun z : ℤ×ℤ => (z.1:ℚ)/(z.2:ℚ)) '' (interval ×ˢ interval)
  have fi : interval.Finite := Set.finite_Icc _ _
  apply (finite_two_ratios faltings (T:=T) ((fi.prod fi).image _)).subset
  rintro g ⟨hg,G,M,gp,hb,cap⟩
  have mem (j : Fin 3) (jp : j≠0) : ratio g j ∈ T := by
    obtain ⟨a,ap,e,ac⟩ := transversal_coordinates hg.1 hg.2 gp hb 1
    obtain ⟨b,bp,s,bc⟩ := transversal_coordinates hg.1 hg.2 gp hb (Equiv.swap 0 j)
    have bound {v : ℤ} (h : v*g 2 2≤M^2) : v≤B :=
      (mul_le_mul_iff_left₀ (hg.1.2.1 2 2)).mp (h.trans cap)
    exact ⟨(a,b),⟨⟨ap,bound ac⟩,⟨bp,bound bc⟩⟩,(ratio_from_transversal hg.1.2.1 gp j jp e s).symm⟩
  exact ⟨hg,mem 1 (by decide),mem 2 (by decide)⟩

abbrev Quad := (Fin 3 × Fin 3) × (Fin 3 × Fin 3)

def opposite : Finset Quad :=
  Finset.univ.filter fun p => p.1.1≠p.2.1 ∧ p.1.2≠p.2.2

def weight (g : Grid ℤ) (p : Quad) := (g p.1.1 p.1.2 * g p.2.1 p.2.2).natAbs

def content (g : Grid ℤ) := opposite.gcd (weight g)

def quadHeight (g : Grid ℤ) := opposite.sup fun p => weight g p / content g

theorem computed_budget {g : Grid ℤ} (hg : g ∈ candidates) :
    0<(content g:ℤ) ∧ Budget g (content g) (quadHeight g) := by
  have dv {p : Quad} (m : p ∈ opposite) : content g ∣ weight g p := Finset.gcd_dvd m
  have m : (((0,0),(1,1)):Quad) ∈ opposite := by decide
  have gp : 0<content g := Nat.pos_of_dvd_of_pos (dv m)
    (Int.natAbs_pos.mpr (mul_pos (hg.1.2.1 0 0) (hg.1.2.1 1 1)).ne')
  refine ⟨by exact_mod_cast gp,?_⟩
  intro i j k l ik jl
  let p : Quad := ((i,j),(k,l))
  have mem : p∈opposite := by simp [p,opposite,ik,jl]
  have dvd := dv mem
  have le : weight g p / content g ≤ quadHeight g := Finset.le_sup (f:=fun a => weight g a/content g) mem
  have wl : weight g p ≤ content g * quadHeight g := by
    calc weight g p = weight g p / content g * content g := (Nat.div_mul_cancel dvd).symm
         _ ≤ quadHeight g * content g := Nat.mul_le_mul_right _ le
         _ = _ := Nat.mul_comm _ _
  refine ⟨Int.natCast_dvd.mpr dvd,?_⟩
  have bound : (weight g p:ℤ)≤(content g:ℤ)*quadHeight g := by exact_mod_cast wl
  simpa only [p,weight,Int.natCast_natAbs,abs_of_pos (mul_pos (hg.1.2.1 i j) (hg.1.2.1 k l))] using bound

def canonicalHeight (g : Grid ℤ) : ℤ := g 2 2*(quadHeight g:ℤ)

theorem primitive_height_floor {g : Grid ℤ} (hg : g ∈ candidates) :
    (g 2 2)^3≤(canonicalHeight g)^2 :=
  canonical_floor hg.1 hg.2 (computed_budget hg).1 (computed_budget hg).2

theorem primitive_critical_finite (faltings : FibreFinite) (B : ℤ) :
    {g ∈ candidates | (canonicalHeight g)^2≤B*(g 2 2)^3}.Finite := by
  apply (critical_finite faltings B).subset
  rintro g ⟨hg,cap⟩
  obtain ⟨gp,bd⟩ := computed_budget hg
  refine ⟨hg,content g,quadHeight g,gp,bd,?_⟩
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos (hg.1.2.1 2 2))).mp
  dsimp [canonicalHeight] at cap
  linear_combination cap

#print axioms computed_budget
#print axioms primitive_height_floor
#print axioms primitive_critical_finite

#print axioms ordered_rectangle
#print axioms rectangle_det
#print axioms rectangle_fibre
#print axioms rect_inj
#print axioms finite_two_ratios
#print axioms critical_finite
end OMA.SemiMagicCubes.WholeSquareCanonicalFibres
