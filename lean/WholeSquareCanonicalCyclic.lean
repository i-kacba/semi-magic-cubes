import WholeSquareCanonicalFibres

/-! A bound on either cyclic transversal, after division by G², suffices
for finiteness. The chosen cycle may vary from grid to grid. -/
namespace OMA.SemiMagicCubes.WholeSquareCanonicalCyclic

open ResearchClaims WholeSquarePrimitiveFiniteness WholeSquareCanonicalPrimitive WholeSquareCanonicalFibres
open WholeSquareProjectiveUniform (normalize normalize_mem)

def cycle (g : Grid ℤ) := g 0 2*g 1 0*g 2 1
def trGrid (g : Grid ℤ) : Grid ℤ := fun i j => g j i

def sliced (B : ℤ) : Set (Grid ℤ) := {g ∈ candidates |
  ∃ G M : ℤ, 0<G ∧ Budget g G M ∧ cycle g≤B*G^2}

private def menu (B : ℤ) : Set ℚ := (fun z : ℤ×ℤ => (z.1:ℚ)/(z.2:ℚ)) ''
  (Set.Icc (1:ℤ) B ×ˢ Set.Icc (1:ℤ) B) ∩ Set.Ioo 0 1

private def pairs (B : ℤ) := ⋃ r ∈ menu B, fibre r

private theorem pairs_finite (ff : FibreFinite) (B : ℤ) : (pairs B).Finite := by
  have fi := Set.finite_Icc (1:ℤ) B
  have fm : (menu B).Finite := ((fi.prod fi).image _).subset Set.inter_subset_left
  exact fm.biUnion (fun r hr => ff r hr.2.1 hr.2.2)

private theorem from_rectangle {a b c d t G n k B : ℤ} (pos : 0<a ∧ 0<b ∧ 0<c ∧ 0<d)
    (ab : a<b) (ac : a<c) (add : a^3+d^3=c^3+b^3) (tp : 0<t)
    (np : 0<n) (kp : 0<k) (bound : k≤B) (num : a*d*t=G^2*n) (den : b*c*t=G^2*k) :
    ((b:ℚ)/a,(c:ℚ)/a) ∈ pairs B := by
  let r : ℚ := (a:ℚ)*d/((b:ℚ)*c)
  obtain ⟨rp,rs,fr⟩ := ordered_rectangle (a:=(a:ℚ)) (b:=(b:ℚ)) (c:=(c:ℚ)) (d:=(d:ℚ))
    (by exact_mod_cast pos.1) (by exact_mod_cast pos.2.1) (by exact_mod_cast pos.2.2.1)
    (by exact_mod_cast pos.2.2.2) (by exact_mod_cast ab) (by exact_mod_cast ac)
    (by exact_mod_cast (show d^3+a^3=c^3+b^3 by linarith only [add]))
  have kr : (0:ℚ)<k := by exact_mod_cast kp
  have eq : r=(n:ℚ)/k := by
    apply (div_eq_div_iff (by exact_mod_cast (mul_pos pos.2.1 pos.2.2.1).ne') kr.ne').mpr
    have e : (a*d*k)*t=(n*(b*c))*t := by linear_combination k*num - n*den
    exact_mod_cast mul_right_cancel₀ tp.ne' e
  have rs' : r<1 := rs
  rw [eq] at rs'
  have small : n<k := by exact_mod_cast (div_lt_one kr).mp rs'
  have m : r ∈ menu B := ⟨⟨(n,k),⟨⟨np,small.le.trans bound⟩,⟨kp,bound⟩⟩,eq.symm⟩,rp,rs⟩
  exact Set.mem_iUnion₂.mpr ⟨r,m,fr⟩

private theorem two_pairs {g : Grid ℤ} {B : ℤ} (hs : g∈sliced B) :
    ((g 0 2:ℚ)/g 0 0,(g 1 0:ℚ)/g 0 0) ∈ pairs B ∧
      ((g 0 2:ℚ)/g 0 1,(g 2 1:ℚ)/g 0 1) ∈ pairs B := by
  obtain ⟨hg,G,M,gp,bd,cap⟩ := hs
  let w : Equiv.Perm (Fin 3) := Equiv.swap 1 2 * Equiv.swap 0 1
  obtain ⟨k,kp,ke,_⟩ := transversal_coordinates hg.1 hg.2 gp bd w
  have kx : cycle g=G^2*k := by simpa [cycle,transProd,w,Equiv.Perm.mul_apply,Equiv.swap_apply_def] using ke
  have kb : k≤B := (mul_le_mul_iff_right₀ (sq_pos_of_pos gp)).mp (by
    calc G^2*k = cycle g := kx.symm
         _ ≤ B*G^2 := cap
         _ = _ := mul_comm _ _)
  obtain ⟨n,np,ne,_⟩ := transversal_coordinates hg.1 hg.2 gp bd (Equiv.swap 1 2)
  obtain ⟨m,mp,me,_⟩ := transversal_coordinates hg.1 hg.2 gp bd (Equiv.swap 0 1)
  have nx : g 0 0*g 1 2*g 2 1=G^2*n := by simpa [transProd,Equiv.swap_apply_def] using ne
  have mx : g 0 1*g 2 2*g 1 0=G^2*m := by
    simpa [transProd,Equiv.swap_apply_def,mul_left_comm,mul_comm,mul_assoc] using me
  constructor
  · exact from_rectangle ⟨hg.1.2.1 _ _,hg.1.2.1 _ _,hg.1.2.1 _ _,hg.1.2.1 _ _⟩
      (hg.1.2.2.1 0 (by decide : (0:I)<2)) (hg.1.2.2.2.1 0 (by decide : (0:I)<1))
      (AxialSearch.rectangle hg.1 0 1 0 2) (hg.1.2.1 2 1) np kp kb nx kx
  · exact from_rectangle ⟨hg.1.2.1 _ _,hg.1.2.1 _ _,hg.1.2.1 _ _,hg.1.2.1 _ _⟩
      (hg.1.2.2.1 0 (by decide : (1:I)<2)) (hg.1.2.2.2.1 1 (by decide : (0:I)<2))
      (AxialSearch.rectangle hg.1 0 2 1 2) (hg.1.2.1 1 0) mp kp kb mx
      (by dsimp [cycle] at kx; linear_combination kx)

def dataOf (g : Grid ℤ) : (ℚ×ℚ)×(ℚ×ℚ) :=
  (((g 0 2:ℚ)/g 0 0,(g 1 0:ℚ)/g 0 0),((g 0 2:ℚ)/g 0 1,(g 2 1:ℚ)/g 0 1))

private theorem recover {g : Grid ℤ} (hg : g∈candidates) :
    normalize g 0 1=(dataOf g).1.1/(dataOf g).2.1 ∧
    normalize g 2 1=(dataOf g).2.2*normalize g 0 1 := by
  have a : (g 0 0:ℚ)≠0 := by exact_mod_cast (hg.1.2.1 0 0).ne'
  have b : (g 0 1:ℚ)≠0 := by exact_mod_cast (hg.1.2.1 0 1).ne'
  have c : (g 0 2:ℚ)≠0 := by exact_mod_cast (hg.1.2.1 0 2).ne'
  constructor <;> dsimp [WholeSquareProjectiveUniform.normalize,dataOf] <;> field_simp [a,b,c]

theorem inversion_rectangles_inj : Set.InjOn dataOf candidates := by
  intro g hg h hh e
  obtain ⟨gu,gv⟩ := recover hg
  obtain ⟨hu,hv⟩ := recover hh
  have q01 : normalize g 0 1=normalize h 0 1 := by rw [gu,hu,e]
  have q21 : normalize g 2 1=normalize h 2 1 := by rw [gv,hv,q01,e]
  have q02 : normalize g 0 2=normalize h 0 2 := congrArg (fun z => z.1.1) e
  have q10 : normalize g 1 0=normalize h 1 0 := congrArg (fun z => z.1.2) e
  have q20 : normalize g 2 0=normalize h 2 0 := by
    apply (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).injective
    have eg := (normalize_mem hg).1.2.2.2.2 2 1
    have eh := (normalize_mem hh).1.2.2.2.2 2 1
    rw [q01,q21,(normalize_mem hg).2] at eg
    rw [(normalize_mem hh).2] at eh
    linarith only [eg,eh]
  exact rect_inj hg hh (Prod.ext (Prod.ext q01 q10) (Prod.ext q02 q20))

theorem one_cycle_finite (ff : FibreFinite) (B : ℤ) : (sliced B).Finite := by
  have ft := pairs_finite ff B
  apply Set.Finite.of_injOn (f:=dataOf) (ht:=ft.prod ft)
  · intro g hs
    exact two_pairs hs
  · exact inversion_rectangles_inj.mono (fun _ hg => hg.1)

theorem either_cycle_finite (ff : FibreFinite) (B : ℤ) :
    {g ∈ candidates | ∃ G M : ℤ, 0<G ∧ Budget g G M ∧
      min (cycle g) (cycle (trGrid g))≤B*G^2}.Finite := by
  have fs := one_cycle_finite ff B
  apply (fs.union (fs.image trGrid)).subset
  rintro g ⟨hg,G,M,gp,bd,h⟩
  rcases min_le_iff.mp h with h|h
  · exact Or.inl ⟨hg,G,M,gp,bd,h⟩
  · have tr : trGrid g∈candidates :=
      ⟨AxialSearch.transpose_grid hg.1,fun p hp all => hg.2 p hp (fun i j => all j i)⟩
    exact Or.inr ⟨trGrid g,⟨tr,G,M,gp,fun i j k l ik jl => bd j i l k jl ik,h⟩,rfl⟩

#print axioms AxialSearch.rectangle
#print axioms AxialSearch.transpose_grid
#print axioms WholeSquareProjectiveUniform.normalize_mem
#print axioms WholeSquareProjectiveUniform.normalize_inj
#print axioms inversion_rectangles_inj
#print axioms one_cycle_finite
#print axioms either_cycle_finite
end OMA.SemiMagicCubes.WholeSquareCanonicalCyclic
