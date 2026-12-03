import WholeSquareSpectralNorm
import WholeSquareTieTorus

/-! Two everywhere smooth spectral charts on the sorted physical chamber. -/
namespace OMA.SemiMagicCubes.WholeSquareSpectralDenominator

open ResearchClaims WholeSquarePrimitiveFiniteness
open WholeSquareCyclicGrowth (a b c x y z comparisons cube_balance)
open WholeSquareMixedCubicBand (ratio)
open WholeSquareSpectralNorm (specAbscissae branchCard SpectralFiniteness finite_from_norm_menu)
open WholeSquareCanonicalFibres (FibreFinite)
open WholeSquareProjectiveUniform (ShiftFiniteness)

def parameter (D h : ℤ) : ℚ := (-4*(D:ℚ))/(h:ℚ)^2

def first (g : Grid ℤ) := parameter (SixGaps.gapProduct g) ((z g)^3-(y g)^3)
def second (g : Grid ℤ) := parameter (SixGaps.gapProduct g) ((z g)^3-(x g)^3)

theorem denominator {D h : ℤ} (hn : h≠0) :
    (parameter D h).den = (h^2).natAbs / Int.gcd (h^2) (-4*D) := by
  have eq : parameter D h=Rat.divInt (-4*D) (h^2) := by
    rw [Rat.divInt_eq_div]; push_cast; rfl
  rw [eq,Rat.den_divInt,if_neg (pow_ne_zero 2 hn)]

theorem scale (D h s : ℤ) (n : s≠0) :
    parameter (s^6*D) (s^3*h)=parameter D h := by
  by_cases hn : h=0
  · simp [hn,parameter]
  have sp : (s:ℚ)≠0 := by exact_mod_cast n
  have hp : (h:ℚ)≠0 := by exact_mod_cast hn
  unfold parameter
  push_cast
  field_simp

def spread (A B C : ℚ) := (A-B)^2+(A-C)^2+(B-C)^2

theorem six_differences {A B C P Q R : ℚ} (hs : A+B+C=P+Q+R) :
    spread P Q R-spread A B C =
      6*((A*B+A*C+B*C)-(P*Q+P*R+Q*R)) := by
  dsimp [spread]
  linear_combination -2*(A+B+C+P+Q+R)*hs

theorem physical_differences {g : Grid ℤ} (hg : g∈candidates) :
    spread ((x g:ℚ)^3) ((y g:ℚ)^3) ((z g:ℚ)^3) -
      spread ((a g:ℚ)^3) ((b g:ℚ)^3) ((c g:ℚ)^3) = 6*(SixGaps.gapProduct g:ℚ) := by
  rw [←WholeSquareTieTorus.grid_disc hg]
  apply six_differences
  exact_mod_cast cube_balance hg.1

/-- At each interior opposite score, the absolute value of the parameter
is bounded above by 1-(k/s)^3. This also handles either physical tie. -/
theorem inside {t v R : ℚ} (tp : 0<t) (lt1 : t<1) (rn : R<0)
    (point : (1-t^3)*(v^2-1)=R) :
    -1<R ∧ R<0 ∧ t∈specAbscissae R := by
  have pos := pow_pos tp 3
  have small : t^3<1 := by simpa using (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)) lt1
  refine ⟨?_,rn,tp,lt1.ne,_,WholeSquareSpectralNorm.hyperelliptic_form point⟩
  nlinarith only [point,pos,mul_nonneg (sub_nonneg.mpr small.le) (sq_nonneg v)]

private theorem grid_factors {g : Grid ℤ} (hg : g∈candidates) :
    ∀ s ∈ ({b g,c g}:Finset ℤ), (s:ℚ)^3*(SixGaps.gapProduct g:ℚ) =
      ((s:ℚ)^3-(x g:ℚ)^3)*((s:ℚ)^3-(y g:ℚ)^3)*((z g:ℚ)^3-(s:ℚ)^3) := by
  have d := WholeSquareTieTorus.grid_disc hg
  have p := WholeSquareTieTorus.grid_prod g
  have sc : (a g:ℚ)^3+(b g:ℚ)^3+(c g:ℚ)^3=(x g:ℚ)^3+(y g:ℚ)^3+(z g:ℚ)^3 :=
    by exact_mod_cast cube_balance hg.1
  change _ * _ + _ * _ + _ * _ - (_ * _ + _ * _ + _ * _) = _ at d
  intro s mem
  simp only [Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl <;> rw [←d]
  · linear_combination (b g:ℚ)^6*sc+congrArg (fun t : ℚ => t^3) p
  · linear_combination (c g:ℚ)^6*sc+congrArg (fun t : ℚ => t^3) p

private theorem point {k l s r D : ℤ} (kp : 0<k) (ks : k<s) (ls : l<s) (sr : s<r)
    (dp : 0<D)
    (factor : (s:ℚ)^3*(D:ℚ)=((s:ℚ)^3-(k:ℚ)^3)*((s:ℚ)^3-(l:ℚ)^3)*((r:ℚ)^3-(s:ℚ)^3)) :
    let R := parameter D (r^3-l^3);
    -1<R ∧ R<0 ∧ (k:ℚ)/s ∈ specAbscissae R := by
  have sp : (0:ℚ)<s := by exact_mod_cast kp.trans ks
  have dl : (r:ℚ)^3-(l:ℚ)^3 ≠ 0 :=
    (sub_pos.mpr ((Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)) (by exact_mod_cast ls.trans sr))).ne'
  let v : ℚ := (2*(s:ℚ)^3-(l:ℚ)^3-(r:ℚ)^3)/((r:ℚ)^3-(l:ℚ)^3)
  apply inside (v:=v) (div_pos (by exact_mod_cast kp) sp) ((div_lt_one sp).mpr (by exact_mod_cast ks))
  · unfold parameter
    push_cast
    have p : (0:ℚ)<D := by exact_mod_cast dp
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) p) (sq_pos_of_ne_zero dl)
  · unfold parameter v
    push_cast
    field_simp [sp.ne',dl]
    linear_combination 4*factor

private theorem ratios {g : Grid ℤ} (hg : g∈candidates) :
    ratio g 1 0=(x g:ℚ)/b g ∧ ratio g 0 1=(x g:ℚ)/c g ∧
    ratio g 2 1=(y g:ℚ)/b g ∧ ratio g 1 2=(y g:ℚ)/c g := by
  have nz (i j : Fin 3) : (g i j : ℚ)≠0 := by exact_mod_cast (hg.1.2.1 i j).ne'
  change (g 0 1:ℚ)*g 2 2/(g 0 2*g 2 1)=_ ∧ (g 1 0:ℚ)*g 2 2/(g 1 2*g 2 0)=_ ∧
    (g 0 0:ℚ)*g 1 2/(g 0 2*g 1 0)=_ ∧ (g 0 0:ℚ)*g 2 1/(g 0 1*g 2 0)=_
  dsimp [b,c,x,y,WholeSquareCanonicalCyclic.cycle,WholeSquareCanonicalCyclic.trGrid]
  push_cast
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp [nz]

theorem physical_charts {g : Grid ℤ} (hg : g∈candidates) :
    (-1<first g ∧ first g<0 ∧ branchCard (first g) g 1 0 ∧ branchCard (first g) g 0 1) ∧
    (-1<second g ∧ second g<0 ∧ branchCard (second g) g 2 1 ∧ branchCard (second g) g 1 2) := by
  obtain ⟨ap,ax,ay,xb,yb,xc,yc,bz,cz⟩ := comparisons hg.1
  have dp := ResidualGapProduct.gapProduct_pos hg.1
  have fb := grid_factors hg (b g) (Finset.mem_insert_self ..)
  have fc := grid_factors hg (c g) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have xb' := point (ap.trans ax) xb yb bz dp fb
  have xc' := point (ap.trans ax) xc yc cz dp fc
  have yb' := point (ap.trans ay) yb xb bz dp (by rw [fb]; ring)
  have yc' := point (ap.trans ay) yc xc cz dp (by rw [fc]; ring)
  obtain ⟨h₁,h₂,h₃,h₄⟩ := ratios hg
  exact ⟨⟨xb'.1,xb'.2.1,Or.inl (h₁ ▸ xb'.2.2),Or.inl (h₂ ▸ xc'.2.2)⟩,
    ⟨yb'.1,yb'.2.1,Or.inl (h₃ ▸ yb'.2.2),Or.inl (h₄ ▸ yc'.2.2)⟩⟩

def menu (B : ℕ) : Set ℚ :=
  (fun t : ℤ × ℤ => (t.1:ℚ)/t.2) '' (Set.Icc (-(B:ℤ)) 0 ×ˢ Set.Icc (1:ℤ) B) ∩ Set.Ioo (-1) 0

theorem finite_menu (B : ℕ) : (menu B).Finite :=
  (((Set.finite_Icc _ _).prod (Set.finite_Icc _ _)).image _).subset Set.inter_subset_left

theorem mem_menu {R : ℚ} {B : ℕ} (h : -1<R) (n : R<0) (bd : R.den≤B) : R∈menu B := by
  have d : 0<(R.den:ℚ) := by exact_mod_cast R.den_pos
  have q := Rat.mul_den_eq_num R
  have l : -(R.den:ℚ)<R.num := by nlinarith only [mul_lt_mul_of_pos_right h d,q]
  have u : (R.num:ℚ)<0 := by nlinarith only [mul_neg_of_neg_of_pos n d,q]
  have l' : -(R.den:ℤ)<R.num := by exact_mod_cast l
  have u' : R.num<0 := by exact_mod_cast u
  exact ⟨⟨(R.num,(R.den:ℤ)),⟨⟨by omega,by omega⟩,by change (1:ℤ)≤R.den; have := R.den_pos; omega,by change (R.den:ℤ)≤B; exact_mod_cast bd⟩,
    by simpa using R.num_div_den⟩,h,n⟩

theorem finite_small_denominator (G : SpectralFiniteness) (RF : FibreFinite) (SF : ShiftFiniteness)
    (B : ℕ) :
    {g∈candidates | min (first g).den (second g).den ≤ B}.Finite := by
  apply (finite_from_norm_menu G RF SF (finite_menu B)
    (fun _ m => ⟨m.2.2.ne,m.2.1.ne'⟩)).subset
  rintro g ⟨hg,lim⟩
  obtain ⟨⟨l,u,b₁,c₁⟩,⟨m,v,b₂,c₂⟩⟩ := physical_charts hg
  rcases min_le_iff.mp lim with h|h
  · exact ⟨hg,first g,mem_menu l u h,1,0,0,1,by decide,b₁,c₁⟩
  · exact ⟨hg,second g,mem_menu m v h,2,1,1,2,by decide,b₂,c₂⟩

/-- A fixed clearing integer may use a different physical gap on different grids. -/
theorem clear_iff {D h : ℤ} {M : ℕ} (hn : h≠0) (mp : 0<M) :
    (parameter D h).den ∣ M ↔ h^2 ∣ 4*(M:ℤ)*D := by
  let R := parameter D h
  have hnQ : (h:ℚ)≠0 := by exact_mod_cast hn
  have denQ : (R.den:ℚ)≠0 := by exact_mod_cast R.den_ne_zero
  have mQ : (M:ℚ)≠0 := by exact_mod_cast mp.ne'
  constructor
  · rintro ⟨k,hk⟩
    refine ⟨-R.num*(k:ℤ),?_⟩
    have eq := R.num_div_den
    change (R.num:ℚ)/R.den=(-4*(D:ℚ))/(h:ℚ)^2 at eq
    field_simp [hnQ,denQ] at eq
    rw [hk]
    exact_mod_cast (show 4*((R.den:ℚ)*k)*D=(h:ℚ)^2*(-(R.num:ℚ)*k) by
      linear_combination (k:ℚ)*eq)
  · rintro ⟨k,hk⟩
    have eq : parameter D h=Rat.divInt (-k) (M:ℤ) := by
      rw [Rat.divInt_eq_div]
      unfold parameter
      push_cast
      apply (div_eq_div_iff (pow_ne_zero 2 hnQ) mQ).mpr
      have cast : 4*(M:ℚ)*D=(h:ℚ)^2*k := by exact_mod_cast hk
      linear_combination -cast
    rw [eq]
    exact_mod_cast Rat.den_dvd (-k) (M:ℤ)

theorem finite_iff_common_multiplier (G : SpectralFiniteness) (RF : FibreFinite) (SF : ShiftFiniteness) :
    candidates.Finite ↔ ∃ M : ℕ, 0<M ∧ ∀ g∈candidates,
      ((z g)^3-(y g)^3)^2 ∣ 4*(M:ℤ)*SixGaps.gapProduct g ∨
      ((z g)^3-(x g)^3)^2 ∣ 4*(M:ℤ)*SixGaps.gapProduct g := by
  have gaps {g : Grid ℤ} (hg : g∈candidates) :
      (z g)^3-(y g)^3≠0 ∧ (z g)^3-(x g)^3≠0 := by
    obtain ⟨_,_,_,xb,yb,_,_,bz,_⟩ := comparisons hg.1
    have mono := Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)
    exact ⟨(sub_pos.mpr (mono (yb.trans bz))).ne',(sub_pos.mpr (mono (xb.trans bz))).ne'⟩
  constructor
  · intro f
    obtain ⟨B,hB⟩ := (f.image (fun g => (first g).den)).bddAbove
    refine ⟨B.factorial,Nat.factorial_pos _,fun g hg => Or.inl ?_⟩
    exact (clear_iff (gaps hg).1 (Nat.factorial_pos _)).mp
      (Nat.dvd_factorial (first g).den_pos (hB ⟨g,hg,rfl⟩))
  · rintro ⟨M,mp,all⟩
    apply (finite_small_denominator G RF SF M).subset
    intro g hg
    refine ⟨hg,min_le_iff.mpr ?_⟩
    rcases all g hg with h|h
    · exact Or.inl (Nat.le_of_dvd mp ((clear_iff (gaps hg).1 mp).mpr h))
    · exact Or.inr (Nat.le_of_dvd mp ((clear_iff (gaps hg).2 mp).mpr h))

#print axioms clear_iff
#print axioms finite_iff_common_multiplier
#print axioms denominator
#print axioms scale
#print axioms six_differences
#print axioms physical_differences
#print axioms inside
#print axioms physical_charts
#print axioms finite_menu
#print axioms mem_menu
#print axioms finite_small_denominator
end OMA.SemiMagicCubes.WholeSquareSpectralDenominator

