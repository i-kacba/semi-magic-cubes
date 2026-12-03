import RectangleQuotientRankFactorization

/-! Eisenstein extraction for the descent of a sum of two cubes equal to four. -/
namespace OMA.SemiMagicCubes.WholeSquareFourCubeEisenstein

open RectangleQuotientRankDual RectangleQuotientRankFactorization NumberField

attribute [local instance] IsCyclotomicExtension.Rat.three_pid

section Cyclotomic

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]
variable {ζ : K} (hζ : IsPrimitiveRoot ζ 3)
local notation3 "η" => hζ.toInteger

include hζ in
theorem extracted_cube {a b x y v : ℤ} (cop : IsCoprime a b)
    (ax : a=x+y) (by' : b=2*y-x) (hx3 : ¬(3:ℤ)∣x) (hy3 : (3:ℤ)∣y)
    (nv : znorm (x,y)=v^3) : ∃ A B : ℤ, (x,y)=zcube (A,B) := by
  have rel := eta_rel hζ
  let U := ev (η : 𝓞 K) (x,y)
  let V := ev ((η : 𝓞 K)^2) (x,y)
  have norm : U*V=(znorm (x,y):𝓞 K) := ev_norm rel (x,y)
  have n3 : ¬(3:ℤ)∣znorm (x,y) := by
    rintro ⟨w,hw⟩
    obtain ⟨t,ht⟩ := hy3
    rw [ht] at hw
    apply hx3 (Int.prime_three.dvd_of_dvd_pow (n:=2) ?_)
    refine ⟨w+x*t-3*t^2,?_⟩
    dsimp [znorm] at hw
    linear_combination hw
  have cop3 : IsCoprime U (3:𝓞 K) := by
    have n : IsCoprime (znorm (x,y)) (3:ℤ) := (Int.prime_three.coprime_iff_not_dvd.mpr n3).symm
    have e := n.map (Int.castRingHom (𝓞 K))
    simp only [Int.coe_castRingHom,Int.cast_ofNat] at e
    rw [←norm] at e
    exact e.of_mul_left_left
  have un : U≠0 := by
    intro n
    rw [n,zero_mul] at norm
    have d : znorm (x,y)=0 := by exact_mod_cast norm.symm
    exact n3 (d ▸ dvd_zero 3)
  have aff (w : 𝓞 K) (h : w^2+w+1=0) : (1-w)*ev w (x,y)=(a:𝓞 K)+b*w := by
    have hax : (a:𝓞 K)=(x:𝓞 K)+y := by exact_mod_cast ax
    have hby : (b:𝓞 K)=2*(y:𝓞 K)-x := by exact_mod_cast by'
    rw [hax,hby]
    dsimp [ev]
    linear_combination -(y:𝓞 K)*h
  have cUV : IsCoprime U V := by
    apply isCoprime_of_prime_dvd (fun h => un h.1)
    intro p pp pu pv
    have l : p∣(a:𝓞 K)+b*η := aff η rel ▸ pu.mul_left _
    have r : p∣(a:𝓞 K)+b*η^2 := aff (η^2) (root_sq rel) ▸ pv.mul_left _
    have dd : p∣(b:𝓞 K)*(η-η^2) := by
      rw [show (b:𝓞 K)*(η-η^2)=((a:𝓞 K)+b*η)-((a:𝓞 K)+b*η^2) by ring]
      exact dvd_sub l r
    rcases pp.dvd_or_dvd dd with pb|pe
    · have pa : p∣(a:𝓞 K) := by simpa using dvd_sub l (pb.mul_right (η : 𝓞 K))
      exact pp.not_isUnit ((cop.map (Int.castRingHom (𝓞 K))).isUnit_of_dvd' pa pb)
    · have es : (η-η^2 : 𝓞 K)^2 = -3 := by linear_combination (η^2-3*η+3)*rel
      have d3 := dvd_neg.mp (es ▸ pe.trans (dvd_pow_self _ (by decide)) : p∣-(3:𝓞 K))
      exact pp.not_isUnit (cop3.isUnit_of_dvd' pu d3)
  have hp : U*V=(v:𝓞 K)^3 := by rw [norm,nv,Int.cast_pow]
  obtain ⟨g,e,eg⟩ := exists_associated_pow_of_mul_eq_pow' cUV hp
  obtain ⟨⟨A,B⟩,hAB⟩ := ev_surj hζ g
  have unit_repr : ∃ (s : ℤ) (i : Fin 3), (s=1 ∨ s= -1) ∧ (e:𝓞 K)=s*η^(i:ℕ) := by
    have hu := IsCyclotomicExtension.Rat.Three.Units.mem hζ e
    fin_cases hu
    · exact ⟨1,0,.inl rfl,by simp⟩
    · exact ⟨-1,0,.inr rfl,by simp⟩
    · exact ⟨1,1,.inl rfl,by simp⟩
    · exact ⟨-1,1,.inr rfl,by simp⟩
    · exact ⟨1,2,.inl rfl,by simp⟩
    · exact ⟨-1,2,.inr rfl,by simp⟩
  obtain ⟨s,i,hs,ei⟩ := unit_repr
  have rep : (x,y)=zsmul s (zmul (zpowζ i) (zcube (A,B))) := by
    apply ev_inj hζ
    rw [ev_zsmul,ev_zmul rel,ev_zpowζ hζ,ev_zcube rel,hAB]
    change U = _
    rw [←eg,ei]
    ring
  have x0 : (x:ZMod 3)≠0 := fun h => hx3 ((ZMod.intCast_zmod_eq_zero_iff_dvd x 3).mp h)
  have y0 : (y:ZMod 3)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd y 3).mpr hy3
  have i0 : i=0 := by
    fin_cases i
    · rfl
    all_goals
      exfalso
      have f := congrArg (fun q : ℤ×ℤ => (q.1:ZMod 3)) rep
      have g := congrArg (fun q : ℤ×ℤ => (q.2:ZMod 3)) rep
      simp [zsmul,zpowζ,zmul,zcube] at f g
      revert f g x0 y0
      generalize (A:ZMod 3)=A₀
      generalize (B:ZMod 3)=B₀
      generalize (x:ZMod 3)=x₀
      generalize (y:ZMod 3)=y₀
      generalize (s:ZMod 3)=s₀
      revert A₀ B₀ x₀ y₀ s₀
      decide
  have z0 : zpowζ 0=(1,0) := rfl
  rcases hs with hs|hs
  · refine ⟨A,B,?_⟩
    rw [rep,i0,hs,z0]
    simp [zsmul,zmul]
  · refine ⟨-A,-B,?_⟩
    rw [rep,i0,hs,z0]
    simp only [zsmul,zmul,zcube,Prod.mk.injEq]
    constructor <;> ring

end Cyclotomic

set_option backward.isDefEq.respectTransparency false in
/-- Removing the single factor above three gives a genuine cube. The
coefficient of the primitive cube yields the three coprime descent factors. -/
theorem descent_factors {a b u v : ℤ} (cop : IsCoprime a b) (a3 : ¬(3:ℤ)∣a)
    (sum : a+b=36*u^3) (norm : a^2-a*b+b^2=3*v^3) :
    ∃ A B : ℤ, IsCoprime A B ∧ A*B*(A-B)=4*u^3 := by
  let y := 12*u^3
  let x := a-y
  have ha : a=x+y := by dsimp [x]; ring
  have hb : b=2*y-x := by dsimp [x,y]; linear_combination sum
  have hy3 : (3:ℤ)∣y := ⟨4*u^3,by dsimp [y]; ring⟩
  have hx3 : ¬(3:ℤ)∣x := fun h => a3 (ha ▸ dvd_add h hy3)
  have nv : znorm (x,y)=v^3 := by
    apply mul_left_cancel₀ (a:=(3:ℤ)) (by decide)
    rw [ha,hb] at norm
    dsimp [znorm]
    linear_combination norm
  let K := CyclotomicField 3 ℚ
  have hζ := IsCyclotomicExtension.zeta_spec (n:=3) ℚ K
  obtain ⟨A,B,e⟩ := extracted_cube hζ cop ha hb hx3 hy3 nv
  have eqA : x=A^3+B^3-3*A*B^2 := by
    have e' := congrArg Prod.fst e
    dsimp [zcube,zmul] at e'
    linear_combination e'
  have eqB : y=3*A*B*(A-B) := by
    have e' := congrArg Prod.snd e
    dsimp [zcube,zmul] at e'
    linear_combination e'
  refine ⟨A,B,?_,?_⟩
  · apply isCoprime_of_prime_dvd
    · rintro ⟨r,s⟩
      apply hx3
      rw [eqA,r,s]
      norm_num
    intro p pp pa pb
    obtain ⟨A',eA⟩ := pa
    obtain ⟨B',eB⟩ := pb
    have px : p∣x := ⟨p^2*(A'^3+B'^3-3*A'*B'^2),by rw [eqA,eA,eB]; ring⟩
    have py : p∣y := ⟨3*p^2*A'*B'*(A'-B'),by rw [eqB,eA,eB]; ring⟩
    exact pp.not_isUnit (cop.isUnit_of_dvd' (ha ▸ dvd_add px py) (hb ▸ dvd_sub (py.mul_left _) px))
  · apply mul_left_cancel₀ (a:=(3:ℤ)) (by decide)
    dsimp [y] at eqB
    linear_combination -eqB

#print axioms extracted_cube
#print axioms descent_factors

end OMA.SemiMagicCubes.WholeSquareFourCubeEisenstein
