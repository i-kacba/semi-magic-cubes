import WholeSquareHesseDenominator
import WholeSquareCyclicArithmetic

/-! The integer Hesse scores are the coordinates in the canonical criterion. -/
namespace OMA.SemiMagicCubes.WholeSquareHesseGrid

open ResearchClaims WholeSquarePrimitiveFiniteness WholeSquareCanonicalFibres
open WholeSquareCanonicalPrimitive (transProd transversal_coordinates)
open WholeSquareHesseDenominator
open WholeSquareCyclicGrowth (a b c comparisons all_grid_cycle_bounds)
open WholeSquareCanonicalCyclic (cycle trGrid)
open WholeSquareIdentityHesse (evenKey)
open WholeSquareProjectiveUniform (normalize)
open WholeSquareTwistMenuDescent (evenP)

theorem scale_invariance {d k u v : ℤ} (dp : 0<d) (kp : 0<k) (up : 0<u) (vp : 0<v) :
    parameter (d*k) (d*u) (d*v)=parameter k u v ∧
      cyclicSum (d*k) (d*u) (d*v)=cyclicSum k u v := by
  have dq : (d:ℚ)≠0 := by exact_mod_cast dp.ne'
  have kq : (k:ℚ)≠0 := by exact_mod_cast kp.ne'
  have uq : (u:ℚ)≠0 := by exact_mod_cast up.ne'
  have vq : (v:ℚ)≠0 := by exact_mod_cast vp.ne'
  constructor
  · unfold parameter sumCubes
    push_cast
    field_simp [dq,kq,uq,vq]
  · unfold cyclicSum
    push_cast
    field_simp [dq,kq]

theorem score_parameters {g : Grid ℤ} (hg : g ∈ candidates) :
    ∃ k u v : ℤ, 0<k ∧ k < min u v ∧
      a g=(content g:ℤ)^2*k ∧ b g=(content g:ℤ)^2*u ∧ c g=(content g:ℤ)^2*v ∧
      3*(max u v)^2<(min u v)^3 ∧
      WholeSquareIdentityHesse.parameter (evenKey g)=parameter k u v ∧
      (evenKey g).1+(evenKey g).2=cyclicSum k u v := by
  obtain ⟨gp,bd⟩ := computed_budget hg
  obtain ⟨k,kp,ke,_⟩ := transversal_coordinates hg.1 hg.2 gp bd 1
  have ea : a g=(content g:ℤ)^2*k := by simpa [a,transProd] using ke
  obtain ⟨u,v,up,vp,eb,ec,cap,_⟩ := all_grid_cycle_bounds hg.1 hg.2
  obtain ⟨_,ax,_,xb,_,xc,_,_,_⟩ := comparisons hg.1
  have ab := ax.trans xb
  have ac := ax.trans xc
  rw [ea,eb] at ab
  rw [ea,ec] at ac
  have ub := (mul_lt_mul_iff_right₀ (sq_pos_of_pos gp)).mp ab
  have vc := (mul_lt_mul_iff_right₀ (sq_pos_of_pos gp)).mp ac
  have q0 : (g 0 0:ℚ)≠0 := by exact_mod_cast (hg.1.2.1 0 0).ne'
  have gn : (content g:ℚ)≠0 := by exact_mod_cast gp.ne'
  have kn : (k:ℚ)≠0 := by exact_mod_cast kp.ne'
  have ja : evenP (normalize g) 0=(a g:ℚ)/(g 0 0:ℚ)^3 := by
    change ((g 0 0:ℚ)/g 0 0)*((g 1 1:ℚ)/g 0 0)*((g 2 2:ℚ)/g 0 0) = _
    unfold a
    push_cast
    field_simp [q0]
  have jb : evenP (normalize g) 2=(b g:ℚ)/(g 0 0:ℚ)^3 := by
    change ((g 0 2:ℚ)/g 0 0)*((g 1 0:ℚ)/g 0 0)*((g 2 1:ℚ)/g 0 0) = _
    unfold b cycle
    push_cast
    field_simp [q0]
  have jc : evenP (normalize g) 1=(c g:ℚ)/(g 0 0:ℚ)^3 := by
    change ((g 0 1:ℚ)/g 0 0)*((g 1 2:ℚ)/g 0 0)*((g 2 0:ℚ)/g 0 0) = _
    unfold c cycle trGrid
    push_cast
    field_simp [q0]
  have first : (evenKey g).1=(v:ℚ)/k := by
    change evenP (normalize g) 1/evenP (normalize g) 0=_
    rw [jc,ja,ec,ea]
    push_cast
    field_simp [q0,gn,kn]
  have second : (evenKey g).2=(u:ℚ)/k := by
    change evenP (normalize g) 2/evenP (normalize g) 0=_
    rw [jb,ja,eb,ea]
    push_cast
    field_simp [q0,gn,kn]
  refine ⟨k,u,v,kp,lt_min ub vc,ea,eb,ec,cap,?_,?_⟩
  · have uq : (u:ℚ)≠0 := by exact_mod_cast up.ne'
    have vq : (v:ℚ)≠0 := by exact_mod_cast vp.ne'
    unfold WholeSquareIdentityHesse.parameter parameter sumCubes
    rw [first,second]
    push_cast
    field_simp [kn,uq,vq]
    <;> ring
  · rw [first,second]
    unfold cyclicSum
    push_cast
    ring

/-- Bounded smaller cycle bounds the full binary cubic and the full
denominator, giving explicit caps before either power-free reduction. -/
theorem bounded_smaller {k u v : ℤ} (kp : 0<k) (ko : k < min u v)
    (cap : 3*(max u v)^2<(min u v)^3) :
    ((cyclicSum k u v).den:ℤ) ≤ min u v ∧
      (badFactor (parameter k u v))^2 < 729*(min u v)^27 := by
  let M := max u v
  let B := min u v
  let t := parameter k u v
  have up : 0<u := kp.trans (ko.trans_le (min_le_left _ _))
  have vp : 0<v := kp.trans (ko.trans_le (min_le_right _ _))
  have bp : 0<B := kp.trans ko
  have mp : 0<M := up.trans_le (le_max_left _ _)
  have nn : (3*k*u*v:ℤ)≠0 := by positivity
  have pos : 0<t := by unfold t parameter sumCubes; positivity
  have numPos : 0<t.num := Rat.num_pos.mpr pos
  have sn : 0<sumCubes k u v := by unfold sumCubes; positivity
  have div : t.num ∣ sumCubes k u v := by
    unfold t parameter
    rw [show (3:ℚ)*(k:ℚ)*u*v=((3*k*u*v:ℤ):ℚ) by push_cast; ring,←Rat.divInt_eq_div]
    exact Rat.num_dvd _ nn
  have mS := Int.le_of_dvd sn div
  have sumCap : sumCubes k u v≤3*M^3 := by
    have ku : k≤M := ko.le.trans ((min_le_left _ _).trans (le_max_left _ _))
    unfold sumCubes
    linarith only [pow_le_pow_left₀ kp.le ku 3,
      pow_le_pow_left₀ up.le (le_max_left u v) 3,pow_le_pow_left₀ vp.le (le_max_right u v) 3]
  have t1 : 1<t := by
    unfold t parameter
    apply (lt_div_iff₀ (by positivity)).mpr
    push_cast
    have h : 0<sumCubes k u v-3*k*u*v := by
      have m : 0<(k-u)^2+(k-v)^2+(u-v)^2 := by
        have h : k≠u := (ko.trans_le (min_le_left _ _)).ne
        exact add_pos_of_pos_of_nonneg
          (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr h)) (sq_nonneg _)) (sq_nonneg _)
      unfold sumCubes
      nlinarith only [mul_pos (add_pos (add_pos kp up) vp) m]
    simp only [one_mul]
    exact_mod_cast (sub_pos.mp h)
  have nt : (t.den:ℤ)<t.num := by
    have h := mul_lt_mul_of_pos_right t1 (show (0:ℚ)<t.den by exact_mod_cast t.den_pos)
    rw [one_mul,Rat.mul_den_eq_num] at h
    exact_mod_cast h
  have dp : (0:ℤ)<t.den := by exact_mod_cast t.den_pos
  have small : 0<badFactor t ∧ badFactor t<t.num^3 := by
    unfold badFactor
    exact ⟨sub_pos.mpr ((Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)) nt),
      sub_lt_self _ (pow_pos dp 3)⟩
  have bs : (badFactor t)^2 < (3*M^3)^6 := by
    calc _ < (t.num^3)^2 := pow_lt_pow_left₀ small.2 small.1.le (by decide)
         _ = t.num^6 := by ring
         _ ≤ _ := pow_le_pow_left₀ numPos.le (mS.trans sumCap) 6
  have top : M^18≤B^27 := by
    have h : M^2≤B^3 := by
      change 3*M^2<B^3 at cap
      nlinarith only [cap,sq_nonneg M]
    calc M^18 = (M^2)^9 := by ring
         _ ≤ (B^3)^9 := pow_le_pow_left₀ (sq_nonneg M) h 9
         _ = _ := by ring
  refine ⟨(Int.le_of_dvd kp den_dvd).trans ko.le,?_⟩
  change (badFactor t)^2<729*B^27
  calc _ < (3*M^3)^6 := bs
       _ = 729*M^18 := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_left top (by decide)

#print axioms scale_invariance
#print axioms score_parameters
#print axioms bounded_smaller

end OMA.SemiMagicCubes.WholeSquareHesseGrid
