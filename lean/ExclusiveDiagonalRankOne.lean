import ExclusiveDiagonalSix
import Mathlib.LinearAlgebra.Dimension.Basic

/-! Rank of the rational Mordell curve used in the (7,1,8) exclusion. -/

namespace OMA.SemiMagicCubes.ExclusiveDiagonalRankOne

open ExclusiveDiagonalMW ExclusiveDiagonalTorsion ExclusiveDiagonalTwoIdealNonsquare

theorem nsmul_G {n : ℕ} (h : n • G=0) : n=0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_contra hn
    by_cases even : n%2=0
    · have h2 : (2:ℕ) • ((n/2) • G)=0 := by rw [smul_smul,show 2*(n/2)=n by omega,h]
      have := ih (n/2) (by omega) (tors2 h2)
      omega
    · apply G_not_double
      refine ⟨-((n/2) • G),?_⟩
      have he : (2:ℕ) • ((n/2) • G)+G=0 := by
        rw [smul_smul,←succ_nsmul,show 2*(n/2)+1=n by omega,h]
      rw [two_nsmul] at he ⊢
      calc G = -(((n/2) • G)+((n/2) • G)) := eq_neg_of_add_eq_zero_left (by simpa only [add_comm G] using he)
           _ = _ := by abel

theorem zsmul_G {n : ℤ} (h : n • G=0) : n=0 := by
  cases n with
  | ofNat a =>
    have ha := nsmul_G (n:=a) (by simpa only [Int.ofNat_eq_natCast,natCast_zsmul] using h)
    rw [ha]; rfl
  | negSucc a =>
    rw [negSucc_zsmul,neg_eq_zero] at h
    have := nsmul_G h
    omega

theorem multiple_G (P : E.Point) : ∃ a b : ℤ, a≠0 ∧ a • P=b • G := by
  obtain ⟨m,hm,n,t,e⟩ := ExclusiveDiagonalHeightRow.finiteIndex P
  refine ⟨3*(m:ℤ),3*n,by positivity,?_⟩
  have tr : (3:ℕ) • (t • T)=0 := by rw [smul_smul,mul_comm,←smul_smul,three_T,nsmul_zero]
  rw [mul_zsmul,mul_zsmul,natCast_zsmul,e]
  change (3:ℕ) • (n • G + t • T) = (3:ℕ) • (n • G)
  rw [nsmul_add,tr,add_zero]

/-- This rank equality uses no finite-generation instance or structure theorem. -/
theorem rank_one : Module.rank ℤ E.Point=1 := by
  apply le_antisymm
  · by_contra! h
    have h2 : (2:ℕ) ≤ Module.rank ℤ E.Point := by
      convert (Cardinal.natCast_add_one_le_iff (n:=1)).mpr h using 1; norm_num
    obtain ⟨v,ind⟩ := Module.le_rank_iff.mp h2
    obtain ⟨a,b,ha,e⟩ := multiple_G (v 0)
    obtain ⟨c,d,hc,f⟩ := multiple_G (v 1)
    have independent (i j : ℤ) (rel : i • v 0+j • v 1=0) : i=0 ∧ j=0 := by
      have hz := Fintype.linearIndependent_iff.mp ind ![i,j] (by simpa [Fin.sum_univ_two] using rel)
      exact ⟨hz 0,hz 1⟩
    have nz : b≠0 := by
      intro z
      exact ha (independent a 0 (by simpa [z] using e)).1
    have rel : (d*a) • v 0 + -(b*c) • v 1=0 := by
      rw [mul_zsmul,neg_smul,mul_zsmul,e,f,←mul_zsmul,←mul_zsmul,mul_comm d b,add_neg_cancel]
    exact (mul_ne_zero nz hc) (neg_eq_zero.mp (independent _ _ rel).2)
  · apply (Module.le_rank_iff (n:=1)).mpr
    refine ⟨fun _ => G,Fintype.linearIndependent_iff.mpr ?_⟩
    intro f h i
    have zero := zsmul_G (by simpa only [Fin.sum_univ_one] using h)
    simpa only [Subsingleton.elim i (0:Fin 1)] using zero

#print axioms nsmul_G
#print axioms zsmul_G
#print axioms multiple_G
#print axioms rank_one

end OMA.SemiMagicCubes.ExclusiveDiagonalRankOne
