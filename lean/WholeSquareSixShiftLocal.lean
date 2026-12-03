import WholeSquareSixShiftReduction
import WholeSquareSixShiftInfinity

/-! From the formal subgroup at infinity to the prime-power denominator alternative. -/
namespace OMA.SemiMagicCubes.WholeSquareSixShiftLocal
open WholeSquareSixShiftArithmetic WholeSquareSixShiftDenominators WholeSquareSixShiftReduction
open WholeSquareSixShiftInfinity (AtInfinity subgroup)
open ExclusiveDiagonalReduction (redHom)
open WholeSquareSixShiftBands (remove_prime)

/-- The upper half of the usual local multiplication formula, at points already
reducing to infinity. The multiplier 3 does not occur in an admissible index. -/
def PrimeGrowth : Prop := ∀ (p l : ℕ), p.Prime → l.Prime → l≠3 → ∀ Q : E.Point,
  p∣delta Q → ∀ k : ℕ, p^k∣delta ((l:ℤ) • Q) → p^k∣l*delta Q

theorem three_delta : delta ((3:ℤ) • B)=21 := by
  have n : (3:ℤ) • B=(2:ℤ) • B+B := by rw [show (3:ℤ)=2+1 by decide,add_zsmul,one_zsmul]
  rw [n,two_B]
  obtain ⟨e,h⟩ := chord_chart (x:= -15/16) (y:=183/64) (a:=3) (b:=6)
    (by norm_num) (by norm_num) (by norm_num)
  change delta (point _ _ _+point 3 6 _)=21
  rw [h]; simp only [delta,X,point]; decide +kernel

theorem torsion_translate {G : Type*} [AddCommGroup G] {U : G} (t : (3:ℤ) • U=0)
    {l : ℤ} (dl : ¬(3:ℤ)∣l) (j : ℤ) : l • ((j*l) • U)=j • U := by
  have mod : (l:ZMod 3)≠0 := fun h => dl ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp h)
  have dig : ∀ a : ZMod 3, a≠0 → a^2=1 := by decide
  obtain ⟨b,hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (l^2-1) 3).mp (by push_cast; rw [dig _ mod,sub_self])
  rw [←mul_zsmul,show l*(j*l)=j+(j*b)*3 by linear_combination j*hb,
    add_zsmul,mul_zsmul,t,zsmul_zero,add_zero]

theorem old_translate {G : Type*} [AddCommGroup G] {P U : G} (t : (3:ℤ) • P=0)
    {l j : ℤ} (dl : ¬(3:ℤ)∣l) (eq : l • P=j • U) : P=(j*l) • U := by
  rw [mul_comm j l,mul_zsmul,←eq,←mul_zsmul]
  exact (torsion_translate t dl 1 |> fun h => by simpa [←mul_zsmul] using h.symm)

theorem local_digit (growth : PrimeGrowth) : LocalDigit := by
  intro n j n3 big j01 _ p k hp kp pk
  let : Fact p.Prime := ⟨hp⟩
  let Z := n • B-j • T
  have pd : p∣delta Z := (dvd_pow_self p (by omega : k≠0)).trans pk
  obtain ⟨H,mem⟩ := subgroup p hp
  let q := QuotientAddGroup.mk' H
  have vanish (Q : E.Point) : q Q=0 ↔ AtInfinity p Q := (QuotientAddGroup.eq_zero_iff Q).trans (mem Q)
  have z : q Z=0 := (vanish Z).mpr (Or.inr pd)
  have qt : (3:ℤ) • q T=0 := by rw [←map_zsmul,three_T,map_zero]
  have nj : n • q B=j • q T := by
    change q (n • B-j • T)=0 at z
    rwa [map_sub,map_zsmul,map_zsmul,sub_eq_zero] at z
  let o := addOrderOf ((3:ℤ) • q B)
  have order (m : ℤ) : o∣m.natAbs ↔ (3:ℤ) • (m • q B)=0 := by
    rw [←Int.ofNat_dvd_left,addOrderOf_dvd_iff_zsmul_eq_zero]
    rw [←mul_zsmul,←mul_zsmul,mul_comm]
  have od : o∣n.natAbs := (order n).mpr (by rw [nj,←mul_zsmul,mul_comm,mul_zsmul,qt,zsmul_zero])
  by_cases primitive : o=n.natAbs
  · left
    have away : ¬p∣6 := by
      intro h
      rw [show 6=2*3 by decide] at h
      rcases hp.dvd_mul.mp h with two|three
      · have d : 2∣delta ((2:ℤ) • B) := by rw [two_B]; simp only [delta,X,point]; decide +kernel
        have v := (vanish ((2:ℤ) • B)).mpr (Or.inr (((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp two) ▸ d))
        rw [map_zsmul] at v
        have cap := (order 2).mpr (by rw [v,zsmul_zero])
        rw [primitive] at cap
        exact (by have := Nat.le_of_dvd (by decide : 0<(2:ℤ).natAbs) cap; omega)
      · have d : 3∣delta ((3:ℤ) • B) := by rw [three_delta]; decide
        have v := (vanish ((3:ℤ) • B)).mpr (Or.inr (((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp three) ▸ d))
        rw [map_zsmul] at v
        have cap := (order 1).mpr (by rw [one_zsmul,v])
        rw [primitive] at cap
        exact (by have := Nat.le_of_dvd (by decide : 0<(1:ℤ).natAbs) cap; omega)
    let g := good away
    have same (Q : E.Point) : redHom g Q=0 ↔ q Q=0 := (reduction_zero g Q).trans (vanish Q).symm
    have residues (m : ℤ) (nz : m≠0) : padicValRat p (pointRead m)≠0 ↔ m • q B=0 ∨ m • q B=q T := by
      rw [orbit_read g nz]
      have sub (P : E.Point) : redHom g P=redHom g T ↔ q P=q T := by
        simpa [map_sub,sub_eq_zero] using same (P-T)
      rw [same,sub,map_zsmul]
    constructor
    · apply (residues n (by omega)).mpr
      rcases j01 with rfl|rfl
      · exact Or.inl (by simpa using nj)
      · exact Or.inr (by simpa using nj)
    · intro m m3 small
      by_contra v
      obtain z|t := (residues m (by omega)).mp v
      all_goals
        have d := (order m).mpr (by first | rw [z,zsmul_zero] | rw [t,qt])
        rw [primitive] at d
        exact (Nat.not_le_of_lt small) (Nat.le_of_dvd (Int.natAbs_pos.mpr (by omega)) d)
  · right
    obtain ⟨l,hl,m,parts,om⟩ := remove_prime od
      (lt_of_le_of_ne (Nat.le_of_dvd (by omega) od) primitive)
    have lp := Nat.prime_of_mem_primeFactors hl
    have ln : (l:ℤ)∣n := Int.ofNat_dvd_left.mpr (Nat.dvd_of_mem_primeFactors hl)
    let a := n/(l:ℤ)
    have mult : a*(l:ℤ)=n := Int.ediv_mul_cancel ln
    have al : a.natAbs=m := by
      have h := congrArg Int.natAbs mult
      rw [Int.natAbs_mul,Int.natAbs_natCast,parts,mul_comm l m] at h
      exact Nat.eq_of_mul_eq_mul_right lp.pos h
    have dl : ¬(3:ℤ)∣l := fun h => by have := h.trans ln; omega
    let W := a • B-(j*(l:ℤ)) • T
    have ch : q W=0 := by
      change q (a • B-(j*(l:ℤ)) • T)=0
      rw [map_sub,map_zsmul,map_zsmul,sub_eq_zero]
      apply old_translate ((order a).mp (al ▸ om)) dl
      rw [←mul_zsmul,mul_comm,mult,nj]
    have lifted : (l:ℤ) • W=Z := by
      change (l:ℤ) • (a • B-(j*(l:ℤ)) • T)=_
      rw [zsmul_sub,torsion_translate three_T dl,←mul_zsmul,mul_comm,mult]
    have wn : W≠0 := by
      intro zero
      rw [←lifted,zero,zsmul_zero] at pd
      exact hp.not_dvd_one pd
    have child := ((vanish W).mp ch).resolve_left wn
    refine ⟨l,hl,growth p l hp lp (fun h => dl (by rw [h]; decide)) W child k ?_⟩
    rwa [lifted]

#print axioms three_delta
#print axioms torsion_translate
#print axioms old_translate
#print axioms local_digit
end OMA.SemiMagicCubes.WholeSquareSixShiftLocal

