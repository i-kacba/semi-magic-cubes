import WholeSquareSecantEliminationSaturation

/-! A Pell seed, completed integrally in the northeast cell. Three
adjacent cube equations hold exactly after every dilation. -/
namespace OMA.SemiMagicCubes.WholeSquareSecantElimination

open ResearchClaims PrimitiveRoots WholeSquareMixedDistortion WholeSquareSecantClosure

/-- Clear the denominators of the reflected chord and doubled tangent
at Pell rectangle index three. The northeast entry is one below the
integer part of the missing positive cube root. -/
def pellBase : Grid ℤ :=
  ![![9730927263226569150375808342844110654461227805,
      10946497534036684156866575673194863487334904485,
      42292411754745079597776100456986105398416287703],
    ![16070944439647084400171168793602541749621691760,
      16559588020582299804230427304218835248765594550,
      42885858845396323041925851143131208277958239462],
    ![28178446500597421634083907445539591783965060890,
      28341327694242493435436993615745022950346361820,
      45962666237126838556875434889434616639040219712]]

def bump (i j : Fin 3) : ℤ := if (i,j)=(0,2) then 1 else 0
def pellControl (n : ℤ) : Grid ℤ := fun i j => n*pellBase i j+bump i j

private theorem base_order :
    pellBase.Injective2 ∧ (∀ i j, 0<pellBase i j) ∧
      (∀ i, StrictMono (pellBase i)) ∧ (∀ j, StrictMono (fun i => pellBase i j)) := by
  unfold Function.Injective2 StrictMono
  decide +kernel

private theorem base_cubes :
    moment pellBase 3 0 0=0 ∧ moment pellBase 3 1 0=0 ∧ moment pellBase 3 1 1=0 := by
  decide +kernel

private theorem base_hole :
    (pellBase 0 2+1)^3 < pellBase 0 1^3+pellBase 1 2^3-pellBase 1 1^3 := by
  decide +kernel

private theorem base_steps :
    Int.gcd (offset pellBase 1 0) (offset pellBase 1 2)=1 := by
  decide +kernel

private theorem unbumped (n : ℤ) (i j : Fin 3) (mem : (i,j)≠(0,2)) :
    pellControl n i j=n*pellBase i j := by simp [pellControl,bump,mem]

private theorem bumped (n : ℤ) : pellControl n 0 2=n*pellBase 0 2+1 := rfl

theorem pell_control_order {n : ℤ} (hn : 2≤n) :
    (pellControl n).Injective2 ∧ (∀ i j, 0<pellControl n i j) ∧
      (∀ i, StrictMono (pellControl n i)) ∧
      (∀ j, StrictMono (fun i => pellControl n i j)) := by
  obtain ⟨inj,pos,row,col⟩ := base_order
  have tick (i j : Fin 3) : 0≤bump i j ∧ bump i j≤1 := by
    unfold bump
    split <;> norm_num
  have imp (i j r t : Fin 3) (x : pellBase i j<pellBase r t) :
      pellControl n i j<pellControl n r t := by
    have h := mul_le_mul_of_nonneg_left (show 1≤pellBase r t-pellBase i j by omega)
      (show 0≤n by omega)
    unfold pellControl
    nlinarith only [h,hn,(tick i j).2,(tick r t).1]
  refine ⟨?_,?_,?_,?_⟩
  · intro i r j t e
    apply inj
    rcases lt_trichotomy (pellBase i j) (pellBase r t) with h | h | h
    · exact ((imp i j r t h).ne e).elim
    · exact h
    · exact ((imp r t i j h).ne e.symm).elim
  · intro i j
    exact add_pos_of_pos_of_nonneg (mul_pos (by omega) (pos i j)) (tick i j).1
  · intro i j t jt
    exact imp i j i t (row i jt)
  · intro j i r ir
    exact imp i j r j (col j ir)

theorem pell_offset_primitive (n : ℤ) : Primitive (offset (pellControl n)) := by
  intro p hp all
  let g := pellControl n
  have linear (i j : Fin 3) (mem : (i,j)≠(0,2)) :
      offset g i j=n*offset pellBase i j := by
    unfold offset g
    rw [unbumped n i j mem,unbumped n 0 0 (by decide)]
    ring
  have h₁ := all 1 0
  have h₂ := all 1 2
  change (p:ℤ) ∣ offset g 1 0 at h₁
  change (p:ℤ) ∣ offset g 1 2 at h₂
  rw [linear 1 0 (by decide)] at h₁
  rw [linear 1 2 (by decide)] at h₂
  have pn : (p:ℤ) ∣ n := by
    have cop := Int.isCoprime_iff_gcd_eq_one.mpr base_steps
    obtain ⟨x,y,b⟩ := cop
    have q : n=x*(n*offset pellBase 1 0)+y*(n*offset pellBase 1 2) := by
      linear_combination -n*b
    rw [q]
    exact dvd_add (h₁.mul_left x) (h₂.mul_left y)
  have v := all 0 2
  change (p:ℤ) ∣ offset g 0 2 at v
  have v' : offset g 0 2=n*(offset pellBase 0 2)+1 := by
    unfold g offset
    rw [bumped,unbumped n 0 0 (by decide)]
    ring
  rw [v'] at v
  exact (Nat.prime_iff_prime_int.mp hp).not_dvd_one
    (by simpa using dvd_sub v (pn.mul_right (offset pellBase 0 2)))

theorem pell_control_cubes (n : ℤ) :
    moment (pellControl n) 3 0 0=0 ∧ moment (pellControl n) 3 1 0=0 ∧
      moment (pellControl n) 3 1 1=0 := by
  let g := pellControl n
  have e (i j : Fin 3) (mem : (i,j)≠(0,2)) : g i j=n*pellBase i j := unbumped n i j mem
  obtain ⟨nw,sw,se⟩ := base_cubes
  constructor
  · change g 0 1^3+g 1 0^3-g 0 0^3-g 1 1^3=0
    rw [e 0 1 (by decide),e 1 0 (by decide),e 0 0 (by decide),e 1 1 (by decide)]
    change pellBase 0 1^3+pellBase 1 0^3-pellBase 0 0^3-pellBase 1 1^3=0 at nw
    linear_combination n^3*nw
  · constructor
    · change g 1 1^3+g 2 0^3-g 1 0^3-g 2 1^3=0
      rw [e 1 1 (by decide),e 2 0 (by decide),e 1 0 (by decide),e 2 1 (by decide)]
      change pellBase 1 1^3+pellBase 2 0^3-pellBase 1 0^3-pellBase 2 1^3=0 at sw
      linear_combination n^3*sw
    · change g 1 2^3+g 2 1^3-g 1 1^3-g 2 2^3=0
      rw [e 1 2 (by decide),e 2 1 (by decide),e 1 1 (by decide),e 2 2 (by decide)]
      change pellBase 1 2^3+pellBase 2 1^3-pellBase 1 1^3-pellBase 2 2^3=0 at se
      linear_combination n^3*se

theorem pell_control_missing {n : ℤ} (hn : 2≤n) :
    moment (pellControl n) 3 0 1<0 ∧
      n ∣ moment (pellControl n) 3 0 1-1 := by
  let g := pellControl n
  let r := pellBase 0 2
  let T := pellBase 0 1^3+pellBase 1 2^3-pellBase 1 1^3
  have e : moment g 3 0 1=(n*r+1)^3-n^3*T := by
    change g 0 2^3+g 1 1^3-g 0 1^3-g 1 2^3=_
    unfold g
    rw [bumped,unbumped n 1 1 (by decide),unbumped n 0 1 (by decide),
      unbumped n 1 2 (by decide)]
    dsimp [r,T]
    ring
  rw [e]
  constructor
  · have l : n*r+1≤n*(r+1) := by nlinarith only [hn]
    have p := (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).monotone l
    have b := mul_lt_mul_of_pos_left base_hole (pow_pos (show 0<n by omega) 3)
    nlinarith only [p,b]
  · refine ⟨n^2*(r^3-T)+3*n*r^2+3*r,?_⟩
    ring

theorem pell_control_den_scale (n : ℤ) :
    diagDen (offset (pellControl n))=n^3*diagDen (offset pellBase) := by
  apply (covered_den_num (g:=pellControl n) (h:=offset pellBase) (s:=n) ?_).1
  intro i j mem
  unfold offset
  rw [unbumped n i j mem.1,unbumped n 0 0 (by decide)]
  ring

/-- Primitive integer offsets with three exact closures, integral
reconstruction, and arbitrarily large common factor of the raw numerator
and denominator. The missing cubic is detected only after cancellation. -/
theorem pell_unbounded_content (B : ℤ) :
    ∃ n : ℤ, 2≤n ∧
      B < (Int.gcd (diagDen (offset (pellControl n))) (diagNum (offset (pellControl n))):ℤ) ∧
      B < offset (pellControl n) 2 2 ∧
      Primitive (offset (pellControl n)) ∧
      cleared (offset (pellControl n)) 0 0=0 ∧
      linearResidual (offset (pellControl n)) 1 0=0 ∧
      linearResidual (offset (pellControl n)) 0 1≠0 ∧
      (diagDen (offset (pellControl n)))^2 ∣ cleared (offset (pellControl n)) 0 1 := by
  let n := max (B+1) 2
  let g := pellControl n
  let h := offset g
  let a := g 0 0
  let D := diagDen h
  let N := diagNum h
  let C : ℤ := Int.gcd D N
  have hn : 2≤n := le_max_right _ _
  have nb : B<n := by have q : B+1≤n := le_max_left _ _; omega
  obtain ⟨_,pos,row,col⟩ := pell_control_order hn
  obtain ⟨nw,sw,se⟩ := pell_control_cubes n
  obtain ⟨dp,eq⟩ := reconstruct pos row col nw se
  change 0<D at dp
  change moment g 3 0 0=0 at nw
  change moment g 3 1 0=0 at sw
  have e : D*a=N := eq
  have dc : D∣C := Int.dvd_coe_gcd (dvd_refl D) ⟨a,e.symm⟩
  have cp : 0<C := by
    have q := Int.gcd_pos_of_ne_zero_left N (show D≠0 from dp.ne')
    change (0:ℤ)<(Int.gcd D N:ℤ)
    exact_mod_cast q
  have cb : B<C := by
    have ds := pell_control_den_scale n
    change D=n^3*diagDen (offset pellBase) at ds
    have bp : 0<diagDen (offset pellBase) := by
      have p := base_order
      exact (reconstruct p.2.1 p.2.2.1 p.2.2.2 base_cubes.1 base_cubes.2.2).1
    have v := mul_le_mul_of_nonneg_left (show 1≤diagDen (offset pellBase) by omega)
      (show 0≤n^3 by positivity)
    have w : n≤n^3 := by
      simpa only [pow_one] using pow_le_pow_right₀ (show 1≤n by omega) (by decide : 1≤3)
    have l := Int.le_of_dvd cp dc
    nlinarith only [ds,v,w,nb,l]
  have u : h 2 2=n*(pellBase 2 2-pellBase 0 0) := by
    unfold h g offset
    rw [unbumped n 2 2 (by decide),unbumped n 0 0 (by decide)]
    ring
  have W : B<h 2 2 := by
    have le : 1≤pellBase 2 2-pellBase 0 0 := by decide +kernel
    have w := mul_le_mul_of_nonneg_left le (show 0≤n by omega)
    nlinarith only [u,w,nb]
  have same : translated h a 1=g := by
    funext i j
    simp [translated,h,offset,a]
  have equiv (i j : Fin 2) : cleared h i j=0 ↔ moment g 3 i j=0 := by
    rw [← same]
    exact cleared_eq_zero_iff (by decide : (1:ℤ)≠0) dp.ne' (by simpa only [one_mul] using e) i j
  have nw' : cleared h 0 0=0 := (equiv 0 0).mpr nw
  have sw' : cleared h 1 0=0 := (equiv 1 0).mpr sw
  have ne' : cleared h 0 1≠0 := by
    intro p
    exact (pell_control_missing hn).1.ne ((equiv 0 1).mp p)
  have mp : 0 < mixed h 0 0 := by
    have rc : g 0 0^3+g 1 1^3=g 0 1^3+g 1 0^3 := by
      change g 0 1^3+g 1 0^3-g 0 0^3-g 1 1^3=0 at nw
      linarith only [nw]
    have p := mixed_difference_pos (g 0 0) (g 0 1) (g 1 0) (g 1 1)
      (pos 0 0) (row 0 (by decide)) (col 0 (by decide)) rc
    change 0 < mixed g 0 0 at p
    rw [← same,mixed_translate,one_mul] at p
    exact p
  have swr : linearResidual h 1 0=0 := by
    have q := eliminated_difference h 1 0
    rw [nw',sw',mul_zero,mul_zero,sub_zero] at q
    exact (mul_eq_zero.mp q.symm).resolve_left dp.ne'
  have ner : linearResidual h 0 1≠0 := by
    intro z
    have q := eliminated_difference h 0 1
    rw [nw',z,mul_zero,sub_zero,mul_zero] at q
    exact (mul_ne_zero mp.ne' ne') q
  exact ⟨n,hn,cb,W,pell_offset_primitive n,nw',swr,ner,by
    rw [raw_residual_factor (h:=h) (a:=a) e]; exact dvd_mul_right _ _⟩

#print axioms pell_control_order
#print axioms pell_offset_primitive
#print axioms pell_control_cubes
#print axioms pell_control_missing
#print axioms pell_control_den_scale
#print axioms pell_unbounded_content

end OMA.SemiMagicCubes.WholeSquareSecantElimination
