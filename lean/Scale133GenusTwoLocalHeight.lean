import Scale133GenusTwoLocalParity

/-! The residual height statement for an actual third base, using the global upper bound only. -/

namespace OMA.SemiMagicCubes.Scale133Local

private theorem locked_cubic {a b c w D U : ℕ} (bg : b^3=a^3+152551*w^3)
    (cg : c^3=a^3+8727992*w^3) (eq : D*a*b=U*c*w) :
    (D:ℤ)^3*(a:ℤ)^3*((a:ℤ)^3+152551*(w:ℤ)^3)=
      (U:ℤ)^3*(w:ℤ)^3*((a:ℤ)^3+8727992*(w:ℤ)^3) := by
  have e : D^3*a^3*(a^3+152551*w^3)=U^3*w^3*(a^3+8727992*w^3) := by
    rw [←bg,←cg]
    calc _ = (D*a*b)^3 := by ring
         _ = (U*c*w)^3 := congrArg (·^3) eq
         _ = _ := by ring
  exact_mod_cast e

/-- A zero integer separation forces the corresponding known base. -/
theorem separations_of_unknown {a b c w : ℕ} (hw : 0<w)
    (bg : b^3=a^3+152551*w^3) (cg : c^3=a^3+8727992*w^3)
    (newA : a^3≠13824*w^3) (newB : 27*a^3≠1520875*w^3) :
    103*a*b≠660*c*w ∧ 1857*a*b≠20470*c*w := by
  have wp : 0<(w:ℤ) := by exact_mod_cast hw
  constructor
  · intro h
    have e := locked_cubic bg cg h
    have eq : ((a:ℤ)^3-13824*(w:ℤ)^3)*(1092727*(a:ℤ)^3+181514958625*(w:ℤ)^3)=0 := by
      linear_combination e
    have root := sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right (by positivity))
    exact newA (by exact_mod_cast root)
  · intro h
    have e := locked_cubic bg cg h
    have eq : (27*(a:ℤ)^3-1520875*(w:ℤ)^3)*(172901784411*(a:ℤ)^3+35884084836390336*(w:ℤ)^3)=0 := by
      linear_combination 729*e
    have root := sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right (by positivity))
    exact newB (by exact_mod_cast root)

/-- Isolate the global upper bound, specialization maps, and the three remaining
products. The finite masks, marked-point independence, and nonzero separations have proofs. -/
theorem third_row_height {G : Type*} [AddCommGroup G] {R A B : G} {a b c w : ℕ}
    (hw : 0<w) (bg : b^3=a^3+152551*w^3) (cg : c^3=a^3+8727992*w^3)
    (newA : a^3≠13824*w^3) (newB : 27*a^3≠1520875*w^3)
    (upper : Nonempty ((G ⧸ twice G) ↪ Fin 4))
    (f : Specializes R A B sieve571 a b c w) (g : Specializes R A B sieve1213 a b c w)
    (h : Specializes R A B sieve1321 a b c w) (k : Specializes R A B sieve1741 a b c w)
    (restO : CommonRep a b c w 0 0 → remainingO∣w)
    (restA : CommonRep a b c w 1 0 → remainingA∣Scale133GenusTwo.abscissaSeparation a b c w 103 660)
    (restB : CommonRep a b c w 0 1 → remainingB∣Scale133GenusTwo.abscissaSeparation a b c w 1857 20470) :
    10^183 < w := by
  obtain ⟨diffA,diffB⟩ := separations_of_unknown hw bg cg newA newB
  exact height_with_remaining hw bg cg diffA diffB
    (common_from_global R A B (span_of_upper_bound upper h) f g h k) restO restA restB

/-- Read the two unknown-start inequalities directly from a positive compatible base. -/
theorem unknown_primitive {T : ℚ} (row : ThirdRowDenominator.Compatible T)
    (nA : T≠13824/133) (nB : T≠1520875/3591) :
    ∃ a b c w : ℕ, 0<w ∧ T.num.natAbs=a^3 ∧ T.den=133*w^3 ∧
      b^3=a^3+152551*w^3 ∧ c^3=a^3+8727992*w^3 ∧
      a^3≠13824*w^3 ∧ 27*a^3≠1520875*w^3 := by
  obtain ⟨hp,a,b,c,w,hw,ha,hd,bg,cg⟩ := ThirdRowDenominator.compatible_iff.mp row
  have en : T.num=(a:ℤ)^3 := by
    rw [←Int.natAbs_of_nonneg (Rat.num_pos.mpr hp).le,ha]; push_cast; rfl
  have e : T=(a:ℚ)^3/(133*(w:ℚ)^3) := by
    calc T = (T.num : ℚ)/T.den := (Rat.num_div_den _).symm
         _ = _ := by rw [en,hd]; push_cast; rfl
  refine ⟨a,b,c,w,hw,ha,hd,bg,cg,?_,?_⟩
  · intro f; apply nA; rw [e]; apply (div_eq_div_iff (by positivity) (by norm_num)).mpr
    have f' : (a:ℚ)^3=13824*(w:ℚ)^3 := by exact_mod_cast f
    linear_combination 133*f'
  · intro f; apply nB; rw [e]; apply (div_eq_div_iff (by positivity) (by norm_num)).mpr
    have f' : 27*(a:ℚ)^3=1520875*(w:ℚ)^3 := by exact_mod_cast f
    linear_combination 133*f'

#print axioms separations_of_unknown
#print axioms third_row_height
#print axioms unknown_primitive

end OMA.SemiMagicCubes.Scale133Local
