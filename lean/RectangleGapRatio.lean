import RectangleQuotientRankTermination

namespace OMA.SemiMagicCubes.RectangleGapRatio

open ResearchClaims RectangleQuotient

/-- A missing positive point on the quotient rules out both orientations of
the perpendicular ratio, for any pair of rows and any pair of columns. -/
theorem excluded {m n : ℚ} (hm : 0 < m) (hn : 0 < n) (noPoint : ¬PositivePoint m n)
    {x : Grid ℚ} (hx : SortedRootGrid x) {i k j l : Fin 3} (hik : i < k) (_hjl : j < l) :
    (x i l^3-x i j^3)/(x k j^3-x i j^3) ≠ m/n ∧
    (x i l^3-x i j^3)/(x k j^3-x i j^3) ≠ n/m := by
  let H := x i l^3-x i j^3
  let V := x k j^3-x i j^3
  have mono := Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)
  have vp : 0 < V := sub_pos.mpr (mono (hx.2.2.2.1 j hik))
  have rect : x i j^3+x k l^3=x i l^3+x k j^3 := by
    linarith only [hx.2.2.2.2 i j,hx.2.2.2.2 i l,hx.2.2.2.2 k j,hx.2.2.2.2 k l]
  change H/V ≠ m/n ∧ H/V ≠ n/m
  constructor
  · intro eq
    have Hval : H=m*(V/n) := by rw [(div_eq_iff vp.ne').mp eq]; ring
    have Vval : V=n*(V/n) := by field_simp
    apply noPoint (rectangle_point (a:=x i j) (b:=x k j) (c:=x i l) (d:=x k l)
      (hx.2.1 i j) hm hn (div_pos vp hn) ?_ ?_ ?_)
    all_goals dsimp [H,V] at Hval Vval ⊢; linarith only [Hval,Vval,rect]
  · intro eq
    have Hval : H=n*(V/m) := by rw [(div_eq_iff vp.ne').mp eq]; ring
    have Vval : V=m*(V/m) := by field_simp
    apply noPoint (rectangle_point (a:=x i j) (b:=x i l) (c:=x k j) (d:=x k l)
      (hx.2.1 i j) hm hn (div_pos vp hm) ?_ ?_ ?_)
    all_goals dsimp [H,V] at Hval Vval ⊢; linarith only [Hval,Vval,rect]

theorem excluded_64477_67 {x : Grid ℚ} (hx : SortedRootGrid x) {i k j l : Fin 3}
    (hik : i < k) (hjl : j < l) :
    (x i l^3-x i j^3)/(x k j^3-x i j^3) ≠ 64477/67 ∧
    (x i l^3-x i j^3)/(x k j^3-x i j^3) ≠ 67/64477 :=
  excluded (by norm_num) (by norm_num) RectangleQuotientRankTermination.not_positivePoint hx hik hjl

#print axioms excluded
#print axioms excluded_64477_67

end OMA.SemiMagicCubes.RectangleGapRatio
