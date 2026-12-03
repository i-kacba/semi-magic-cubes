import RowSlopeSquare

/-! Positive rational rows have a unique lift for fixed cube gaps and root-step ratio. -/

namespace OMA.SemiMagicCubes.RowSlopeSquare

theorem slope_window {H K q v x d : ℚ} (hq : 0 < q) (hqv : q < v)
    (hx : 0 < x) (hd : 0 < d)
    (hb : (x+q*d)^3=x^3+H) (hc : (x+v*d)^3=x^3+K) :
    H*v < K*q ∧ K*q^3 < H*v^3 := by
  have hv := hq.trans hqv
  have ht := sub_pos.mpr hqv
  have lin : K*q-H*v = q*v*(v-q)*d^2*(3*x+(v+q)*d) := by
    linear_combination v*hb-q*hc
  have cub : H*v^3-K*q^3 = 3*x*d*q*v*(v-q)*(x*(v+q)+d*q*v) := by
    linear_combination q^3*hc-v^3*hb
  exact ⟨sub_pos.mp (lin ▸ by positivity), sub_pos.mp (cub ▸ by positivity)⟩

private theorem disc_decomp (H K q v : ℚ) :
    disc H K q v = (3*(K*q^2-H*v^2))^2 + 12*(K*q-H*v)*(H*v^3-K*q^3) := by
  unfold disc
  ring

private theorem positive_root {H K q v y : ℚ} (he : H*v < K*q) (hl : K*q^3 < H*v^3)
    (hy : y^2 = disc H K q v) (hz : 0 < branch H K q v y) : 0 < y := by
  let B := 3*(K*q^2-H*v^2)
  have he' := sub_pos.mpr he
  have hl' := sub_pos.mpr hl
  have larger : B^2 < y^2 := by
    rw [hy,disc_decomp]
    dsimp [B]
    linarith only [mul_pos he' hl']
  have posden : 0 < 6*(K*q-H*v) := by positivity
  have above : B < y := sub_pos.mp ((div_pos_iff_of_pos_right posden).mp hz)
  by_contra! h
  have small : 0 ≤ (B-y)*(B+y) := mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  nlinarith only [larger,small]

/-- The discriminant square root in the slope test has a forced sign. -/
theorem row_iff_positive {H K q v : ℚ} (hH : 0 < H) (hq : 0 < q) (hqv : q < v) :
    HasRow H K q v ↔ H*v < K*q ∧ K*q^3 < H*v^3 ∧ ∃ y : ℚ,
      0 < y ∧ y^2 = disc H K q v ∧ 0 < branch H K q v y ∧
        ∃ d : ℚ, 0<d ∧ d^3*((branch H K q v y+q)^3-(branch H K q v y)^3)=H := by
  constructor
  · intro row
    obtain ⟨x,d,hx,hd,hb,hc⟩ := row
    obtain ⟨he,hl⟩ := slope_window hq hqv hx hd hb hc
    obtain ⟨y,hy,hz,lift⟩ := (row_iff hH.ne' (sub_ne_zero.mpr he.ne')).mp ⟨x,d,hx,hd,hb,hc⟩
    exact ⟨he,hl,y,positive_root he hl hy hz,hy,hz,lift⟩
  · rintro ⟨he,_,y,_,hy,hz,lift⟩
    exact (row_iff hH.ne' (sub_ne_zero.mpr he.ne')).mpr ⟨y,hy,hz,lift⟩

/-- Two positive lifts of the same (possibly unnormalized) root steps and cube gaps agree. -/
theorem unique_lift {H K q v x d x' d' : ℚ} (hq : 0 < q) (hqv : q < v)
    (hx : 0 < x) (hd : 0 < d) (hb : (x+q*d)^3=x^3+H) (hc : (x+v*d)^3=x^3+K)
    (hx' : 0 < x') (hd' : 0 < d') (hb' : (x'+q*d')^3=x'^3+H) (hc' : (x'+v*d')^3=x'^3+K) :
    x=x' ∧ d=d' := by
  let z := x/d
  let z' := x'/d'
  have scaled {a t : ℚ} (ht : 0 < t) (b : (a+q*t)^3=a^3+H) (c : (a+v*t)^3=a^3+K) :
      t^3*((a/t+q)^3-(a/t)^3)=H ∧ t^3*((a/t+v)^3-(a/t)^3)=K := by
    constructor <;> field_simp [ht.ne'] <;> first | linear_combination b | linear_combination c
  obtain ⟨b,c⟩ := scaled hd hb hc
  obtain ⟨b',c'⟩ := scaled hd' hb' hc'
  obtain ⟨he,hl⟩ := slope_window hq hqv hx hd hb hc
  have polynomial {u t : ℚ} (b : t^3*((u+q)^3-u^3)=H) (c : t^3*((u+v)^3-u^3)=K) :
      3*(K*q-H*v)*u^2+3*(K*q^2-H*v^2)*u=H*v^3-K*q^3 := by
    have eq : K*((u+q)^3-u^3)-H*((u+v)^3-u^3)=0 := by rw [←b,←c]; ring
    linear_combination eq
  have p := polynomial b c
  have p' := polynomial b' c'
  change 3*(K*q-H*v)*z^2+3*(K*q^2-H*v^2)*z=_ at p
  change 3*(K*q-H*v)*z'^2+3*(K*q^2-H*v^2)*z'=_ at p'
  have product : (z-z')*(3*(K*q-H*v)*z*z'+(H*v^3-K*q^3))=0 := by
    linear_combination z'*p-z*p'
  have zp : 0 < z := div_pos hx hd
  have zp' : 0 < z' := div_pos hx' hd'
  have ep := sub_pos.mpr he
  have lp := sub_pos.mpr hl
  have same : z=z' := sub_eq_zero.mp ((mul_eq_zero.mp product).resolve_right (by positivity))
  change d^3*((z+q)^3-z^3)=H at b
  change d'^3*((z'+q)^3-z'^3)=H at b'
  rw [←same] at b'
  have nz : 0 < (z+q)^3-z^3 := sub_pos.mpr (by gcongr; linarith)
  have dt : d^3=d'^3 := mul_right_cancel₀ nz.ne' (b.trans b'.symm)
  have dd : d=d' := by
    rcases lt_trichotomy d d' with h|h|h
    · have : d^3 < d'^3 := by gcongr
      linarith
    · exact h
    · have : d'^3 < d^3 := by gcongr
      linarith
  change x/d=x'/d' at same
  rw [←dd] at same
  exact ⟨(div_mul_cancel₀ x hd.ne').symm.trans ((congrArg (· * d) same).trans
    (div_mul_cancel₀ x' hd.ne')),dd⟩

/-- At fixed cube gaps, the ratio (b-a)/(c-a) identifies the entire positive rational triple. -/
theorem root_slope_injective {a b c A B C : ℚ}
    (ha : 0<a) (hab : a<b) (hbc : b<c) (hA : 0<A) (hAB : A<B) (hBC : B<C)
    (first : b^3-a^3=B^3-A^3) (last : c^3-a^3=C^3-A^3)
    (slope : (b-a)/(c-a)=(B-A)/(C-A)) : a=A ∧ b=B ∧ c=C := by
  let q := (b-a)/(c-a)
  have dc := sub_pos.mpr (hab.trans hbc)
  have dC := sub_pos.mpr (hAB.trans hBC)
  have qp : 0<q := div_pos (sub_pos.mpr hab) dc
  have q1 : q<1 := (div_lt_one dc).mpr (by linarith)
  have qb : q*(c-a)=b-a := div_mul_cancel₀ _ dc.ne'
  have qB : q*(C-A)=B-A := by dsimp [q]; rw [slope]; exact div_mul_cancel₀ _ dC.ne'
  obtain ⟨eq,ds⟩ := unique_lift (H:=b^3-a^3) (K:=c^3-a^3) qp q1 ha dc
    (by rw [qb]; ring) (by ring) hA dC
    (by rw [qB,first]; ring) (by rw [last]; ring)
  rw [ds] at qb
  exact ⟨eq,by linarith only [qb,qB,eq],by linarith only [ds,eq]⟩

#print axioms root_slope_injective

#print axioms slope_window
#print axioms row_iff_positive
#print axioms unique_lift

end OMA.SemiMagicCubes.RowSlopeSquare
