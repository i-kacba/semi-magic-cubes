import WholeSquareOuterSlopeAllCharts
import SpreadHeight

/-! A scale-weighted ordinary span test for the center and all crossing charts. -/
namespace OMA.SemiMagicCubes.WholeSquareOuterSlopeCenterSpan

open ResearchClaims WholeSquareOuterSlopeCertificate WholeSquareOuterSlopeSignedGrid

private theorem mixed_product {A B C D : ℤ} (ap : 0<A) (ab : A<B) (ac : A<C)
    (bd : B<D) (cd : C<D) (rect : A^3+D^3=B^3+C^3) :
    3*D<(B-A)*(C-A) := by
  let s := B+C-A
  have sp : 0 < s := by unfold s; omega
  have pos : 0 < s-D := mixed_difference_pos _ _ _ _ ap ab ac rect
  have six : 6 ∣ s-D := six_dvd_mixed_difference _ _ _ _ rect
  have depth : 6 ≤ s-D := Int.le_of_dvd pos six
  have top : (s-D)*s<2*((B-A)*(C-A)) := by
    simpa only [s,mul_assoc] using SpreadHeight.rectangle_mixed_height ap ab ac bd cd rect
  have bound := mul_le_mul_of_nonneg_right depth sp.le
  linarith only [top,bound,pos]

def lowerArea (g : Grid ℤ) (e f : WholeSquareOuterSlopeCharts.Axis) :=
  (g (e 0) (f 2)-g (e 0) (f 0))*(g (e 2) (f 0)-g (e 0) (f 0))

/-- The area uses two actual ordinary steps from the lower rectangle vertex.
Dividing by the exact content before taking the mixed difference retains
the full content as an additional factor. -/
theorem weighted_area {g : Grid ℤ} (hg : SortedRootGrid g)
    {e f : WholeSquareOuterSlopeCharts.Axis} (he : Valid e) (hf : Valid f) :
    3*mass g e f*g (e 2) (f 2)<lowerArea g e f := by
  obtain ⟨x⟩ := signed_frame hg he hf
  let A := x.d.A
  let B := x.d.A+x.d.u
  let C := x.d.C
  let D := x.d.C+x.d.v
  let m := mass g e f
  have ab : A<B := by dsimp [A,B]; linarith only [x.d.upos]
  have cd : C<D := by dsimp [C,D]; linarith only [x.d.vpos]
  have rect : A^3+D^3=B^3+C^3 := by
    have o := x.d.o
    unfold outer quad at o
    dsimp [A,B,C,D]
    linear_combination -o
  have cube := Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)
  have bd : B<D := cube.lt_iff_lt.mp (by linarith only [rect,cube x.d.AC])
  have k := mixed_product x.d.Apos ab x.d.AC bd cd rect
  calc
    _ = m^2*(3*D) := by rw [←x.c22]; dsimp [m,D]; ring
    _ < m^2*((B-A)*(C-A)) := mul_lt_mul_of_pos_left k (pow_pos x.mp 2)
    _ = lowerArea g e f := by
      unfold lowerArea
      rw [←x.c00,←x.c02,←x.c20]
      dsimp [m,A,B,C]
      ring

def centerArea (g : Grid ℤ) := (g 1 2-g 1 1)*(g 2 1-g 1 1)

theorem center_area {g : Grid ℤ} (hg : SortedRootGrid g) :
    3*(WholeSquareOuterSlopeCharts.content g 0 0:ℤ)*g 2 2<centerArea g := by
  simpa only [lowerArea,centerArea,mass,low0,low1,low2] using
    weighted_area hg (e:=low) (f:=low) (Or.inl rfl) (Or.inl rfl)

/-- A subcritical center area closes a height range regardless of the
sizes of the slope coefficient budgets. -/
theorem center_area_cutoff {g : Grid ℤ} (hg : SortedRootGrid g) {K : ℤ}
    (cap : (centerArea g)^2≤K*(WholeSquareOuterSlopeCharts.content g 0 0:ℤ)^2*g 2 2) :
    9*g 2 2<K := by
  let m : ℤ := WholeSquareOuterSlopeCharts.content g 0 0
  let Z := g 2 2
  have c := center_area hg
  have Zp : 0<Z := hg.2.1 2 2
  have mp : 0 < m := by
    change (0:ℤ)<(WholeSquareOuterSlopeCharts.content g 0 0:ℤ)
    exact_mod_cast Nat.pos_of_dvd_of_pos
      (Int.natCast_dvd.mp (WholeSquareOuterSlopeCharts.content_dvd g
        (by decide : (1:Fin 3)≠0) (by decide : (1:Fin 3)≠0)))
      (Int.natAbs_pos.mpr (hg.2.1 1 1).ne')
  have sq := pow_lt_pow_left₀ c (by change 0≤3*m*Z; positivity) (show (2:ℕ)≠0 by decide)
  apply lt_of_mul_lt_mul_right _ (show (0:ℤ) ≤ m^2*Z by positivity)
  calc
    (9*Z)*(m^2*Z)=(3*m*Z)^2 := by ring
    _ < (centerArea g)^2 := sq
    _ ≤ K*(m^2*Z) := by simpa only [mul_assoc] using cap

open WholeSquareOuterSlopeAllCharts

def chartArea (g : Grid ℤ) (i j : Fin 3) := lowerArea g (chartAxis i) (chartAxis j)

private theorem chart_weighted {g : Grid ℤ} (hg : SortedRootGrid g) (i j : Fin 3) :
    3*(WholeSquareOuterSlopeCharts.content g i j:ℤ)*peak g i j<chartArea g i j := by
  simpa only [chartArea,mass,peak,chartAxis_omit,chartAxis_last] using
    weighted_area hg (chartAxis_valid i) (chartAxis_valid j)

private theorem combine_pair {Z w m n A B F q E G J : ℤ}
    (zp : 0<Z) (wp : 0<w) (mp : 0 ≤ m) (fp : 0<F) (qp : 0<q)
    (qeq : w=m*n*q) (hZ : Z≤F*max A B) (wA : w≤A) (wB : w≤B)
    (ar : 3*m*A<E) (br : 3*n*B<G) (cost : Z^2*q^2≤F^2*J) :
    9*Z*w^2<F*q*(E*G) ∧ 81*Z^4*w^4<F^4*J*(E*G)^2 := by
  have np := pos_of_mul_pos_right (pos_of_mul_pos_left (qeq ▸ wp) qp.le) mp
  have Ap := wp.trans_le wA
  have Bp := wp.trans_le wB
  have ep : 0<E := (show 0≤3*m*A by positivity).trans_lt ar
  have prod : 9*(m*n)*(A*B)<E*G := calc
    _ = (3*m*A)*(3*n*B) := by ring
    _ < E*(3*n*B) := mul_lt_mul_of_pos_right ar (by positivity)
    _ < _ := mul_lt_mul_of_pos_left br ep
  have maxmin : max A B*min A B=A*B := by
    rcases le_total A B with h|h
    · rw [max_eq_right h,min_eq_left h,mul_comm]
    · rw [max_eq_left h,min_eq_right h]
  have zw : Z*w≤F*(A*B) := calc
    _ ≤ (F*max A B)*min A B :=
      mul_le_mul hZ (le_min wA wB) wp.le (zp.le.trans hZ)
    _ = _ := by rw [mul_assoc,maxmin]
  have area : 9*Z*w^2<F*q*(E*G) := calc
    _ = (Z*w)*(9*w) := by ring
    _ ≤ (F*(A*B))*(9*w) := mul_le_mul_of_nonneg_right zw (by positivity)
    _ = (F*q)*(9*(m*n)*(A*B)) := by rw [qeq]; ring
    _ < _ := mul_lt_mul_of_pos_left prod (mul_pos fp qp)
  refine ⟨area,?_⟩
  have pow := pow_lt_pow_left₀ area (show 0≤9*Z*w^2 by positivity) (show (2:ℕ)≠0 by decide)
  calc
    _ = Z^2*(9*Z*w^2)^2 := by ring
    _ < Z^2*(F*q*(E*G))^2 := mul_lt_mul_of_pos_left pow (pow_pos zp 2)
    _ = (Z^2*q^2)*(F^2*(E*G)^2) := by ring
    _ ≤ (F^2*J)*(F^2*(E*G)^2) := mul_le_mul_of_nonneg_right cost (by positivity)
    _ = _ := by ring

/-- Each crossing pair combines a bound improving with large q and a
geometric step bound improving with small q. The third inequality cancels q. -/
theorem crossing_area_budget {g : Grid ℤ} (hg : SortedRootGrid g) (hp : PrimitiveRoots.Primitive g)
    {i j k l u v : Fin 3} (ik : i≠k) (jl : j≠l) (ui : u≠i) (uk : u≠k) (vj : v≠j) (vl : v≠l) :
    let F := coverFactor i j k l
    let J := budget g i j*budget g k l
    let A := chartArea g i j*chartArea g k l
    let w := g u v
    ∃ q : ℤ, 0<q ∧
      w=(WholeSquareOuterSlopeCharts.content g i j:ℤ)*(WholeSquareOuterSlopeCharts.content g k l:ℤ)*q ∧
      (g 2 2)^2*q^2≤F^2*J ∧ 9*g 2 2*w^2<F*q*A ∧ 81*(g 2 2)^4*w^4<F^4*J*A^2 := by
  intro F J A w
  obtain ⟨q,qp,eq,b⟩ := crossing_bound hg hp ik jl ui uk vj vl
  have f : 0<F := by
    unfold F coverFactor
    split <;> decide
  have sh {a b : Fin 3} (h : u≠a) (k : v≠b) : w≤peak g a b :=
    ((hg.2.2.1 u).monotone (le_lastIndex k)).trans
      ((hg.2.2.2.1 (lastIndex b)).monotone (le_lastIndex h))
  exact ⟨q,qp,eq,b,combine_pair (hg.2.1 2 2) (hg.2.1 u v) (Int.natCast_nonneg _)
    f qp eq (cover hg ik jl) (sh ui vj) (sh uk vl) (chart_weighted hg i j) (chart_weighted hg k l) b⟩

#print axioms weighted_area
#print axioms crossing_area_budget
#print axioms center_area
#print axioms center_area_cutoff

end OMA.SemiMagicCubes.WholeSquareOuterSlopeCenterSpan
