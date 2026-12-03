import WholeSquareMixedCubicTieContent
import WholeSquareMixedCubicTransversals

/-! Reconstruction of the cubic class of the six gaps in the paired tie. -/
namespace OMA.SemiMagicCubes.WholeSquareTieTorusArms
open WholeSquareMixedCubicTieGeometry (axisGap gap_coordinates middle product)

/-- One common cube from the four normalized axial roots converts their
two opposite differences into the physical central rectangle product. -/
theorem center {r S b X Z a a' c c' : ℚ} (r0 : r≠0) (r1 : r^3≠1) (sr : S≠r^3)
    (hb : b^3=middle (r^3) S) (hxz : X*Z=product (r^3) S)
    (aa : a^3=1-X) (at' : a'^3=1-WholeSquareMixedCubicTieGeometry.slope (r^3) S*X)
    (cc : c^3=1-Z) (ct : c'^3=1-WholeSquareMixedCubicTieGeometry.slope (r^3) S*Z)
    (an : a≠0) (an' : a'≠0) (cn : c≠0) (cn' : c'≠0) :
    (axisGap (WholeSquareMixedCubicTieGeometry.slope (r^3) S*X)-axisGap X)*(axisGap (WholeSquareMixedCubicTieGeometry.slope (r^3) S*Z)-axisGap Z)=
      (r^3-S)*(b^2/(r*(a*a'*c*c')))^3 := by
  have hn {a k : ℚ} (h : a^3=k) (n : a≠0) : k≠0 := h ▸ pow_ne_zero 3 n
  rw [(gap_coordinates (hn aa an) (hn at' an')).2.2,
    (gap_coordinates (hn cc cn) (hn ct cn')).2.2,←aa,←at',←cc,←ct]
  have h := WholeSquareMixedCubicTieContent.axial_gap_product r0 r1 sr hb hxz aa at' cc ct
  have ha : a'^3-a^3= X-WholeSquareMixedCubicTieGeometry.slope (r^3) S*X := by rw [at',aa]; ring
  have hc : c'^3-c^3= Z-WholeSquareMixedCubicTieGeometry.slope (r^3) S*Z := by rw [ct,cc]; ring
  rw [ha,hc] at h
  field_simp [r0] at h
  field_simp [r0,an,an',cn,cn']
  linear_combination h

/-- This identity holds at every pivot even in the absence of a tie. -/
theorem four_arms (v v' v'' h h' h'' : ℚ) :
    (v*h)*(v*v'*v''*h*h'*h'') = (v*h')*(v*h'')*(v'*h)*(v''*h) := by ring

/-- Once the arms come in pairs of classes d,e, the product class
and the central class determine one another by inversion. -/
theorem class_recovery {m delta R S d e a b c f n : ℚ} (nn : n≠0)
    (ctr : m=(R-S)*n^3)
    (arms : m*delta=(d*a^3)*(e*b^3)*(d*c^3)*(e*f^3)) :
    delta*(R-S)=(d*e)^2*(a*b*c*f/n)^3 := by
  rw [div_pow]
  field_simp [nn]
  rw [ctr] at arms
  linear_combination arms

#print axioms center
#print axioms four_arms
#print axioms class_recovery
end OMA.SemiMagicCubes.WholeSquareTieTorusArms

