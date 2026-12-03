import TwistedCubicStripSymmetry

namespace OMA.SemiMagicCubes.TwistedCubicIdeal103
open TwistedCubicProp3

set_option maxHeartbeats 0
set_option maxRecDepth 8192

noncomputable def pf0 (x1 x2 x3 y1 y2 y3 : ℝ) : ℝ := x2*y1 + x3*y1 - x1*y2 - x3*y2 - x1*y3 - x2*y3
noncomputable def pf1 (x1 x2 x3 y1 y2 y3 : ℝ) : ℝ := -x2*x3*y1 + x1*x3*y2 + x1*x2*y3 + y1*y2*y3 + y1 - y2 - y3
noncomputable def pf2 (x1 x2 x3 y1 y2 y3 : ℝ) : ℝ := 2*x1*y2 - x3*y2 + 2*x1*y3 - x2*y3 - 2*x1 + x2 + x3
noncomputable def pf3 (x1 x2 x3 y1 y2 y3 : ℝ) : ℝ := x1^2*y2 - x1*x3*y2 - y1^2*y2 + x1^2*y3 - x1*x2*y3 - y1^2*y3 - x1^2 + x1*x2 + x1*x3 - x2*x3 + y1^2 + y2*y3
noncomputable def pf4 (x1 x2 x3 y1 y2 y3 : ℝ) : ℝ := 2*x2*y1 - x3*y1 + x1*y3 - 2*x2*y3 - x1 + 2*x2 - x3
noncomputable def pf5 (x1 x2 x3 y1 y2 y3 : ℝ) : ℝ := x2^2*y1 - x2*x3*y1 - y1*y2^2 + x1*x2*y3 - x2^2*y3 + y2^2*y3 - x1*x2 + x2^2 + x1*x3 - x2*x3 - y2^2 + y1*y3
noncomputable def ph0 (x1 x2 x3 y1 y2 y3 : ℝ) : ℝ := x2*y1 + x3*y1 - x1*y2 - x3*y2 - x1*y3 - x2*y3
theorem mh0 (x1 x2 x3 y1 y2 y3 : ℝ) (f0 : pf0 x1 x2 x3 y1 y2 y3=0) : ph0 x1 x2 x3 y1 y2 y3=0 := by
  simp only [ph0, pf0] at *
  linear_combination (1) * f0
noncomputable def ph1 (x1 x2 x3 y1 y2 y3 : ℝ) : ℝ := x3^2*y1 - x3^2*y2 + x1*x2*y3 - x1*x3*y3 - x2*x3*y3 + y1*y2*y3 + y1 - y2 - y3
theorem mh1 (x1 x2 x3 y1 y2 y3 : ℝ) (f1 : pf1 x1 x2 x3 y1 y2 y3=0) (f0 : pf0 x1 x2 x3 y1 y2 y3=0) : ph1 x1 x2 x3 y1 y2 y3=0 := by
  simp only [ph1, pf1, pf0] at *
  linear_combination (1) * f1 + (x3) * f0
noncomputable def ph2 (x1 x2 x3 y1 y2 y3 : ℝ) : ℝ := x1*y2 - 1/2*x3*y2 + x1*y3 - 1/2*x2*y3 - x1 + 1/2*x2 + 1/2*x3
theorem mh2 (x1 x2 x3 y1 y2 y3 : ℝ) (f2 : pf2 x1 x2 x3 y1 y2 y3=0) : ph2 x1 x2 x3 y1 y2 y3=0 := by
  simp only [ph2, pf2] at *
  linear_combination (1/2) * f2
noncomputable def ph3 (x1 x2 x3 y1 y2 y3 : ℝ) : ℝ := x3^2*y2 + 4*y1^2*y2 + 2*x1*x2*y3 - 2*x1*x3*y3 + x2*x3*y3 + 4*y1^2*y3 - 2*x1*x2 + 3*x2*x3 - x3^2 - 4*y1^2 - 4*y2*y3
theorem mh3 (x1 x2 x3 y1 y2 y3 : ℝ) (f3 : pf3 x1 x2 x3 y1 y2 y3=0) (f2 : pf2 x1 x2 x3 y1 y2 y3=0) : ph3 x1 x2 x3 y1 y2 y3=0 := by
  simp only [ph3, pf3, pf2] at *
  linear_combination (-4) * f3 + (2*x1 - x3) * f2
noncomputable def ph4 (x1 x2 x3 y1 y2 y3 : ℝ) : ℝ := x3*y1 - x3*y2 - 1/3*x1*y3 - 1/3*x2*y3 - 1/3*x1 - 1/3*x2 + 2/3*x3
theorem mh4 (x1 x2 x3 y1 y2 y3 : ℝ) (f4 : pf4 x1 x2 x3 y1 y2 y3=0) (f0 : pf0 x1 x2 x3 y1 y2 y3=0) (f2 : pf2 x1 x2 x3 y1 y2 y3=0) : ph4 x1 x2 x3 y1 y2 y3=0 := by
  simp only [ph4, pf4, pf0, pf2] at *
  linear_combination (-1/3) * f4 + (2/3) * f0 + (1/3) * f2
noncomputable def ph5 (x1 x2 x3 y1 y2 y3 : ℝ) : ℝ := x3^2*y1 + 3/4*x2*x3*y2 - 3/2*x3^2*y2 - 1/2*y1*y2^2 + 1/2*x1*x2*y3 + 1/4*x2^2*y3 - 3/2*x2*x3*y3 + 1/2*y2^2*y3 + 1/4*x2^2 - 1/2*x1*x3 - 1/4*x2*x3 + 1/2*x3^2 - 1/2*y2^2 + 1/2*y1*y3
theorem mh5 (x1 x2 x3 y1 y2 y3 : ℝ) (f5 : pf5 x1 x2 x3 y1 y2 y3=0) (f0 : pf0 x1 x2 x3 y1 y2 y3=0) (f2 : pf2 x1 x2 x3 y1 y2 y3=0) : ph5 x1 x2 x3 y1 y2 y3=0 := by
  simp only [ph5, pf5, pf0, pf2] at *
  linear_combination (1/2) * f5 + (-1/2*x2 + x3) * f0 + (-1/4*x2 + 1/2*x3) * f2
noncomputable def ph6 (x1 x2 x3 y1 y2 y3 : ℝ) : ℝ := x1*y2 - 1/2*x3*y2 + x1*y3 - 1/2*x2*y3 - x1 + 1/2*x2 + 1/2*x3
theorem mh6 (x1 x2 x3 y1 y2 y3 : ℝ) (h2 : ph2 x1 x2 x3 y1 y2 y3=0) : ph6 x1 x2 x3 y1 y2 y3=0 := by
  simp only [ph6, ph2] at *
  linear_combination (1) * h2
noncomputable def ph7 (x1 x2 x3 y1 y2 y3 : ℝ) : ℝ := x3^2*y2 + 4*y1^2*y2 + 2*x1*x2*y3 - 2*x1*x3*y3 + x2*x3*y3 + 4*y1^2*y3 - 2*x1*x2 + 3*x2*x3 - x3^2 - 4*y1^2 - 4*y2*y3
theorem mh7 (x1 x2 x3 y1 y2 y3 : ℝ) (h3 : ph3 x1 x2 x3 y1 y2 y3=0) : ph7 x1 x2 x3 y1 y2 y3=0 := by
  simp only [ph7, ph3] at *
  linear_combination (1) * h3
noncomputable def ph8 (x1 x2 x3 y1 y2 y3 : ℝ) : ℝ := x3*y1 - x3*y2 - 1/3*x1*y3 - 1/3*x2*y3 - 1/3*x1 - 1/3*x2 + 2/3*x3
theorem mh8 (x1 x2 x3 y1 y2 y3 : ℝ) (h4 : ph4 x1 x2 x3 y1 y2 y3=0) : ph8 x1 x2 x3 y1 y2 y3=0 := by
  simp only [ph8, ph4] at *
  linear_combination (1) * h4
noncomputable def ph9 (x1 x2 x3 y1 y2 y3 : ℝ) : ℝ := x2*x3*y2 + 8/3*y1^2*y2 - 2/3*y1*y2^2 + 2/3*x1*x2*y3 + 1/3*x2^2*y3 + 8/3*y1^2*y3 - 4/3*y1*y2*y3 + 2/3*y2^2*y3 - 4/3*x1*x2 + 1/3*x2^2 - 2/3*x1*x3 + 5/3*x2*x3 - 8/3*y1^2 - 2/3*y2^2 + 2/3*y1*y3 - 8/3*y2*y3 - 4/3*y1 + 4/3*y2 + 4/3*y3
theorem mh9 (x1 x2 x3 y1 y2 y3 : ℝ) (h5 : ph5 x1 x2 x3 y1 y2 y3=0) (h1 : ph1 x1 x2 x3 y1 y2 y3=0) (h3 : ph3 x1 x2 x3 y1 y2 y3=0) : ph9 x1 x2 x3 y1 y2 y3=0 := by
  simp only [ph9, ph5, ph1, ph3] at *
  linear_combination (4/3) * h5 + (-4/3) * h1 + (2/3) * h3
noncomputable def ph10 (x1 x2 x3 y1 y2 y3 : ℝ) : ℝ := x1*x2*y3 - 2/3*x1*x3*y3 - 2/3*x2*x3*y3 + y1*y2*y3 + 1/3*x1*x3 + 1/3*x2*x3 - 2/3*x3^2 + y1 - y2 - y3
theorem mh10 (x1 x2 x3 y1 y2 y3 : ℝ) (h1 : ph1 x1 x2 x3 y1 y2 y3=0) (h8 : ph8 x1 x2 x3 y1 y2 y3=0) : ph10 x1 x2 x3 y1 y2 y3=0 := by
  simp only [ph10, ph1, ph8] at *
  linear_combination (1) * h1 + (-x3) * h8
noncomputable def ph11 (x1 x2 x3 y1 y2 y3 : ℝ) : ℝ := y1^2*y2 - y1*y2^2 + 1/3*x1*x3*y3 + 1/3*x2*x3*y3 + y1^2*y3 - y1*y2*y3 + y2^2*y3 - x1*x2 + 1/3*x1*x3 + 1/3*x2*x3 + 1/3*x3^2 - y1^2 - y2^2 + y1*y3 - y2*y3 - y1 + y2 + y3
theorem mh11 (x1 x2 x3 y1 y2 y3 : ℝ) (h0 : ph0 x1 x2 x3 y1 y2 y3=0) (h8 : ph8 x1 x2 x3 y1 y2 y3=0) (h6 : ph6 x1 x2 x3 y1 y2 y3=0) (h10 : ph10 x1 x2 x3 y1 y2 y3=0) (h7 : ph7 x1 x2 x3 y1 y2 y3=0) (h9 : ph9 x1 x2 x3 y1 y2 y3=0) : ph11 x1 x2 x3 y1 y2 y3=0 := by
  simp only [ph11, ph0, ph8, ph6, ph10, ph7, ph9] at *
  linear_combination (-3/2*x3) * h0 + (3/2*x2 + 3/2*x3) * h8 + (-3/2*x3) * h6 + (1) * h10 + (-3/4) * h7 + (3/2) * h9

end OMA.SemiMagicCubes.TwistedCubicIdeal103
