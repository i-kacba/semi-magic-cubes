import TwistedCubicIdeal300Trace01

namespace OMA.SemiMagicCubes.TwistedCubicIdeal300
open TwistedCubicProp3

set_option maxHeartbeats 0
set_option maxRecDepth 8192

noncomputable def ph12 (x1 x2 x3 y1 y2 y3 : ℝ) : ℝ := x1*x2*y3 - y1*y2*y3 - 1/3*x1*x3 - 1/3*x2*x3 + 2/3*x3^2 + y1 + y2 - y3
theorem mh12 (x1 x2 x3 y1 y2 y3 : ℝ) (h7 : ph7 x1 x2 x3 y1 y2 y3=0) (h10 : ph10 x1 x2 x3 y1 y2 y3=0) : ph12 x1 x2 x3 y1 y2 y3=0 := by
  simp only [ph12, ph7, ph10] at *
  linear_combination (1) * h7 + (-x3) * h10
noncomputable def ph13 (x1 x2 x3 y1 y2 y3 : ℝ) : ℝ := y1^2*y2 + y1*y2^2 + y1^2*y3 + y1*y2*y3 + y2^2*y3 - x1*x2 + x1*x3 + x2*x3 - x3^2 - y1^2 - y2^2 - y1*y3 - y2*y3 - y1 - y2 + y3
theorem mh13 (x1 x2 x3 y1 y2 y3 : ℝ) (h6 : ph6 x1 x2 x3 y1 y2 y3=0) (h10 : ph10 x1 x2 x3 y1 y2 y3=0) (h8 : ph8 x1 x2 x3 y1 y2 y3=0) (h12 : ph12 x1 x2 x3 y1 y2 y3=0) (h9 : ph9 x1 x2 x3 y1 y2 y3=0) (h11 : ph11 x1 x2 x3 y1 y2 y3=0) : ph13 x1 x2 x3 y1 y2 y3=0 := by
  simp only [ph13, ph6, ph10, ph8, ph12, ph9, ph11] at *
  linear_combination (3/2*x3) * h6 + (-3/2*x2 - 3/2*x3) * h10 + (-3/2*x3) * h8 + (-3) * h12 + (-3/4) * h9 + (3/2) * h11
noncomputable def ph14 (x1 x2 x3 y1 y2 y3 : ℝ) : ℝ := x2^2*y3^2 + y2^2*y3^2 + 4/3*y1*y2^2 - x2^2*y3 + 7/3*x1*x3*y3 - 4/3*x2*x3*y3 + 2/3*y1*y2*y3 + 1/3*y2^2*y3 - y1*y3^2 - 5/9*x1*x2 + 1/9*x2^2 + 5/9*x1*x3 + 1/3*x2*x3 - 4/9*x3^2 + y1*y2 - 1/3*y2^2 - 4/3*y1*y3 - y2*y3 - 2/3*y1 - 2/3*y2 + 2/3*y3
theorem mh14 (x1 x2 x3 y1 y2 y3 : ℝ) (h12 : ph12 x1 x2 x3 y1 y2 y3=0) (h8 : ph8 x1 x2 x3 y1 y2 y3=0) (h13 : ph13 x1 x2 x3 y1 y2 y3=0) (h9 : ph9 x1 x2 x3 y1 y2 y3=0) (h11 : ph11 x1 x2 x3 y1 y2 y3=0) : ph14 x1 x2 x3 y1 y2 y3=0 := by
  simp only [ph14, ph12, ph8, ph13, ph9, ph11] at *
  linear_combination (y2 + 2*y3) * h12 + (-x2*y3 + 1/3*x3) * h8 + (4/3*y3 + 10/9) * h13 + (-1/2) * h9 + (-1/2*y3 + 1/3) * h11
noncomputable def ph15 (x1 x2 x3 y1 y2 y3 : ℝ) : ℝ := x1^2*y3^2 + y1^2*y3^2 - 4/3*y1*y2^2 - x1^2*y3 - 4/3*x1*x3*y3 + 7/3*x2*x3*y3 - y1^2*y3 - 2/3*y1*y2*y3 - 4/3*y2^2*y3 - y2*y3^2 + 1/9*x1^2 + 7/9*x1*x2 - x1*x3 - 7/9*x2*x3 + 8/9*x3^2 + y1^2 + y1*y2 + 4/3*y2^2 + 1/3*y1*y3 + 2/3*y1 + 2/3*y2 - 2/3*y3
theorem mh15 (x1 x2 x3 y1 y2 y3 : ℝ) (h12 : ph12 x1 x2 x3 y1 y2 y3=0) (h6 : ph6 x1 x2 x3 y1 y2 y3=0) (h8 : ph8 x1 x2 x3 y1 y2 y3=0) (h10 : ph10 x1 x2 x3 y1 y2 y3=0) (h13 : ph13 x1 x2 x3 y1 y2 y3=0) (h9 : ph9 x1 x2 x3 y1 y2 y3=0) (h11 : ph11 x1 x2 x3 y1 y2 y3=0) : ph15 x1 x2 x3 y1 y2 y3=0 := by
  simp only [ph15, ph12, ph6, ph8, ph10, ph13, ph9, ph11] at *
  linear_combination (y1) * h12 + (-x1*y3) * h6 + (x1*y3 + 1/2*x3*y3 - 1/3*x3) * h8 + (x1*y3 + 1/3*x1 + 1/3*x2 - 2/3*x3) * h10 + (-10/9) * h13 + (1/4*y3 + 1/2) * h9 + (-1/3) * h11
noncomputable def ph16 (x1 x2 x3 y1 y2 y3 : ℝ) : ℝ := x1*x2*x3 - x1*x3^2 - x2*x3^2 + x3^3 + 7/3*x3*y2^2 - 7/3*x2*y2*y3 - 7/6*x3*y2*y3 + 8/3*x1*y3^2 - 5/6*x2*y3^2 + x3*y3^2 + 7/9*x2*y2 - 7/6*x3*y2 - 11/9*x1*y3 + 31/9*x2*y3 - 11/18*x3*y3 + 1/9*x1 - 19/18*x2 + 17/18*x3
theorem mh16 (x1 x2 x3 y1 y2 y3 : ℝ) (h13 : ph13 x1 x2 x3 y1 y2 y3=0) (h10 : ph10 x1 x2 x3 y1 y2 y3=0) (h8 : ph8 x1 x2 x3 y1 y2 y3=0) (h6 : ph6 x1 x2 x3 y1 y2 y3=0) : ph16 x1 x2 x3 y1 y2 y3=0 := by
  simp only [ph16, ph13, ph10, ph8, ph6] at *
  linear_combination (-x3) * h13 + (y1*y2 + y1*y3 - 1/2*y2*y3 - 3/2*y3^2 - y1 + 11/6*y2 + 7/6*y3 - 2) * h10 + (y1*y3 - y2*y3 - 1/3*y1 + 1/3*y2 + 7/3*y3 - 7/9) * h8 + (y2*y3 + 3/2*y3^2 - 1/3*y2 - 2*y3 + 1/2) * h6
noncomputable def ph17 (x1 x2 x3 y1 y2 y3 : ℝ) : ℝ := x1*x3^2*y3 + x2*x3^2*y3 - x3^3*y3 - 4/3*x3*y2^2*y3 + 4/3*x2*y2*y3^2 + 2/3*x3*y2*y3^2 - 5/3*x1*y3^3 + 1/3*x2*y3^3 - x3*y3^3 - 1/3*x1*x3^2 - 1/3*x2*x3^2 + 2/3*x3^3 - 4/9*x2*y2*y3 + 2/3*x3*y2*y3 - 1/9*x1*y3^2 - 25/9*x2*y3^2 + 10/9*x3*y3^2 + 11/9*x1*y3 + 17/9*x2*y3 - 19/9*x3*y3 - 1/3*x1 - 1/3*x2 + 2/3*x3
theorem mh17 (x1 x2 x3 y1 y2 y3 : ℝ) (h16 : ph16 x1 x2 x3 y1 y2 y3=0) (h12 : ph12 x1 x2 x3 y1 y2 y3=0) (h8 : ph8 x1 x2 x3 y1 y2 y3=0) (h10 : ph10 x1 x2 x3 y1 y2 y3=0) : ph17 x1 x2 x3 y1 y2 y3=0 := by
  simp only [ph17, ph16, ph12, ph8, ph10] at *
  linear_combination (-y3) * h16 + (x3) * h12 + (y3^2 - 1/3*y3) * h8 + (y2*y3 - 1) * h10
noncomputable def ph18 (x1 x2 x3 y1 y2 y3 : ℝ) : ℝ := x1*x2^2 - x2^2*x3 - x1*x3^2 + x3^3 + 7/2*x3*y2^2 - 5/6*x2*y2*y3 - 5/2*x3*y2*y3 + 16/3*x1*y3^2 - 7/6*x2*y3^2 + x3*y3^2 + 5/6*x2*y2 - x3*y2 - 10/3*x1*y3 + 8/3*x2*y3 + 1/2*x3*y3 + 1/3*x1 - 1/6*x2 - 1/6*x3
theorem mh18 (x1 x2 x3 y1 y2 y3 : ℝ) (h13 : ph13 x1 x2 x3 y1 y2 y3=0) (h6 : ph6 x1 x2 x3 y1 y2 y3=0) (h8 : ph8 x1 x2 x3 y1 y2 y3=0) (h10 : ph10 x1 x2 x3 y1 y2 y3=0) (h16 : ph16 x1 x2 x3 y1 y2 y3=0) : ph18 x1 x2 x3 y1 y2 y3=0 := by
  simp only [ph18, ph13, ph6, ph8, ph10, ph16] at *
  linear_combination (-x2) * h13 + (y1*y2 + y2^2 + y1*y3 + 1/2*y2*y3 - y1 + 5/6*y2 - 1/2*y3 - 3/2) * h6 + (-y1*y2 - y2^2 + 1/3*y1 - 4/3*y2 + 2*y3 + 4/9) * h8 + (-y1*y2 - 3/2*y2^2 - y1*y3 - 1/2*y2*y3 + y1 - 5/6*y2 - 1/6*y3 + 2) * h10 + (1) * h16
noncomputable def ph19 (x1 x2 x3 y1 y2 y3 : ℝ) : ℝ := x2^2*x3*y3 - x2*x3^2*y3 - 5/3*x3*y2^2*y3 + 4/3*x3*y2*y3^2 - 8/3*x1*y3^3 + 1/3*x2*y3^3 - 1/3*x2^2*x3 + 2/3*x2*x3^2 - 1/3*x3^3 + 7/9*x3*y2^2 - 2*x2*y2*y3 + 4/9*x3*y2*y3 + 8/3*x1*y3^2 + 2/3*x2*y3^2 - 7/9*x3*y3^2 + 34/27*x2*y2 - 8/9*x3*y2 - 8/27*x1*y3 - 65/27*x2*y3 + 47/27*x3*y3 - 8/27*x1 + 22/27*x2 - 14/27*x3
theorem mh19 (x1 x2 x3 y1 y2 y3 : ℝ) (h18 : ph18 x1 x2 x3 y1 y2 y3=0) (h12 : ph12 x1 x2 x3 y1 y2 y3=0) (h8 : ph8 x1 x2 x3 y1 y2 y3=0) (h10 : ph10 x1 x2 x3 y1 y2 y3=0) (h6 : ph6 x1 x2 x3 y1 y2 y3=0) (h16 : ph16 x1 x2 x3 y1 y2 y3=0) (h17 : ph17 x1 x2 x3 y1 y2 y3=0) : ph19 x1 x2 x3 y1 y2 y3=0 := by
  simp only [ph19, ph18, ph12, ph8, ph10, ph6, ph16, ph17] at *
  linear_combination (-y3) * h18 + (x2) * h12 + (-y2*y3 + y3^2 - 2/3*y3 + 1) * h8 + (-y2*y3 + 1) * h10 + (y2*y3 - 1) * h6 + (1/3) * h16 + (-1) * h17
noncomputable def ph20 (x1 x2 x3 y1 y2 y3 : ℝ) : ℝ := x1^2*x2 - x1^2*x3 - x2*x3^2 + x3^3 + 7/2*x3*y2^2 + 8/3*x1*y1*y3 - 7/2*x2*y2*y3 - x3*y2*y3 + 10/3*x1*y3^2 - 2/3*x2*y3^2 + x3*y3^2 - 1/3*x1*y1 + 7/6*x2*y2 - 5/2*x3*y2 - 10/3*x1*y3 + 14/3*x2*y3 + 4/3*x1 - 5/3*x2 + 1/3*x3
theorem mh20 (x1 x2 x3 y1 y2 y3 : ℝ) (h13 : ph13 x1 x2 x3 y1 y2 y3=0) (h8 : ph8 x1 x2 x3 y1 y2 y3=0) (h10 : ph10 x1 x2 x3 y1 y2 y3=0) (h6 : ph6 x1 x2 x3 y1 y2 y3=0) (h16 : ph16 x1 x2 x3 y1 y2 y3=0) : ph20 x1 x2 x3 y1 y2 y3=0 := by
  simp only [ph20, ph13, ph8, ph10, ph6, ph16] at *
  linear_combination (-x1) * h13 + (y1^2 + y1*y2 + 4/3*y1 - 1/3*y2 + 1/3*y3 - 11/9) * h8 + (1/2*y1*y2 - 1/2*y1*y3 - y2*y3 + 5/3*y2 - 2/3*y3) * h10 + (1/2*y1*y3 + y2*y3 - 1/2*y1 - 2/3*y2 + 1/3*y3 - 2/3) * h6 + (1) * h16
noncomputable def ph21 (x1 x2 x3 y1 y2 y3 : ℝ) : ℝ := x1^2*x3*y3 + x2*x3^2*y3 - x3^3*y3 - 3*x3*y2^2*y3 - 5/3*x1*y1*y3^2 + 3*x2*y2*y3^2 + x3*y2*y3^2 - 10/3*x1*y3^3 + 2/3*x2*y3^3 - x3*y3^3 - 1/3*x1^2*x3 + 1/3*x1*x3^2 - 1/3*x2*x3^2 + 1/3*x3^3 + 7/9*x3*y2^2 - 2/3*x1*y1*y3 - 16/9*x2*y2*y3 + 10/9*x3*y2*y3 + 44/9*x1*y3^2 - 43/9*x2*y3^2 + 2/3*x3*y3^2 + x1*y1 + 7/27*x2*y2 + 1/9*x3*y2 - 110/27*x1*y3 + 94/27*x2*y3 - 10/27*x3*y3 + 28/27*x1 - 23/27*x2 - 5/27*x3
theorem mh21 (x1 x2 x3 y1 y2 y3 : ℝ) (h20 : ph20 x1 x2 x3 y1 y2 y3=0) (h12 : ph12 x1 x2 x3 y1 y2 y3=0) (h8 : ph8 x1 x2 x3 y1 y2 y3=0) (h10 : ph10 x1 x2 x3 y1 y2 y3=0) (h6 : ph6 x1 x2 x3 y1 y2 y3=0) (h16 : ph16 x1 x2 x3 y1 y2 y3=0) : ph21 x1 x2 x3 y1 y2 y3=0 := by
  simp only [ph21, ph20, ph12, ph8, ph10, ph6, ph16] at *
  linear_combination (-y3) * h20 + (x1) * h12 + (y1*y3 + 1/3*y3 - 1) * h8 + (1/2*y2*y3 - 1/2*y3^2) * h10 + (1/2*y3^2 - 1/2*y3) * h6 + (1/3) * h16
noncomputable def ph22 (x1 x2 x3 y1 y2 y3 : ℝ) : ℝ := x1^2*y3 - x2^2*y3 + 4*x1*x3*y3 - 4*x2*x3*y3 - 3*y1^2*y3 + 3*y2^2*y3
theorem mh22 (x1 x2 x3 y1 y2 y3 : ℝ) (h9 : ph9 x1 x2 x3 y1 y2 y3=0) (h10 : ph10 x1 x2 x3 y1 y2 y3=0) (h8 : ph8 x1 x2 x3 y1 y2 y3=0) (h6 : ph6 x1 x2 x3 y1 y2 y3=0) (h12 : ph12 x1 x2 x3 y1 y2 y3=0) (h13 : ph13 x1 x2 x3 y1 y2 y3=0) (h11 : ph11 x1 x2 x3 y1 y2 y3=0) (h14 : ph14 x1 x2 x3 y1 y2 y3=0) : ph22 x1 x2 x3 y1 y2 y3=0 := by
  simp only [ph22, ph9, ph10, ph8, ph6, ph12, ph13, ph11, ph14] at *
  linear_combination (-3/8*y1 - 3/8*y2 - 3/4) * h9 + (3/8*x3*y2 - 3/2*x1*y3 + 3/8*x2*y3 - 9/4*x1 - 3/8*x2 + 9/8*x3) * h10 + (-3/4*x1*y3 + 3/4*x2*y3 - 3/4*x1 - 3/4*x2 + x3) * h8 + (3/4*x1*y3 + 3/4*x1) * h6 + (-3*y3 - 3/2) * h12 + (3/2*y1 - 2*y3 - 7/6) * h13 + (3/4*y3 + 1) * h11 + (3/2) * h14
noncomputable def ph23 (x1 x2 x3 y1 y2 y3 : ℝ) : ℝ := x1*x3*y3^2 - x2*x3*y3^2 - y1^2*y3^2 + y2^2*y3^2 + 2/3*y1*y2^2 - 1/12*x1*x3*y3 + 1/12*x2*x3*y3 + y1^2*y3 + 1/3*y1*y2*y3 - 1/3*y2^2*y3 - 1/4*y1*y3^2 + 1/4*y2*y3^2 - 1/36*x1^2 - 1/3*x1*x2 + 1/36*x2^2 + 7/18*x1*x3 + 5/18*x2*x3 - 1/3*x3^2 - 1/4*y1^2 - 5/12*y2^2 - 5/12*y1*y3 - 1/4*y2*y3 - 1/3*y1 - 1/3*y2 + 1/3*y3
theorem mh23 (x1 x2 x3 y1 y2 y3 : ℝ) (h22 : ph22 x1 x2 x3 y1 y2 y3=0) (h15 : ph15 x1 x2 x3 y1 y2 y3=0) (h14 : ph14 x1 x2 x3 y1 y2 y3=0) : ph23 x1 x2 x3 y1 y2 y3=0 := by
  simp only [ph23, ph22, ph15, ph14] at *
  linear_combination (1/4*y3 - 1/4) * h22 + (-1/4) * h15 + (1/4) * h14

end OMA.SemiMagicCubes.TwistedCubicIdeal300
