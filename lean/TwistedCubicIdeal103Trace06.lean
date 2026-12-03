import TwistedCubicIdeal103Trace05

namespace OMA.SemiMagicCubes.TwistedCubicIdeal103
open TwistedCubicProp3

set_option maxHeartbeats 0
set_option maxRecDepth 8192

noncomputable def ph60 (x1 x2 x3 y1 y2 y3 : ℝ) : ℝ := x2*y1 - 1/2*x3*y2 + 1/3*x1*y3 - 7/6*x2*y3 - 2/3*x1 + 5/6*x2 - 1/6*x3
theorem mh60 (x1 x2 x3 y1 y2 y3 : ℝ) (h0 : ph0 x1 x2 x3 y1 y2 y3=0) (h6 : ph6 x1 x2 x3 y1 y2 y3=0) (h8 : ph8 x1 x2 x3 y1 y2 y3=0) : ph60 x1 x2 x3 y1 y2 y3=0 := by
  simp only [ph60, ph0, ph6, ph8] at *
  linear_combination (1) * h0 + (1) * h6 + (-1) * h8
noncomputable def ph61 (x1 x2 x3 y1 y2 y3 : ℝ) : ℝ := x3^2*y2 + 4*y1*y2^2 - 2*x1*x3*y3 + x2*x3*y3 + 2*y1*y2*y3 - 4*y2^2*y3 + 2*x1*x2 - 2*x1*x3 + x2*x3 - x3^2 + 4*y2^2 - 4*y1*y3 + 2*y1 - 2*y2 - 2*y3
theorem mh61 (x1 x2 x3 y1 y2 y3 : ℝ) (h7 : ph7 x1 x2 x3 y1 y2 y3=0) (h10 : ph10 x1 x2 x3 y1 y2 y3=0) (h11 : ph11 x1 x2 x3 y1 y2 y3=0) : ph61 x1 x2 x3 y1 y2 y3=0 := by
  simp only [ph61, ph7, ph10, ph11] at *
  linear_combination (1) * h7 + (-2) * h10 + (-4) * h11
noncomputable def ph62 (x1 x2 x3 y1 y2 y3 : ℝ) : ℝ := x2*x3*y2 + 2*y1*y2^2 + 1/3*x2^2*y3 - 4/9*x1*x3*y3 - 4/9*x2*x3*y3 + 2/3*y1*y2*y3 - 2*y2^2*y3 + 4/3*x1*x2 + 1/3*x2^2 - 16/9*x1*x3 + 5/9*x2*x3 - 4/9*x3^2 + 2*y2^2 - 2*y1*y3 + 2/3*y1 - 2/3*y2 - 2/3*y3
theorem mh62 (x1 x2 x3 y1 y2 y3 : ℝ) (h9 : ph9 x1 x2 x3 y1 y2 y3=0) (h10 : ph10 x1 x2 x3 y1 y2 y3=0) (h11 : ph11 x1 x2 x3 y1 y2 y3=0) : ph62 x1 x2 x3 y1 y2 y3=0 := by
  simp only [ph62, ph9, ph10, ph11] at *
  linear_combination (1) * h9 + (-2/3) * h10 + (-8/3) * h11
noncomputable def ph63 (x1 x2 x3 y1 y2 y3 : ℝ) : ℝ := y1^2*y2 - y1*y2^2 + 1/3*x1*x3*y3 + 1/3*x2*x3*y3 + y1^2*y3 - y1*y2*y3 + y2^2*y3 - x1*x2 + 1/3*x1*x3 + 1/3*x2*x3 + 1/3*x3^2 - y1^2 - y2^2 + y1*y3 - y2*y3 - y1 + y2 + y3
theorem mh63 (x1 x2 x3 y1 y2 y3 : ℝ) (h11 : ph11 x1 x2 x3 y1 y2 y3=0) : ph63 x1 x2 x3 y1 y2 y3=0 := by
  simp only [ph63, ph11] at *
  linear_combination (1) * h11
noncomputable def ph64 (x1 x2 x3 y1 y2 y3 : ℝ) : ℝ := y1*y2^2*y3 + 5/86*x3^2*y3^2 + 169/86*y1*y2*y3^2 - 135/86*y2^2*y3^2 + 105/172*y1*y3^3 - 105/172*y2*y3^3 + 15/86*y3^4 + 185/688*x1^2*y1 + 555/688*y1^3 - 95/688*x2^2*y2 + 331/172*y1*y2^2 - 285/688*y2^3 - 85/129*x1^2*y3 - 35/129*x2^2*y3 - 133/172*x1*x3*y3 + 68/43*x2*x3*y3 - 55/344*x3^2*y3 - 85/43*y1^2*y3 + 435/344*y1*y2*y3 - 201/172*y2^2*y3 - 75/344*y1*y3^2 - 195/344*y2*y3^2 + 5/344*y3^3 + 295/1032*x1^2 - 25/86*x1*x2 + 107/1032*x2^2 - 823/2064*x1*x3 + 739/2064*x2*x3 - 5/86*x3^2 + 60/43*y1^2 - 551/344*y1*y2 + 167/86*y2^2 - 2337/688*y1*y3 + 595/688*y2*y3 + 159/344*y3^2 + 155/172*y1 - 155/172*y2 - 155/172*y3
theorem mh64 (x1 x2 x3 y1 y2 y3 : ℝ) (h12 : ph12 x1 x2 x3 y1 y2 y3=0) (h17 : ph17 x1 x2 x3 y1 y2 y3=0) (h40 : ph40 x1 x2 x3 y1 y2 y3=0) (h44 : ph44 x1 x2 x3 y1 y2 y3=0) (h59 : ph59 x1 x2 x3 y1 y2 y3=0) : ph64 x1 x2 x3 y1 y2 y3=0 := by
  simp only [ph64, ph12, ph17, ph40, ph44, ph59] at *
  linear_combination (1) * h12 + (-5/24) * h17 + (1/6) * h40 + (1/6) * h44 + (1/3) * h59
noncomputable def ph65 (x1 x2 x3 y1 y2 y3 : ℝ) : ℝ := x1^2*y3^2 + 8/43*x3^2*y3^2 + 236/43*y1*y2*y3^2 - 1/43*y2^2*y3^2 + 84/43*y1*y3^3 - 84/43*y2*y3^3 + 24/43*y3^4 + 401/516*x1^2*y1 + 401/172*y1^3 - 271/516*x2^2*y2 - 191/43*y1*y2^2 - 271/172*y2^3 - 644/387*x1^2*y3 - 895/387*x2^2*y3 + 601/129*x1*x3*y3 + 283/129*x2*x3*y3 - 22/43*x3^2*y3 - 257/129*y1^2*y3 - 39/86*y1*y2*y3 - 319/129*y2^2*y3 + 327/86*y1*y3^2 - 199/86*y2*y3^2 + 2/43*y3^3 + 139/387*x1^2 - 553/86*x1*x2 + 266/387*x2^2 + 3589/1548*x1*x3 + 3743/1548*x2*x3 + 167/258*x3^2 - 95/258*y1^2 - 143/43*y1*y2 - 349/258*y2^2 - 55/172*y1*y3 + 433/172*y2*y3 + 98/43*y3^2 - 139/86*y1 + 139/86*y2 + 139/86*y3
theorem mh65 (x1 x2 x3 y1 y2 y3 : ℝ) (h13 : ph13 x1 x2 x3 y1 y2 y3=0) (h17 : ph17 x1 x2 x3 y1 y2 y3=0) (h40 : ph40 x1 x2 x3 y1 y2 y3=0) (h44 : ph44 x1 x2 x3 y1 y2 y3=0) (h59 : ph59 x1 x2 x3 y1 y2 y3=0) : ph65 x1 x2 x3 y1 y2 y3=0 := by
  simp only [ph65, ph13, ph17, ph40, ph44, ph59] at *
  linear_combination (1) * h13 + (-1) * h17 + (8/15) * h40 + (-7/15) * h44 + (16/15) * h59
noncomputable def ph66 (x1 x2 x3 y1 y2 y3 : ℝ) : ℝ := x1*x3^2*y3 - x3*y2*y3^2 - 6*x2*y3^3 - 7/4*x1^3 - 31/6*x1*x2^2 - 19/12*x2^3 + 63/4*x1^2*x3 - 41/3*x1*x2*x3 + 57/4*x2^2*x3 - 101/12*x1*x3^2 - 3/4*x2*x3^2 + 4/3*x3^3 - 21/4*x1*y1^2 - 19/4*x2*y2^2 + 301/12*x3*y2^2 + 63/4*x1*y1*y3 - 199/18*x2*y2*y3 + 167/36*x3*y2*y3 - 1087/36*x1*y3^2 + 247/18*x2*y3^2 + 49/4*x1*y1 + 137/18*x2*y2 - 113/6*x3*y2 + 439/36*x1*y3 - 845/36*x2*y3 + 217/36*x3*y3 - 289/36*x1 - 89/18*x2 + 467/36*x3
theorem mh66 (x1 x2 x3 y1 y2 y3 : ℝ) (h14 : ph14 x1 x2 x3 y1 y2 y3=0) (h18 : ph18 x1 x2 x3 y1 y2 y3=0) (h20 : ph20 x1 x2 x3 y1 y2 y3=0) (h21 : ph21 x1 x2 x3 y1 y2 y3=0) (h47 : ph47 x1 x2 x3 y1 y2 y3=0) (h52 : ph52 x1 x2 x3 y1 y2 y3=0) : ph66 x1 x2 x3 y1 y2 y3=0 := by
  simp only [ph66, ph14, ph18, ph20, ph21, ph47, ph52] at *
  linear_combination (1) * h14 + (-4) * h18 + (-1) * h20 + (1/3) * h21 + (2/3) * h47 + (-10/3) * h52
noncomputable def ph67 (x1 x2 x3 y1 y2 y3 : ℝ) : ℝ := x1^2*x3*y3 - 3/2*x3*y2*y3^2 - 9/2*x2*y3^3 - 37/24*x1^3 - 131/24*x1*x2^2 - 31/24*x2^3 + 107/8*x1^2*x3 - 233/24*x1*x2*x3 + 93/8*x2^2*x3 - 191/24*x1*x3^2 + 1/4*x2*x3^2 + 17/24*x3^3 - 37/8*x1*y1^2 - 31/8*x2*y2^2 + 345/16*x3*y2^2 + 123/8*x1*y1*y3 - 475/48*x2*y2*y3 + 71/24*x3*y2*y3 - 727/24*x1*y3^2 + 329/24*x2*y3^2 + 5/8*x3*y3^2 + 223/24*x1*y1 + 145/16*x2*y2 - 797/48*x3*y2 + 197/12*x1*y3 - 181/8*x2*y3 + 25/8*x3*y3 - 191/24*x1 - 65/24*x2 + 32/3*x3
theorem mh67 (x1 x2 x3 y1 y2 y3 : ℝ) (h16 : ph16 x1 x2 x3 y1 y2 y3=0) (h18 : ph18 x1 x2 x3 y1 y2 y3=0) (h19 : ph19 x1 x2 x3 y1 y2 y3=0) (h21 : ph21 x1 x2 x3 y1 y2 y3=0) (h47 : ph47 x1 x2 x3 y1 y2 y3=0) (h52 : ph52 x1 x2 x3 y1 y2 y3=0) : ph67 x1 x2 x3 y1 y2 y3=0 := by
  simp only [ph67, ph16, ph18, ph19, ph21, ph47, ph52] at *
  linear_combination (1) * h16 + (5/3) * h18 + (3) * h19 + (1) * h21 + (1) * h47 + (-17/6) * h52
noncomputable def ph68 (x1 x2 x3 y1 y2 y3 : ℝ) : ℝ := x2^2*y3^2 + 8/43*x3^2*y3^2 + 236/43*y1*y2*y3^2 - 1/43*y2^2*y3^2 + 84/43*y1*y3^3 - 84/43*y2*y3^3 + 24/43*y3^4 + 68/129*x1^2*y1 + 68/43*y1^3 - 100/129*x2^2*y2 + 196/43*y1*y2^2 - 100/43*y2^3 - 902/387*x1^2*y3 - 637/387*x2^2*y3 + 85/129*x1*x3*y3 + 412/129*x2*x3*y3 - 22/43*x3^2*y3 - 902/129*y1^2*y3 + 174/43*y1*y2*y3 - 835/129*y2^2*y3 + 99/43*y1*y3^2 - 164/43*y2*y3^2 + 2/43*y3^3 + 268/387*x1^2 - 83/43*x1*x2 + 137/387*x2^2 + 349/387*x1*x3 + 323/387*x2*x3 - 110/129*x3^2 + 404/129*y1^2 - 143/43*y1*y2 + 535/129*y2^2 - 304/43*y1*y3 + 205/43*y2*y3 + 98/43*y3^2 + 124/43*y1 - 124/43*y2 - 124/43*y3
theorem mh68 (x1 x2 x3 y1 y2 y3 : ℝ) (h17 : ph17 x1 x2 x3 y1 y2 y3=0) (h40 : ph40 x1 x2 x3 y1 y2 y3=0) (h44 : ph44 x1 x2 x3 y1 y2 y3=0) (h59 : ph59 x1 x2 x3 y1 y2 y3=0) : ph68 x1 x2 x3 y1 y2 y3=0 := by
  simp only [ph68, ph17, ph40, ph44, ph59] at *
  linear_combination (1) * h17 + (8/15) * h40 + (-52/15) * h44 + (16/15) * h59
noncomputable def ph69 (x1 x2 x3 y1 y2 y3 : ℝ) : ℝ := x3*y2^2*y3 + 1/2*x3*y2*y3^2 + 3/2*x2*y3^3 + 11/24*x1^3 + 13/8*x1*x2^2 + 3/8*x2^3 - 33/8*x1^2*x3 + 23/8*x1*x2*x3 - 31/8*x2^2*x3 + 19/8*x1*x3^2 + 1/2*x2*x3^2 - 5/24*x3^3 + 11/8*x1*y1^2 + 9/8*x2*y2^2 - 383/48*x3*y2^2 - 33/8*x1*y1*y3 + 505/144*x2*y2*y3 - 161/72*x3*y2*y3 + 607/72*x1*y3^2 - 245/72*x2*y3^2 - 1/8*x3*y3^2 - 77/24*x1*y1 - 449/144*x2*y2 + 99/16*x3*y2 - 32/9*x1*y3 + 395/72*x2*y3 - 37/72*x3*y3 + 139/72*x1 + 109/72*x2 - 31/9*x3
theorem mh69 (x1 x2 x3 y1 y2 y3 : ℝ) (h18 : ph18 x1 x2 x3 y1 y2 y3=0) (h47 : ph47 x1 x2 x3 y1 y2 y3=0) (h52 : ph52 x1 x2 x3 y1 y2 y3=0) : ph69 x1 x2 x3 y1 y2 y3=0 := by
  simp only [ph69, ph18, ph47, ph52] at *
  linear_combination (1) * h18 + (-1/3) * h47 + (5/6) * h52
noncomputable def ph70 (x1 x2 x3 y1 y2 y3 : ℝ) : ℝ := x1^2*x2 - x1*x2^2 - x1*x3^2 + x2*x3^2 - x1*y1*y3 - x2*y2*y3 + 1/2*x3*y2*y3 - 11/3*x1*y3^2 + 23/6*x2*y3^2 + 2*x1*y1 + 2*x2*y2 - 5/2*x3*y2 + 14/3*x1*y3 - 16/3*x2*y3 - 1/6*x3*y3 - 8/3*x1 + 11/6*x2 + 5/6*x3
theorem mh70 (x1 x2 x3 y1 y2 y3 : ℝ) (h19 : ph19 x1 x2 x3 y1 y2 y3=0) : ph70 x1 x2 x3 y1 y2 y3=0 := by
  simp only [ph70, ph19] at *
  linear_combination (1) * h19
noncomputable def ph71 (x1 x2 x3 y1 y2 y3 : ℝ) : ℝ := x2*x3^2*y3 + x3*y2*y3^2 + 6*x2*y3^3 + 5/4*x1^3 + 23/12*x1*x2^2 + 13/12*x2^3 - 45/4*x1^2*x3 + 125/12*x1*x2*x3 - 39/4*x2^2*x3 + 65/12*x1*x3^2 + x2*x3^2 - 1/12*x3^3 + 15/4*x1*y1^2 + 13/4*x2*y2^2 - 503/24*x3*y2^2 - 45/4*x1*y1*y3 + 337/72*x2*y2*y3 - 113/36*x3*y2*y3 + 727/36*x1*y3^2 - 341/36*x2*y3^2 + 3/4*x3*y3^2 - 35/4*x1*y1 - 233/72*x2*y2 + 305/24*x3*y2 - 49/9*x1*y3 + 503/36*x2*y3 - 109/36*x3*y3 + 91/36*x1 + 169/36*x2 - 65/9*x3
theorem mh71 (x1 x2 x3 y1 y2 y3 : ℝ) (h20 : ph20 x1 x2 x3 y1 y2 y3=0) (h21 : ph21 x1 x2 x3 y1 y2 y3=0) (h47 : ph47 x1 x2 x3 y1 y2 y3=0) (h52 : ph52 x1 x2 x3 y1 y2 y3=0) : ph71 x1 x2 x3 y1 y2 y3=0 := by
  simp only [ph71, ph20, ph21, ph47, ph52] at *
  linear_combination (1) * h20 + (-1/3) * h21 + (-2/3) * h47 + (7/3) * h52

end OMA.SemiMagicCubes.TwistedCubicIdeal103
