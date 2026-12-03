import TwistedCubicIdeal103Factor01

namespace OMA.SemiMagicCubes.TwistedCubicIdeal103
open TwistedCubicProp3

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem factorStep1 (x1 x2 x3 y1 y2 y3 : ℝ) (h93 : ph93 x1 x2 x3 y1 y2 y3=0) (h75 : ph75 x1 x2 x3 y1 y2 y3=0) (h76 : ph76 x1 x2 x3 y1 y2 y3=0) (h80 : ph80 x1 x2 x3 y1 y2 y3=0) (h79 : ph79 x1 x2 x3 y1 y2 y3=0) (h81 : ph81 x1 x2 x3 y1 y2 y3=0) (h96 : ph96 x1 x2 x3 y1 y2 y3=0) (h89 : ph89 x1 x2 x3 y1 y2 y3=0) (h97 : ph97 x1 x2 x3 y1 y2 y3=0) (h86 : ph86 x1 x2 x3 y1 y2 y3=0) (h99 : ph99 x1 x2 x3 y1 y2 y3=0) (h64 : ph64 x1 x2 x3 y1 y2 y3=0) (h65 : ph65 x1 x2 x3 y1 y2 y3=0) (h68 : ph68 x1 x2 x3 y1 y2 y3=0) (h84 : ph84 x1 x2 x3 y1 y2 y3=0) (h101 : ph101 x1 x2 x3 y1 y2 y3=0) (h87 : ph87 x1 x2 x3 y1 y2 y3=0) (h70 : ph70 x1 x2 x3 y1 y2 y3=0) (h62 : ph62 x1 x2 x3 y1 y2 y3=0) (h61 : ph61 x1 x2 x3 y1 y2 y3=0) (h63 : ph63 x1 x2 x3 y1 y2 y3=0) (h10 : ph10 x1 x2 x3 y1 y2 y3=0) (h60 : ph60 x1 x2 x3 y1 y2 y3=0) (h8 : ph8 x1 x2 x3 y1 y2 y3=0) (h6 : ph6 x1 x2 x3 y1 y2 y3=0) : (x1^2 - 2*x1*x3 + x3^2 + y1^2 - 2*y1*y3 + y3^2)*((x1-(x2))^2+(y1-(y2))^2)=(4*y1^4 + 62/43*x3^2*y3^2 - 106/43*y1*y2*y3^2 - 298/43*y2^2*y3^2 - 123/43*y1*y3^3 + 123/43*y2*y3^3 + 186/43*y3^4 + 29/172*x1^2*y1 + 87/172*y1^3 + 13/172*x2^2*y2 + 1003/43*y1*y2^2 + 39/172*y2^3 - 646/129*x1^2*y3 + 508/129*x2^2*y3 - 343/43*x1*x3*y3 + 190/43*x2*x3*y3 + 89/86*x3^2*y3 - 646/43*y1^2*y3 + 1751/86*y1*y2*y3 - 197/43*y2^2*y3 + 309/86*y1*y3^2 - 779/86*y2*y3^2 - 227/86*y3^3 + 367/258*x1^2 + 206/43*x1*x2 - 145/258*x2^2 - 2299/516*x1*x3 + 127/516*x2*x3 - 62/43*x3^2 + 26/43*y1^2 - 131/86*y1*y2 + 454/43*y2^2 - 2501/172*y1*y3 - 697/172*y2*y3 - 29/86*y3^2 + 273/43*y1 - 273/43*y2 - 273/43*y3) := by
  simp only [ph93, ph75, ph76, ph80, ph79, ph81, ph96, ph89, ph97, ph86, ph99, ph64, ph65, ph68, ph84, ph101, ph87, ph70, ph62, ph61, ph63, ph10, ph60, ph8, ph6] at *
  linear_combination (1) * h93 + (-1) * h75 + (-2) * h76 + (2) * h80 + (-1) * h79 + (-1) * h81 + (2) * h96 + (2) * h89 + (1) * h97 + (-2) * h86 + (-1) * h99 + (-2/3) * h64 + (-41/9) * h65 + (29/9) * h68 + (116/9) * h84 + (-100/9) * h101 + (-2) * h87 + (-2*x1 - x2 + 4*x3) * h70 + (1/2*y1 + 4/3*y3 - 49/6) * h62 + (-y1 + 1/4*y2 + 1/4*y3 + 47/12) * h61 + (-2*y1 + 2*y2 + 3*y3 + 2) * h63 + (-4/3*y1 - 3/2*y2 + 47/18*y3 - 109/18) * h10 + (-2*x1*y1 + x2*y1 - x2*y3 + 4/3*x3*y3 + 4*x1 - x2 + 7/3*x3) * h60 + (-2*x1*y1 + x3*y1 + 7/3*x1*y3 - 17/3*x1 - 5/3*x3) * h8 + (-2*x1*y1 + x1*y2 - 3/2*x3*y2 - x1*y3 + 19/6*x3*y3 + x1 + 5*x2 - 59/6*x3) * h6

end OMA.SemiMagicCubes.TwistedCubicIdeal103
