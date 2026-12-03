import Scale133GenusTwoGlobalUnitCoverData

/-! Integer change of coordinates from the cubic covering conic to the
Veronese conic. The binary quartic has eight-digit coefficients. -/
namespace OMA.SemiMagicCubes.Scale133Global.UnitQuartic
open CubicUnitData UnitCover
noncomputable section

def col : Fin 3 → Triple := ![⟨46488534380723129021047820100263717,-3233625631236824983053286913703,-2094896206506331638534209371412⟩,
  ⟨-13573279502636490626972615125040873,-10060752621896326274926227860101,6049094186409927381838131005036⟩,
  ⟨22616523909605902539379890573107334,-20092279691461090833515236305722,9955492290248162253104622264576⟩]
def part (i j : Fin 3) : Triple := mul small (mul (col i) (col j))

def six (f : Triple → ℤ) : Fin 6 → ℤ :=
  ![f (part 0 0),2*f (part 0 1),2*f (part 0 2),f (part 1 1),2*f (part 1 2),f (part 2 2)]

def factor : ℤ := 257385474609169424894302236203915270924446401471956290950128736949002708
def obstacle : ℤ := -68342816581085953712743811448975639263644838783200528257878600106502318313943847140643110816042954374231674970895017643653526917936096660444717806848
def crossTerm : ℤ := 1147*six Triple.y 2

def columns : Matrix (Fin 3) (Fin 3) ℤ :=
  !![(col 0).x,(col 1).x,(col 2).x;
    (col 0).y,(col 1).y,(col 2).y;
    (col 0).z,(col 1).z,(col 2).z]

theorem determinant : columns.det=-933392499669696502899462542431747337679869532465414403999074822844548370222130432444536758167424 := by
  rw [Matrix.det_fin_three]
  decide +kernel

theorem constants_ne : columns.det≠0 ∧ factor≠0 ∧ obstacle≠0 := by
  rw [determinant]; decide +kernel

theorem conic_digits : ∀ i : Fin 6, six Triple.z i-4*six Triple.y i=
    ![0,0,-obstacle,obstacle,0,0] i := by decide +kernel

theorem cover_digits : ∀ i : Fin 6, 1147*six Triple.y i=
    ![factor^2*1517481,factor^2*49506814,crossTerm,factor^2*81596433-crossTerm,
      factor^2*1720500,factor^2*40805672] i := by decide +kernel

def form {R : Type} [CommRing R] (f : Fin 6 → ℤ) (a b c : R) : R :=
  (f 0:R)*a^2+(f 1:R)*a*b+(f 2:R)*a*c+(f 3:R)*b^2+(f 4:R)*b*c+(f 5:R)*c^2

def quart {R : Type} [CommRing R] (t : R) : R :=
  1517481*t^4+49506814*t^3+81596433*t^2+1720500*t+40805672

def tern {R : Type} [CommRing R] (a b c : R) : R :=
  1517481*a^2+49506814*a*b+81596433*b^2+1720500*b*c+40805672*c^2

theorem conic_frame {R : Type} [CommRing R] (a b c : R) :
    form (six Triple.z) a b c-4*form (six Triple.y) a b c=(obstacle:R)*(b^2-a*c) := by
  have E := funext conic_digits
  have e := congrArg (fun f => form f a b c) E
  change form (fun i => six Triple.z i-4*six Triple.y i) a b c=form ![0,0,-obstacle,obstacle,0,0] a b c at e
  dsimp only [form] at e
  norm_num only [Matrix.cons_val,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,Matrix.head_cons] at e
  push_cast at e
  dsimp only [form]
  linear_combination e

theorem cover_frame {R : Type} [CommRing R] (a b c : R) :
    1147*form (six Triple.y) a b c=(factor:R)^2*tern a b c+(crossTerm:R)*(a*c-b^2) := by
  have E := funext cover_digits
  have e := congrArg (fun f => form f a b c) E
  dsimp only [form] at e
  norm_num only [Matrix.cons_val,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,Matrix.head_cons] at e
  push_cast at e
  dsimp only [form,tern]
  linear_combination e

#print axioms col
#print axioms part
#print axioms six
#print axioms factor
#print axioms obstacle
#print axioms crossTerm
#print axioms columns
#print axioms determinant
#print axioms constants_ne
#print axioms conic_digits
#print axioms cover_digits
#print axioms form
#print axioms quart
#print axioms tern
#print axioms conic_frame
#print axioms cover_frame

end
end OMA.SemiMagicCubes.Scale133Global.UnitQuartic
