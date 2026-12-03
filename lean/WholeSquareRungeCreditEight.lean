import WholeSquareRungeCreditGrid
import WholeSquareRungeUpperEight

/-! The two complete shifted triples that remain when the row and
column containing the eighth-root family's missing cell serve as anchors. -/
namespace OMA.SemiMagicCubes.WholeSquareRunge.Joint
open ResearchClaims WholeSquareEightGapContent WholeSquareRungeUpperEight

/-- Two complete increasing rows with the same integral cube gaps yield
the determinant ceiling at every scale whose cube divides both gaps.
The unmarked anchor root need not be supplied. -/
theorem eight_pair {d Z : ℤ} (P Q : Fin 3 → ℤ) (dp : 0<d) (pp : 0<P 0) (qp : 0<Q 0)
    (pm : StrictMono P) (qm : StrictMono Q) (lt : P 0<Q 0)
    (gaps : ∀ j,Q j^3-Q 0^3=P j^3-P 0^3)
    (dv : ∀ j,d^3∣P j^3-P 0^3) (zp : 0<Z) (wide : Z^3≤512*(P 2^3-P 0^3)) :
    ∃ U V : Data, (∀ j,entry U j=P j) ∧ (∀ j,entry V j=Q j) ∧
      U.d=d ∧ V.d=d ∧ U.B*d^3=P 2^3-P 0^3 ∧
      Z^6*(|slopeDet U V|^3*valueDet U V)<9*512^2*U.B^9*d^12 := by
  obtain ⟨A,ax⟩ := dv 1
  obtain ⟨B,bx⟩ := dv 2
  have a : P 1^3-P 0^3=A*d^3 := ax.trans (mul_comm _ _)
  have b : P 2^3-P 0^3=B*d^3 := bx.trans (mul_comm _ _)
  let p : Column := ⟨_,_,_,_,_,_,pp,pm (by decide : (0:Fin 3)<1),pm (by decide : (1:Fin 3)<2),dp,a,b⟩
  let q : Column := ⟨_,_,_,_,_,_,qp,qm (by decide : (0:Fin 3)<1),qm (by decide : (1:Fin 3)<2),
    dp,(gaps 1).trans a,(gaps 2).trans b⟩
  obtain ⟨U,hu⟩ := data_exists p
  obtain ⟨V,hv⟩ := data_exists q
  have ux : U.x=P 0 := congrArg Column.x hu
  have vx : V.x=Q 0 := congrArg Column.x hv
  have ud : U.d=d := congrArg Column.d hu
  have vd : V.d=d := congrArg Column.d hv
  have ub : U.B=B := congrArg Column.B hu
  have ab : U.A=V.A := (congrArg Column.A hu).trans (congrArg Column.A hv).symm
  have bb : U.B=V.B := ub.trans (congrArg Column.B hv).symm
  have ul : U.x*V.d<V.x*U.d := by rw [ux,vx,ud,vd];exact mul_lt_mul_of_pos_right lt dp
  refine ⟨U,V,?_,?_,ud,vd,ub ▸ b.symm,wide_eight_floor U V ab bb ul ud.le vd.le zp (ub ▸ b ▸ wide)⟩
  · intro j;fin_cases j
    · exact ux
    · exact congrArg Column.y hu
    · exact congrArg Column.z hu
  · intro j;fin_cases j
    · exact vx
    · exact congrArg Column.y hv
    · exact congrArg Column.z hv

/-- Available ordered axes of the Pell family with the missing cell at
the top right. Both raw triple pairs use only the eight marked roots. -/
def eightRow (y : Fin 8 → ℤ) := (![y 0,y 1,y 6] : Fin 3 → ℤ)
def eightNextRow (y : Fin 8 → ℤ) := (![y 2,y 3,y 7] : Fin 3 → ℤ)
def eightColumn (y : Fin 8 → ℤ) := (![y 4,y 0,y 2] : Fin 3 → ℤ)
def eightNextColumn (y : Fin 8 → ℤ) := (![y 5,y 1,y 3] : Fin 3 → ℤ)

def EightCeiling (P Q : Fin 3 → ℤ) (Z : ℤ) := ∀ d : ℤ,0<d →
  (∀ j,d^3∣P j^3-P 0^3) → ∃ U V : Data,(∀ j,entry U j=P j) ∧ (∀ j,entry V j=Q j) ∧
  U.d=d ∧ V.d=d ∧ U.B*d^3=P 2^3-P 0^3 ∧
  Z^6*(|slopeDet U V|^3*valueDet U V)<9*512^2*U.B^9*d^12

theorem eight_axes {y : Fin 8 → ℤ} (hc : Compatible y) (pos : ∀ i,0<y i)
    (h0 : 0<gaps y 0) (hh : gaps y 0<gaps y 1)
    (v0 : 0<gaps y 4) (vv : gaps y 4<gaps y 5)
    (hw : y 7^3≤512*gaps y 1) (vw : y 7^3≤512*gaps y 5) :
    EightCeiling (eightRow y) (eightNextRow y) (y 7) ∧
    EightCeiling (eightColumn y) (eightNextColumn y) (y 7) := by
  obtain ⟨eq,h,v⟩ := hc
  change 0<y 1^3-y 0^3 at h0
  change y 1^3-y 0^3<y 6^3-y 0^3 at hh
  change 0<y 0^3-y 4^3 at v0
  change y 0^3-y 4^3<y 2^3-y 4^3 at vv
  let mono := Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)
  have mr : StrictMono (eightRow y) := by
    rw [Fin.strictMono_iff_lt_succ];intro i;fin_cases i <;> apply mono.lt_iff_lt.mp <;>
      dsimp [eightRow] <;> linarith
  have nr : StrictMono (eightNextRow y) := by
    rw [Fin.strictMono_iff_lt_succ];intro i;fin_cases i <;> apply mono.lt_iff_lt.mp <;>
      dsimp [eightNextRow] <;> linarith
  have mc : StrictMono (eightColumn y) := by
    rw [Fin.strictMono_iff_lt_succ];intro i;fin_cases i <;> apply mono.lt_iff_lt.mp <;>
      dsimp [eightColumn] <;> linarith
  have nc : StrictMono (eightNextColumn y) := by
    rw [Fin.strictMono_iff_lt_succ];intro i;fin_cases i <;> apply mono.lt_iff_lt.mp <;>
      dsimp [eightNextColumn] <;> linarith
  constructor
  · intro d dp dv
    apply eight_pair (eightRow y) (eightNextRow y) dp (pos 0) (pos 2) mr nr
      (mono.lt_iff_lt.mp (by change y 0^3<y 2^3;linarith)) _ dv (pos 7) hw
    intro j;fin_cases j <;> dsimp [eightRow,eightNextRow] <;> linarith
  · intro d dp dv
    apply eight_pair (eightColumn y) (eightNextColumn y) dp (pos 4) (pos 5) mc nc
      (mono.lt_iff_lt.mp (by change y 4^3<y 5^3;linarith)) _ dv (pos 7) vw
    intro j;fin_cases j <;> dsimp [eightColumn,eightNextColumn] <;> linarith

/-- The missing cell is central. Both outer gaps are exact fixed multiples
of L cubed and 12L is the marked maximum. -/
theorem interior_eight {L h k l m : ℤ} (lp : 0<L)
    (lh : L<h) (hh : h<9*L) (lk : 10*L<k) (hk : k<12*L)
    (ll : L < l) (hl : l < 10*L) (lm : 9*L < m) (hm : m < 12*L)
    (hor : k^3-h^3=999*L^3) (ver : m^3-l^3=728*L^3) :
    EightCeiling ![L,l,10*L] ![9*L,m,12*L] (12*L) ∧
    EightCeiling ![L,h,9*L] ![10*L,k,12*L] (12*L) := by
  have increasing (x y z : ℤ) (xy : x<y) (yz : y<z) : StrictMono (![x,y,z] : Fin 3 → ℤ) := by
    rw [Fin.strictMono_iff_lt_succ];intro i;fin_cases i
    · exact xy
    · exact yz
  constructor
  · intro d dp dv
    apply eight_pair ![L,l,10*L] ![9*L,m,12*L] dp lp (by dsimp;omega)
      (increasing _ _ _ ll hl) (increasing _ _ _ lm hm) (by dsimp;omega) _ dv
      (by omega) (by dsimp;nlinarith only [pow_pos lp 3])
    intro j;fin_cases j <;> dsimp <;> nlinarith only [ver]
  · intro d dp dv
    apply eight_pair ![L,h,9*L] ![10*L,k,12*L] dp lp (by dsimp;omega)
      (increasing _ _ _ lh hh) (increasing _ _ _ lk hk) (by dsimp;omega) _ dv
      (by omega) (by dsimp;nlinarith only [pow_pos lp 3])
    intro j;fin_cases j <;> dsimp <;> nlinarith only [hor]

#print axioms interior_eight
#print axioms eight_pair
#print axioms eight_axes
end OMA.SemiMagicCubes.WholeSquareRunge.Joint
