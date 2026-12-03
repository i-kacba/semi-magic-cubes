import WholeSquarePrymCharacters
import WholeSquarePrymSplitting

/-! The integral norm glue on Kummer cocycles. Groups model geometric points.
A commuting action models each Galois element separately. -/
namespace OMA.SemiMagicCubes.WholeSquareSelmerGlue

section Norm
variable {J B : Type*} [AddCommGroup J] [AddCommGroup B]
variable (nrm : J →+ B) (incl : B →+ J)

theorem division_lift (deg : ∀ b, nrm (incl b)=3 • b)
    {x : J} {b : B} (division : 3 • b=nrm x) :
    nrm (x-incl b)=0 ∧ 3 • (x-incl b)=3 • x-incl (nrm x) := by
  constructor
  · rw [map_sub,deg,division,sub_self]
  · rw [nsmul_sub,←map_nsmul,division]

theorem cocycle_glue (sJ : J →+ J) (sB : B →+ B)
    (comm : ∀ b, sJ (incl b)=incl (sB b))
    {x : J} (fixed : sJ x=x) (b : B) :
    sJ (x-incl b)-(x-incl b)= -incl (sB b-b) := by
  rw [map_sub,comm,fixed,map_sub]
  abel

theorem marked_anchor {p anchor : J} {v : J}
    (pmark : 3 • p-incl (nrm p)=v) (ram : 3 • anchor=incl (nrm anchor)) :
    3 • (4 • p-anchor)-incl (nrm (4 • p-anchor))=4 • v := by
  simp only [map_sub,map_nsmul,nsmul_sub,←pmark]
  rw [←ram]
  abel

theorem level_four (s : J →+ J) {p : J} (fixed : s p=p) {a : J}
    (division : 3 • a=4 • p) :
    3 • (a-p)=p ∧ s (a-p)-(a-p)=s a-a := by
  constructor
  · rw [nsmul_sub,division]; abel
  · rw [map_sub,fixed]; abel

/-- Division points for the canonical base and relative marks have literally
matching cocycles for every action element fixing the rational data. -/
theorem canonical_cocycles (sJ : J →+ J) (sB : B →+ B)
    (comm : ∀ b, sJ (incl b)=incl (sB b)) {x t : J} {u b : B}
    (fx : sJ x=x) (ft : sJ t=t) (fu : sB u=u) (div : 3 • b=u)
    (mark : 3 • x-incl u=4 • t) :
    3 • (x-incl b-t)=t ∧ 3 • (u-b)=2 • u ∧
    sJ (x-incl b-t)-(x-incl b-t)=incl (sB (u-b)-(u-b)) := by
  constructor
  · rw [nsmul_sub,nsmul_sub,←map_nsmul,div,mark]; abel
  constructor
  · rw [nsmul_sub,div]; abel
  · simp only [map_sub,fx,comm,ft,fu]; abel

theorem next_level {x u v : J} (rel : v+u=3 • x) (s : J →+ J)
    {a b c : J} (lift : a+b=3 • c) :
    s a-a+(s b-b)=3 • (s c-c) ∧ v=3 • x-u := by
  constructor
  · rw [nsmul_sub,←map_nsmul,←lift,map_add]; abel
  · exact eq_sub_of_add_eq rel

end Norm

/-- Pair characters are ordered 01, 02, 12, followed by the triple.
A plus projection retains just its own elliptic source. The minus projection
retains the other two elliptics and the genus-two source. -/
theorem source_characters : ∀ (i : Fin 3) (j : Fin 4),
    let flip := (![ (0,0,1),(0,1,0),(1,0,0) ] : Fin 3 → WholeSquarePrymSplitting.QG) i
    let h := WholeSquarePrymSplitting.char j flip
    1+h=(if j=i.castSucc then 2 else 0) ∧
    1-h=(if j=i.castSucc then 0 else 2) := by decide +kernel

/-- An orbit of degree one, two or four can always be scaled to degree four. -/
theorem branch_orbit (f : ℕ) (h : f ∣ 4) : (4/f)*f=4 := Nat.div_mul_cancel h

/-- Minimal anti-invariant lift in the quadratic twist of a cubic Prym.
The three labels are the points of the degree-three fiber. -/
theorem cubic_twist {J : Type*} [AddCommGroup J] (s c : J →+ J) (p : J)
    (cube : ∀ a, s (s (s a))=a) (fixp : c p=p)
    (conj : ∀ a, c (s a)=s (s (c a))) :
    let a := s p - s (s p)
    let t := 2 • p-s p-s (s p)
    c a= -a ∧ s a-s (s a)= -t ∧ s t-s (s t)=3 • a := by
  dsimp only
  simp only [map_sub,map_nsmul,conj,fixp,cube]
  exact ⟨by abel,by abel,by abel⟩

theorem second_isogeny_gate {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (h : B →+ A) (deg : ∀ a, h (f a)=3 • a) (b : B) :
    (∃ a, 3 • a=h b) ↔ ∃ a t, h t=0 ∧ b=f a+t := by
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨a,b-f a,by rw [map_sub,deg,ha,sub_self],by abel⟩
  · rintro ⟨a,t,ht,rfl⟩
    exact ⟨a,by rw [map_add,deg,ht,add_zero]⟩

/-- Restriction/corestriction reflects divisibility at every level coprime to
an extension degree. This applies both to the center cubic and the CM quadratic. -/
theorem reflect_division {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (r : A →+ B) (c : B →+ A) {d : ℤ} (tr : ∀ x, c (r x)=d • x)
    {m u v : ℤ} (bez : u*m+v*d=1) {x : A} {b : B} (lift : m • b=r x) :
    ∃ a : A, m • a=x := by
  refine ⟨u • x+v • c b,?_⟩
  have t := congrArg c lift
  rw [map_zsmul,tr] at t
  calc
    m • (u • x+v • c b) = u • (m • x)+v • (m • c b) := by
      rw [zsmul_add]; congr 1 <;> simp only [←mul_smul,mul_comm m]
    _ = (u*m+v*d) • x := by rw [t,add_smul,mul_smul,mul_smul]
    _ = x := by rw [bez,one_smul]

theorem cm_reflect_three {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (r : A →+ B) (c : B →+ A) (tr : ∀ x, c (r x)=(2:ℤ) • x)
    {x : A} {b : B} (lift : (3:ℤ) • b=r x) : ∃ a : A, (3:ℤ) • a=x :=
  reflect_division r c tr (u:=1) (v:=-1) (by norm_num) lift

#print axioms cm_reflect_three
#print axioms division_lift
#print axioms cocycle_glue
#print axioms marked_anchor
#print axioms level_four
#print axioms canonical_cocycles
#print axioms next_level
#print axioms source_characters
#print axioms branch_orbit
#print axioms cubic_twist
#print axioms second_isogeny_gate
#print axioms reflect_division
end OMA.SemiMagicCubes.WholeSquareSelmerGlue
