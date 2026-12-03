import WholeSquareCommonTwistIncidence

/-! From four signed fibre counts to a standard Mordell–Lang coset cover. -/
namespace OMA.SemiMagicCubes.WholeSquareCommonTwistLang

open WholeSquareCommonTwistCM WholeSquareCommonTwistIncidence
open WholeSquareMatchedAxisBridge

variable {F G : Type*} [AddCommGroup F] [Fintype F] [AddCommGroup G]

/-- Three possible restrictions of an edge divisor to the maximal kernel
fibre. A zero or unrelated coset can be included in the whole case with z=0. -/
def contribution (rho : G →+ G) (S : G) (raw z : ℤ) : Prop :=
  raw=Fintype.card F*z ∨ (z=0 ∧ ∃ (b : F →+ G) (u v : G),
    raw=(count b u:ℤ)-count b v ∧ (u-v=S ∨ u-v= -S) ∧
    (∀ x∈imageSet b, rho x∈imageSet b) ∧ ∃ x∈imageSet b, x≠0)

theorem project_four (rho : G →+ G) (S : G) (period : ∀ x, rho (rho (rho x))=x)
    (fixed : ∀ x, rho x=x → x=0 ∨ x=S ∨ x= -S) (raw z : Fin 4 → ℤ)
    (constraints : ∀ i, contribution (F:=F) rho S (raw i) (z i))
    (identity : ∑ i, raw i=0) : ∑ i, z i=0 := by
  by_cases h : ∀ i, z i=0
  · simp [h]
  push Not at h
  obtain ⟨i,hi⟩ := h
  let M := (Fintype.card F:ℤ)
  let err j := raw j-M*z j
  have pos : 0<M := by dsimp [M]; exact_mod_cast Fintype.card_pos
  apply balance_of_fibre pos z err
  · intro j
    rcases constraints j with eq|⟨zero,b,u,v,eq,uv,stab,nz⟩
    · simp [err,M,eq,pos.le]
    · simpa only [err,zero,mul_zero,sub_zero,eq] using signed_quarter b rho S u v period fixed stab nz uv
  · refine ⟨i,?_⟩
    rcases constraints i with eq|⟨zero,_⟩
    · simp [err,M,eq]
    · exact (hi zero).elim
  · simpa [err] using identity

def rectVector (r c hr hc : Fin 3 → Bool) (i k j l x : Fin 3) : Fin 4 → ℤ :=
  ![term (r i) (hr i) j l x, -term (r k) (hr k) j l x,
    -term (c j) (hc j) i k x, term (c l) (hc l) i k x]

theorem no_physical_fibre (rho : G →+ G) (S : G) (period : ∀ x, rho (rho (rho x))=x)
    (fixed : ∀ x, rho x=x → x=0 ∨ x=S ∨ x= -S) {a b c d : ℚ}
    (ord : WholeSquareRectangleTorus.Ordered (a^3) (b^3) (c^3) (d^3))
    (det : WholeSquareRectangleTorus.determinant (a^3) (b^3) (c^3) (d^3))
    (T : ℚ) (hi : 1≤2*T) (r s hr hs : Fin 3 → Bool)
    (move : (∃ i,r i=true) ∨ ∃ j,s j=true)
    (rows : ∀ i, r i=true → profileRead (a^3) (b^3) (c^3) (d^3) i=if hr i then T else 1-T)
    (cols : ∀ i, s i=true → profileRead (a^3) (c^3) (b^3) (d^3) i=if hs i then T else 1-T)
    (orders : ∀ i k j l, i≠k → j≠l → ∀ x, ∃ raw : Fin 4 → ℤ,
      (∀ m, contribution (F:=F) rho S (raw m) (rectVector r s hr hs i k j l x m)) ∧ ∑ m, raw m=0) :
    False := by
  have rect : rectangleEdges r s hr hs := by
    intro i k j l ik jl x
    obtain ⟨raw,e,tot⟩ := orders i k j l ik jl x
    have eq := project_four rho S period fixed raw _ e tot
    rw [Fin.sum_univ_four] at eq
    change term (r i) (hr i) j l x + -term (r k) (hr k) j l x +
      -term (s j) (hs j) i k x + term (s l) (hs l) i k x=0 at eq
    omega
  obtain ⟨offR,offS⟩ := zero_direction ord det T hi r s hr hs rows cols rect
  rcases move with ⟨i,on⟩|⟨i,on⟩ <;> simp_all

variable {A : Type*} [AddCommGroup A]

def translate (p : A) (H : AddSubgroup A) : Set A := {x | x-p ∈ H}

/-- Only the finite coset cover part of Mordell–Lang for one closed X and a
finitely generated Γ is used. The predicate 'abelian' selects the groups of
geometric points of abelian subvarieties of the ambient abelian variety. -/
def langCover (X : Set A) (Γ : AddSubgroup A) (abelian : AddSubgroup A → Prop) : Prop :=
  ∃ boxes : Set (A × AddSubgroup A), boxes.Finite ∧
    (∀ b∈boxes, abelian b.2 ∧ translate b.1 b.2 ⊆ X) ∧
    X ∩ (Γ:Set A) ⊆ ⋃ b∈boxes, translate b.1 b.2

theorem finite_from_lang {X P : Set A} {Γ : AddSubgroup A} {abelian : AddSubgroup A → Prop}
    (ML : langCover X Γ abelian) (physical : P ⊆ X ∩ (Γ:Set A))
    (directions : ∀ p∈P, ∀ H, abelian H → translate p H ⊆ X → H=⊥) : P.Finite := by
  obtain ⟨boxes,fb,alg,cover⟩ := ML
  apply (fb.image Prod.fst).subset
  intro p hp
  obtain ⟨b,hb,hp'⟩ := Set.mem_iUnion₂.mp (cover (physical hp))
  have sub : translate p b.2 ⊆ X := by
    intro x hx
    apply (alg b hb).2
    change x-b.1∈b.2
    rw [show x-b.1=(x-p)+(p-b.1) by abel]
    exact b.2.add_mem hx hp'
  have bot := directions p hp b.2 (alg b hb).1 sub
  have h : p-b.1∈b.2 := hp'
  rw [bot,AddSubgroup.mem_bot] at h
  exact ⟨b,hb,(sub_eq_zero.mp h).symm⟩

/-- Elliptic-line input for a positive-dimensional abelian coset. The finite
group is its maximal kernel and the signed raw values are integrals on one
flex fibre. There is no stationary-read or finiteness alternative here. -/
structure LineFibre (G : Type*) [AddCommGroup G] (p : Fin 4 → ℚ) where
  kernel : AddSubgroup G
  finite : Fintype kernel
  rho : G →+ G
  flex : G
  period : ∀ x, rho (rho (rho x))=x
  fixed : ∀ x, rho x=x → x=0 ∨ x=flex ∨ x= -flex
  T : ℚ
  high : 1≤2*T
  r : Fin 3 → Bool
  s : Fin 3 → Bool
  hr : Fin 3 → Bool
  hs : Fin 3 → Bool
  move : (∃ i,r i=true) ∨ ∃ j,s j=true
  rows : ∀ i,r i=true → profileRead (p 0^3) (p 1^3) (p 2^3) (p 3^3) i=if hr i then T else 1-T
  cols : ∀ i,s i=true → profileRead (p 0^3) (p 2^3) (p 1^3) (p 3^3) i=if hs i then T else 1-T
  orders : letI := finite
           ∀ i k j l, i≠k → j≠l → ∀ x, ∃ raw : Fin 4 → ℤ,
             (∀ m, contribution (F:=kernel) rho flex (raw m) (rectVector r s hr hs i k j l x m))
             ∧ ∑ m, raw m=0

theorem finite_marked_profiles (G : Type*) [AddCommGroup G]
    (P : Set (Fin 4 → ℚ)) (lift : (Fin 4 → ℚ) → A)
    (injective : Set.InjOn lift P)
    (ordered : ∀ p∈P, WholeSquareRectangleTorus.Ordered (p 0^3) (p 1^3) (p 2^3) (p 3^3))
    (det : ∀ p∈P, WholeSquareRectangleTorus.determinant (p 0^3) (p 1^3) (p 2^3) (p 3^3))
    {X : Set A} {Γ : AddSubgroup A} {abelian : AddSubgroup A → Prop}
    (ML : langCover X Γ abelian) (physical : lift '' P ⊆ X ∩ (Γ:Set A))
    (geometry : ∀ p∈P, ∀ H, abelian H → translate (lift p) H ⊆ X → H≠⊥ → Nonempty (LineFibre G p)) :
    P.Finite := by
  apply Set.Finite.of_injOn (ht:=finite_from_lang ML physical ?_) (Set.mapsTo_image lift P) injective
  rintro _ ⟨p,hp,rfl⟩ H alg sub
  by_contra ne
  obtain ⟨D⟩ := geometry p hp H alg sub ne
  let _ := D.finite
  exact no_physical_fibre (F:=D.kernel) D.rho D.flex D.period D.fixed (ordered p hp) (det p hp)
    D.T D.high D.r D.s D.hr D.hs D.move D.rows D.cols D.orders

#print axioms finite_marked_profiles
#print axioms project_four
#print axioms no_physical_fibre
#print axioms finite_from_lang
end OMA.SemiMagicCubes.WholeSquareCommonTwistLang
