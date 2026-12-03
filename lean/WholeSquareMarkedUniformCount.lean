import ResearchClaims

/-! Explicit counting transfer for a rational grid in the scale of a marked line. -/
namespace OMA.SemiMagicCubes.WholeSquareMarkedUniformCount
open ResearchClaims
abbrev I := Fin 3
def Sextic (h k : ℚ) := {w : ℚ × ℚ // w.2^2=w.1^6+(4*k-2*h)*w.1^3+h^2}

theorem chart {t u h k : ℚ} (eq : t*(t+h)=u^3*(t+k)) :
    (2*t+h-u^3)^2=u^6+(4*k-2*h)*u^3+h^2 := by linear_combination 4*eq

/-- Two cubic factors x³-r and x³-s give discriminants -27r²,
-27s² and resultant squared (r-s)^6. -/
theorem sextic_discriminant {F : Type*} [CommRing F] (h k r s : F)
    (rs : r*s=h^2) (sum : r+s=2*h-4*k) :
    (-27*r^2)*(-27*s^2)*(r-s)^6=2^12*3^6*h^4*(k*(k-h))^3 := by
  have sq : (r-s)^2=16*k*(k-h) := by
    calc
      _ = (r+s)^2-4*(r*s) := by ring
      _ = _ := by rw [rs,sum]; ring
  calc
    _ = 27^2*(r*s)^2*((r-s)^2)^3 := by ring
    _ = _ := by rw [rs,sq]; ring

def Table (a : I → ℚ) (π : Equiv.Perm I) :=
  {g : Grid ℚ // SortedRootGrid g ∧ ∀ j,g (π 0) j=a j}

theorem same_gap {a : I → ℚ} {π : Equiv.Perm I} (g : Table a π) (i j : I) :
    (g.val i j)^3=(g.val i 0)^3+((a j)^3-(a 0)^3) := by
  have h := g.property.1.2.2.2.2 i j
  have k := g.property.1.2.2.2.2 (π 0) j
  rw [g.property.2 j,g.property.2 0] at k
  linarith

def encodeRow {a : I → ℚ} {π : Equiv.Perm I} (g : Table a π) (i : I) :
    Sextic (a 1^3-a 0^3) (a 2^3-a 0^3) := by
  let t := g.val i 0^3
  let u := g.val i 0*g.val i 1/g.val i 2
  refine ⟨(u,2*t+(a 1^3-a 0^3)-u^3),chart ?_⟩
  have nz := (g.property.1.2.1 i 2).ne'
  change (g.val i 0)^3*((g.val i 0)^3+_) = u^3*((g.val i 0)^3+_)
  rw [←same_gap g i 1,←same_gap g i 2]
  dsimp [u]
  field_simp

theorem recoverStart {a : I → ℚ} {π : Equiv.Perm I} (g : Table a π) (i : I) :
    ((encodeRow g i).val.2-(a 1^3-a 0^3)+(encodeRow g i).val.1^3)/2=g.val i 0^3 := by
  dsimp [encodeRow]
  ring

def pair {a : I → ℚ} {π : Equiv.Perm I} (g : Table a π) :=
  (encodeRow g (π 1),encodeRow g (π 2))

theorem pair_injective (a : I → ℚ) (π : Equiv.Perm I) : Function.Injective (@pair a π) := by
  intro g h e
  have eq (i : I) (hit : encodeRow g i=encodeRow h i) : g.val i 0^3=h.val i 0^3 := by
    rw [←recoverStart g i,←recoverStart h i,hit]
  have starts (i : I) : g.val (π i) 0^3=h.val (π i) 0^3 := by
    fin_cases i
    · exact congrArg (fun x : ℚ => x^3) ((g.property.2 0).trans (h.property.2 0).symm)
    · exact eq _ (congrArg Prod.fst e)
    · exact eq _ (congrArg Prod.snd e)
  apply Subtype.ext
  funext i j
  apply (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).injective
  obtain ⟨l,rfl⟩ := π.surjective i
  change g.val (π l) j^3=h.val (π l) j^3
  rw [same_gap g,same_gap h,starts]

theorem model_count (a : I → ℚ) (π : Equiv.Perm I)
    [Finite (Sextic (a 1^3-a 0^3) (a 2^3-a 0^3))] :
    Nat.card (Table a π) ≤ (Nat.card (Sextic (a 1^3-a 0^3) (a 2^3-a 0^3)))^2 := by
  simpa only [Nat.card_prod,pow_two] using Nat.card_le_card_of_injective _ (pair_injective a π)

/-- Squaring YYZ 1.7(2) at g=2, d=1 clears the two half exponents. -/
def countConstant : ℕ := 10^26*2^66*6^27*(2^12*3^6)^13

theorem polar_count {X h k : ℕ} (hh : h≤k) (hk : k≤X^3) :
    10^26*2^66*6^27*(2^12*3^6*h^4*(k*(k-h))^3)^13 ≤ countConstant*X^390 := by
  have e : 2^12*3^6*h^4*(k*(k-h))^3 ≤ 2^12*3^6*(X^3)^4*((X^3)*(X^3))^3 := by
    gcongr
    · exact hh.trans hk
    · exact (Nat.sub_le _ _).trans hk
  unfold countConstant
  calc
    _ ≤ 10^26*2^66*6^27*(2^12*3^6*(X^3)^4*((X^3)*(X^3))^3)^13 := by gcongr
    _ = _ := by ring

#print axioms chart
#print axioms sextic_discriminant
#print axioms same_gap
#print axioms encodeRow
#print axioms recoverStart
#print axioms pair_injective
#print axioms model_count
#print axioms polar_count
end OMA.SemiMagicCubes.WholeSquareMarkedUniformCount
