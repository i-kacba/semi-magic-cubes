import ExclusiveDiagonalSieve

/-! A complete finite test for one bounded exclusive cube factor. The other
two factors need no a priori height bound. -/

namespace OMA.SemiMagicCubes.ThirdRowOnePart

inductive Operation where
  | add | leftSub | rightSub

def Operation.eval : Operation → ℕ → ℕ → ℕ
  | .add, a, b => a+b
  | .leftSub, a, b => a-b
  | .rightSub, a, b => b-a

/-- All indices of positive roots greater than one and equal to one modulo six. -/
def roots (limit : ℕ) := (List.range ((limit-1)/6)).map (fun i => 6*(i+1)+1)

theorem mem_roots {x n : ℕ} (lo : 1<x) (res : x%6=1) (hi : x≤n) : x ∈ roots n := by
  apply List.mem_map.mpr
  refine ⟨x/6-1,List.mem_range.mpr (by omega),by omega⟩

private theorem cube31 (z : ℕ) : (1753317655:ℕ).testBit (z^3%31) = true := by
  have t : ∀ k : Fin 31, (1753317655:ℕ).testBit (k.val^3%31) = true := by decide +kernel
  rw [Nat.pow_mod z 3 31]
  exact t ⟨z%31, Nat.mod_lt _ (by decide)⟩

private theorem cube37 (z : ℕ) : (71613566275:ℕ).testBit (z^3%37) = true := by
  have t : ∀ k : Fin 37, (71613566275:ℕ).testBit (k.val^3%37) = true := by decide +kernel
  rw [Nat.pow_mod z 3 37]
  exact t ⟨z%37, Nat.mod_lt _ (by decide)⟩

private theorem cube43 (z : ℕ) : (7185620863255:ℕ).testBit (z^3%43) = true := by
  have t : ∀ k : Fin 43, (7185620863255:ℕ).testBit (k.val^3%43) = true := by decide +kernel
  rw [Nat.pow_mod z 3 43]
  exact t ⟨z%43, Nat.mod_lt _ (by decide)⟩

/-- When the first root is fixed, enumerate one other root and recover the third
by exact division and integer cube root. -/
def sweep (op : Operation) (u d e cap : ℕ) : Bool :=
  (roots (Nat.nthRoot 3 (cap/d))).all fun y =>
    let v := d*y^3
    let f := op.eval u v
    !(f % e == 0 && f > e &&
      (1753317655:ℕ).testBit ((f/e)%31) && (71613566275:ℕ).testBit ((f/e)%37) &&
      (7185620863255:ℕ).testBit ((f/e)%43) && u.gcd v == 1 &&
      (let z := Nat.nthRoot 3 (f/e)
       z%6 == 1 && e*z^3 == f))

theorem sweep_blocks {op : Operation} {u d e cap y z : ℕ}
    (checked : sweep op u d e cap = true) (hd : 0<d) (he : 0<e)
    (hy : 1<y) (hz : 1<z) (ry : y%6=1) (rz : z%6=1)
    (bound : d*y^3 ≤ cap) (cop : u.Coprime (d*y^3))
    (eq : op.eval u (d*y^3) = e*z^3) : False := by
  have maxY : y ≤ Nat.nthRoot 3 (cap/d) :=
    (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr ((Nat.le_div_iff_mul_le hd).mpr (by simpa [Nat.mul_comm] using bound))
  have mem := mem_roots hy ry maxY
  have fail := List.all_eq_true.mp checked _ mem
  have big : e < e*z^3 := by
    calc e = e*1 := by simp
         _ < e*z^3 := Nat.mul_lt_mul_of_pos_left (by simpa using Nat.pow_lt_pow_left hz (by decide : 3 ≠ 0)) he
  simp [eq, Nat.mul_div_cancel_left _ he, Nat.nthRoot_pow (by decide : 3≠0),
    cop.gcd_eq_one, big, rz, cube31, cube37, cube43] at fail

/-- The selected second coordinate has the larger of the two remaining coefficients. -/
def checkClass (limit : ℕ) (abc : ℕ × ℕ × ℕ) : Bool :=
  let (a,b,c) := abc
  (roots limit).all fun p =>
    (if b≥c then sweep .add (a*p^3) b c (58*(a*p^3))
     else sweep .rightSub (a*p^3) c b (58*(a*p^3))) &&
    (if a≥c then sweep .add (b*p^3) a c (2*(b*p^3))
     else sweep .rightSub (b*p^3) c a (2*(b*p^3))) &&
    (if a≥b then sweep .leftSub (c*p^3) a b (c*p^3)
     else sweep .leftSub (c*p^3) b a (c*p^3))

def allClear (limit : ℕ) := ExclusiveDiagonalSieve.classes.all (checkClass limit)

theorem large_of_check {limit a b c x y z : ℕ}
    (checked : allClear limit = true) (abc : (a,b,c) ∈ ExclusiveDiagonalSieve.classes)
    (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hx : 1<x) (hy : 1<y) (hz : 1<z) (rx : x%6=1) (ry : y%6=1) (rz : z%6=1)
    (diag : a*x^3 + b*y^3 = c*z^3) (cop : (a*x^3).Coprime (b*y^3))
    (l : 2*(a*x^3) < c*z^3) (u : c*z^3 < 58*(a*x^3)) :
    limit < x ∧ limit < y ∧ limit < z := by
  have cc := List.all_eq_true.mp checked _ abc
  have pass {p} (pm : p ∈ roots limit) := List.all_eq_true.mp cc p pm
  have ac : (a*x^3).Coprime (c*z^3) := diag ▸ Nat.coprime_self_add_right.mpr cop
  have bc : (b*y^3).Coprime (c*z^3) := diag ▸ Nat.coprime_add_self_right.mpr cop.symm
  refine ⟨?_,?_,?_⟩ <;> by_contra! h
  · have all := pass (mem_roots hx rx h)
    simp only [Bool.and_eq_true] at all
    obtain ⟨⟨fine,_⟩,_⟩ := all
    split at fine
    · exact sweep_blocks fine hb hc hy hz ry rz (by omega) cop diag
    · exact sweep_blocks fine hc hb hz hy rz ry (by omega) ac (by change _ - _ = _; omega)
  · have all := pass (mem_roots hy ry h)
    simp only [Bool.and_eq_true] at all
    obtain ⟨⟨_,fine⟩,_⟩ := all
    split at fine
    · exact sweep_blocks fine ha hc hx hz rx rz (by omega) cop.symm (by simpa [Operation.eval,Nat.add_comm] using diag)
    · exact sweep_blocks fine hc ha hz hx rz rx (by omega) bc (by change _ - _ = _; omega)
  · have all := pass (mem_roots hz rz h)
    simp only [Bool.and_eq_true] at all
    obtain ⟨_,fine⟩ := all
    split at fine
    · exact sweep_blocks fine ha hb hx hy rx ry (by omega) ac.symm (by change _ - _ = _; omega)
    · exact sweep_blocks fine hb ha hy hx ry rx (by omega) bc.symm (by change _ - _ = _; omega)

#print axioms sweep_blocks
#print axioms large_of_check

end OMA.SemiMagicCubes.ThirdRowOnePart
