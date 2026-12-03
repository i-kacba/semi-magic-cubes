import WholeSquareUnitaryMordellLedger
import PrimitiveRootGrid

/-! Exact reduced denominators and recovery of the primitive scale for the
common Heron Mordell model in the original row and column order. -/
namespace OMA.SemiMagicCubes.WholeSquareUnitaryScale

open WholeSquareUnitaryCubes
open WholeSquareUnitaryMordellLedger (recover_root)
open scoped BigOperators

abbrev ZTable := I → I → ℤ

def rationalRoots (g : ZTable) : Table := fun i j => g i j

def reducedX (v : Table) (u : ℚ) (r c : I) := 4*rectangle v r c/u^2
def reducedY (v : Table) (u : ℚ) (r c : I) := 4*traceTerm (cubes v) r c/u^3

theorem reduced_equation (v : Table) (S j u : ℚ) (un : u≠0)
    (rows : ∀ i, ∑ k, cubes v i k = S) (cols : ∀ k, ∑ i, cubes v i k = S)
    (J : disc (cubes v) = j*u^6) (r c : I) :
    (reducedY v u r c)^2=(reducedX v u r c)^3-16*j := by
  have h := common_mordell v S rows cols r c
  rw [J] at h
  unfold reducedX reducedY
  field_simp
  linear_combination h

theorem fraction_den (n : ℤ) (u k : ℕ) (un : u≠0) :
    ((n:ℚ)/(u:ℚ)^k).den = u^k / Int.gcd n ((u:ℤ)^k) := by
  rw [←Int.cast_natCast,←Int.cast_pow,←Rat.divInt_eq_div,Rat.den_divInt]
  simp [un,Int.gcd_comm]

theorem mordell_den {x y : ℚ} {b : ℤ} (h : y^2=x^3+(b:ℚ)) :
    ∃ d : ℕ, 0<d ∧ x.den=d^2 ∧ y.den=d^3 := by
  have eq := congrArg Rat.den h
  rw [Rat.add_intCast_den,Rat.den_pow,Rat.den_pow] at eq
  obtain ⟨d,dy,dx⟩ :=
    Nat.exists_eq_pow_of_exponent_coprime_of_pow_eq_pow (by decide : Nat.Coprime 2 3) eq
  exact ⟨d,Nat.pos_of_ne_zero (fun e => x.den_ne_zero (by simp [dx,e])),dx,dy⟩

theorem marked_den {p t j : ℤ} {u : ℕ} (up : 0<u)
    (h : (4*t)^2=(4*p)^3-16*j*(u:ℤ)^6) :
    let x := ((4*p:ℤ):ℚ)/(u:ℚ)^2
    let y := ((4*t:ℤ):ℚ)/(u:ℚ)^3
    ∃ d : ℕ, 0<d ∧ d ∣ u ∧ x.den=d^2 ∧ y.den=d^3 := by
  dsimp only
  let x := ((4*p:ℤ):ℚ)/(u:ℚ)^2
  let y := ((4*t:ℤ):ℚ)/(u:ℚ)^3
  have un : (u:ℚ)≠0 := by positivity
  have eq : y^2=x^3+((-16*j:ℤ):ℚ) := by
    have hh := congrArg (Int.cast : ℤ → ℚ) h
    push_cast at hh
    dsimp [x,y]
    push_cast
    field_simp
    linear_combination hh
  obtain ⟨d,dp,xd,yd⟩ := mordell_den eq
  have div : x.den ∣ u^2 := by
    have H := Rat.den_dvd (4*p) ((u:ℤ)^2)
    rw [Rat.divInt_eq_div,Int.cast_pow,Int.cast_natCast] at H
    change (x.den:ℤ) ∣ (u:ℤ)^2 at H
    exact Int.ofNat_dvd_left.mp (by simpa using H)
  exact ⟨d,dp,(Nat.pow_dvd_pow_iff (by decide : 2≠0)).mp (xd ▸ div),xd,yd⟩

def rowProd (x : Table) (r : I) := ∏ c, x r c
def colProd (x : Table) (c : I) := ∏ r, x r c
def tableProd (x : Table) := ∏ r, ∏ c, x r c
def inverseValue (x : Table) (r c : I) : ℚ :=
  (x r c)^4*tableProd x/(4*(rowProd x r)^2*(colProd x c)^2)

/-- The inverse of the complete rectangle-product incidence is homogeneous
of degree one. -/
theorem inverse_scale (x : Table) (xn : ∀ r c, x r c≠0) {a : ℚ} (an : a≠0) (r c : I) :
    inverseValue (fun i j => a*x i j) r c = a*inverseValue x r c := by
  have rp : rowProd x r≠0 := Finset.prod_ne_zero_iff.mpr (fun k _ => xn r k)
  have cp : colProd x c≠0 := Finset.prod_ne_zero_iff.mpr (fun k _ => xn k c)
  have R : rowProd (fun i j => a*x i j) r = a^3*rowProd x r := by
    simp [rowProd,Fin.prod_univ_three]
    ring
  have C : colProd (fun i j => a*x i j) c = a^3*colProd x c := by
    simp [colProd,Fin.prod_univ_three]
    ring
  have T : tableProd (fun i j => a*x i j) = a^9*tableProd x := by
    simp [tableProd, Fin.prod_univ_three]
    ring
  unfold inverseValue
  rw [R,C,T]
  field_simp [rp,cp,an]

theorem inverse_physical (v : Table) (vn : ∀ i j, v i j≠0) {u : ℚ} (un : u≠0)
    (r c : I) :
    inverseValue (reducedX v u) r c = v (third r) (third c)^4/u^2 := by
  have pn (i j : I) : rectangle v i j≠0 := by
    unfold rectangle pairProduct
    exact mul_ne_zero (mul_ne_zero (vn _ _) (vn _ _)) (mul_ne_zero (vn _ _) (vn _ _))
  have eq : reducedX v u = (fun i j => (4/u^2)*rectangle v i j) := by
    funext i j
    unfold reducedX
    ring
  rw [eq,inverse_scale _ pn (div_ne_zero (by norm_num) (pow_ne_zero _ un))]
  have rp : rowProd (rectangle v) r≠0 := Finset.prod_ne_zero_iff.mpr (fun k _ => pn r k)
  have cp : colProd (rectangle v) c≠0 := Finset.prod_ne_zero_iff.mpr (fun k _ => pn k c)
  have inv : inverseValue (rectangle v) r c = v (third r) (third c)^4/4 := by
    unfold inverseValue
    have h := recover_root v r c
    change _ * (rowProd (rectangle v) r)^2 * (colProd (rectangle v) c)^2 =
       _ * tableProd (rectangle v) at h
    field_simp [rp,cp]
    linear_combination -h
  rw [inv]
  ring

def joint (x : Table) : ℕ :=
  (Finset.univ : Finset (I × I)).lcm (fun ij => (x ij.1 ij.2).den)

theorem joint_power (x : Table) (d : I × I → ℕ) (k : ℕ)
    (h : ∀ a : I × I, (x a.1 a.2).den=(d a)^k) :
    joint x = ((Finset.univ : Finset (I × I)).lcm d)^k := by
  have p (s : Finset (I × I)) : (s.lcm d)^k=s.lcm (fun a => (d a)^k) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s asn ih =>
      rw [Finset.lcm_insert,Finset.lcm_insert,←ih]
      change ((d a).lcm (s.lcm d))^k = ((d a)^k).lcm ((s.lcm d)^k)
      exact Nat.pow_lcm_pow.symm
  unfold joint
  simp only [h]
  exact (p _).symm

private theorem third_involutive (i : I) : third (third i)=i := by fin_cases i <;> decide

private theorem fourth_joint (g : ZTable) (prim : PrimitiveRoots.Primitive g)
    (nz : ∀ i j, g i j≠0) {U : ℕ} (Up : 0<U) (x : Table)
    (e : ∀ i j, x i j=(((g (third i) (third j))^4:ℤ):ℚ)/(U:ℚ)) :
    joint x = U := by
  let N := joint x
  have nd : N ∣ U := by
    apply Finset.lcm_dvd; rintro ⟨i,j⟩ _
    rw [e]
    have h := Rat.den_dvd (g (third i) (third j)^4) (U:ℤ)
    exact Int.ofNat_dvd_left.mp (by simpa [Rat.divInt_eq_div] using h)
  let q : ℚ := N/(U:ℚ)
  have clear (i j : I) : (q.den : ℤ) ∣ g i j ^ 4 := by
    let m : I × I := (third i,third j)
    let z := x m.1 m.2
    have ez : z=(((g i j)^4:ℤ):ℚ)/(U:ℚ) := by simpa [z,third_involutive] using e (third i) (third j)
    have dz : z.den ∣ N := by
      unfold N joint
      exact Finset.dvd_lcm (s:=(Finset.univ : Finset (I × I))) (f:=fun a => (x a.1 a.2).den)
        (Finset.mem_univ m)
    obtain ⟨k,hk⟩ := dz
    change N = z.den * k at hk
    have h : q*(((g i j)^4:ℤ):ℚ) = (z.num*(k:ℤ):ℤ) := by
      calc
        q*(((g i j)^4:ℤ):ℚ) = z*N := by rw [ez]; dsimp [q]; ring
        _ = _ := by rw [hk]; push_cast; rw [←mul_assoc,Rat.mul_den_eq_num]
    have gn : (((g i j)^4:ℤ):ℚ)≠0 := by exact_mod_cast pow_ne_zero 4 (nz i j)
    rw [show q = ((z.num*(k:ℤ):ℤ):ℚ)/(((g i j)^4:ℤ):ℚ) from (eq_div_iff gn).mpr h,
      ←Rat.divInt_eq_div]
    exact Rat.den_dvd _ _
  have one : q.den=1 := by
    by_contra hn
    obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd hn
    apply prim p hp
    intro i j
    apply (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow (n:=4)
    exact (show (p:ℤ) ∣ q.den by exact_mod_cast pd).trans (clear i j)
  have h := Rat.mul_den_eq_num q
  rw [one,Nat.cast_one,mul_one] at h
  have ud : (U:ℤ) ∣ (N:ℤ) := by
    refine ⟨q.num,?_⟩
    apply Int.cast_injective (α:=ℚ)
    push_cast
    rw [←h]
    have Un : (U:ℚ)≠0 := by exact_mod_cast Up.ne'
    dsimp [q]
    field_simp
  exact Nat.dvd_antisymm nd (by exact_mod_cast ud)

/-- Primitivity recovers the entire sixth-root scale from the rational inverse
matrix even when every original abscissa on the reduced model is integral
at a given prime. -/
theorem inverse_joint (g : ZTable) (prim : PrimitiveRoots.Primitive g)
    (nz : ∀ i j, g i j≠0) {u : ℕ} (up : 0<u) :
    joint (inverseValue (reducedX (rationalRoots g) u)) = u^2 := by
  have un : (u:ℚ)≠0 := by positivity
  have nv (i j : I) : rationalRoots g i j≠0 := by
    unfold rationalRoots
    exact_mod_cast nz i j
  apply fourth_joint g prim nz (pow_pos up _)
  intro i j
  rw [inverse_physical _ nv un]
  simp [rationalRoots]

/-- The reduced abscissa matrix determines the primitive positive roots
and their common reduction scale. -/
theorem reduced_injective {g h : ZTable} {u w : ℕ}
    (gp : ∀ i j, 0<g i j) (hp : ∀ i j, 0<h i j)
    (gprim : PrimitiveRoots.Primitive g) (hprim : PrimitiveRoots.Primitive h)
    (up : 0<u) (wp : 0<w)
    (e : reducedX (rationalRoots g) u = reducedX (rationalRoots h) w) :
    u=w ∧ g=h := by
  have ug := inverse_joint g gprim (fun i j => (gp i j).ne') up
  have wh := inverse_joint h hprim (fun i j => (hp i j).ne') wp
  rw [e,wh] at ug
  have uw := Nat.pow_left_injective (by decide : (2:ℕ)≠0) ug.symm
  refine ⟨uw,?_⟩
  subst w
  have un : (u:ℚ)≠0 := by positivity
  have gn (i j : I) : rationalRoots g i j≠0 := by
    unfold rationalRoots
    exact_mod_cast (gp i j).ne'
  have hn (i j : I) : rationalRoots h i j≠0 := by
    unfold rationalRoots
    exact_mod_cast (hp i j).ne'
  funext i j
  have E := congrArg (fun x => inverseValue x (third i) (third j)) e
  rw [inverse_physical _ gn un,inverse_physical _ hn un,third_involutive,third_involutive] at E
  have eq := (div_left_inj' (pow_ne_zero 2 un)).mp E
  change ((g i j:ℤ):ℚ)^4=((h i j:ℤ):ℚ)^4 at eq
  have G : 0≤(g i j:ℚ) := by exact_mod_cast (gp i j).le
  have H : 0≤(h i j:ℚ) := by exact_mod_cast (hp i j).le
  exact_mod_cast (pow_left_inj₀ G H (by decide : (4:ℕ)≠0)).mp eq

#print axioms reduced_equation
#print axioms fraction_den
#print axioms mordell_den
#print axioms marked_den
#print axioms inverse_scale
#print axioms inverse_physical
#print axioms joint_power
#print axioms inverse_joint
#print axioms reduced_injective

end OMA.SemiMagicCubes.WholeSquareUnitaryScale
