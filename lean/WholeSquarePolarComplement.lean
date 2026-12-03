import WholeSquarePolarGapGrid
import WholeSquarePolarSharpness

/-! Exact inverse content and the remaining gap cofactor. -/
namespace OMA.SemiMagicCubes.WholeSquarePolarComplement

open WholeSquarePolarGapGcd WholeSquarePolarSharpness

/-- After reduction by δ, the two inverse factors are the complementary
factors of the sum of roots and of the reduced step norm. -/
theorem inverse_factors {x y z t m n δ U V e : ℤ}
    (left : y=x+t*m) (right : z=x+t*n) (δ0 : δ≠0)
    (s : δ*U=x+y+z) (w : δ*V=z*n+x*(n-m)) (q : δ*e=Q m n) :
    let d := 3*V-U*n
    let v := U*(n-m)
    d-v=t*e ∧
    inverseLast V d v=U*e*z := by
  dsimp only
  constructor
  · apply mul_left_cancel₀ δ0
    rw [show δ*(3*V-U*n-U*(n-m))=3*(δ*V)-(δ*U)*(2*n-m) by ring,
      show δ*(t*e)=t*(δ*e) by ring,w,s,q,left,right,Q]
    ring
  · apply mul_left_cancel₀ (pow_ne_zero 2 δ0)
    rw [show δ^2*inverseLast V (3*V-U*n) (U*(n-m)) =
      (δ*V)^2-(δ*V-δ*U*n)*(δ*V-δ*U*(n-m)) by unfold inverseLast; ring,
      show δ^2*(U*e*z)=(δ*U)*(δ*e)*z by ring,w,s,q,left,right,Q]
    ring

theorem recover_sum_factor {U m n : ℤ} (u : 0 ≤ U) (co : IsCoprime m n) :
    (Int.gcd (U*n) (U*(n-m)):ℤ)=U := by
  have cop : IsCoprime n (n-m) := by
    obtain ⟨a,b,h⟩ := co
    exact ⟨a+b,-a,by linear_combination h⟩
  rw [Int.gcd_mul_left,Int.isCoprime_iff_gcd_eq_one.mp cop,
    mul_one]
  exact (Int.eq_natAbs_of_nonneg u).symm

/-- At the near-sharp threshold both complementary factors must be one. -/
theorem near_maximal_content {z V d v U e : ℤ}
    (z0 : 0 < z) (u0 : 0 < U) (e0 : 0 < e)
    (eq : inverseLast V d v=U*e*z)
    (bound : inverseLast V d v < 3*V^2)
    (near : 3*V^2 < 2*z) :
    U=1 ∧ e=1 := by
  have ue : U*e < 2 := by
    by_contra! h
    have low := mul_le_mul_of_nonneg_right h z0.le
    rw [←eq] at low
    exact (bound.trans near).not_ge low
  have bu := mul_le_mul_of_nonneg_left (show 1 ≤ e by omega) u0.le
  have be := mul_le_mul_of_nonneg_right (show 1 ≤ U by omega) e0.le
  omega

/-- Crossing the other threshold bounds the normalized inverse height by
an explicit reciprocal of the two complementary factors. -/
theorem inverse_height_with_content {z V d v U e : ℤ}
    (c0 : 0 < V)
    (v0 : 0 < v) (d0 : 0 < d) (d2 : d ≤ 2*V)
    (eq : inverseLast V d v=U*e*z) :
    U*e*z < 3*V^2 ∧ U*e*z ≤ 3*V^2-V*d := by
  have a : 0 < V*d := mul_pos c0 d0
  have b : 0 ≤ (2*V-d)*v := mul_nonneg (sub_nonneg.mpr d2) v0.le
  rw [←eq,inverseLast]
  constructor <;> nlinarith only [a,b]

/-- The extra cubic-norm gcd is controlled by one factor for each
remaining way that a step and an opposite quadratic norm can meet. -/
theorem near_gap_cofactor {m n r v L : ℤ}
    (step : m=n-v) (cop : IsCoprime m n) (normcop : IsCoprime L r)
    (norm : 3*L=n^2-n*(r+v)+(r+v)^2) :
    (Int.gcd (m*(L-r*v)) (n*L):ℤ) ∣
      v*(r^2-r*v+v^2)*(r^2+r*v+v^2) := by
  let A := L-r*v
  let a : ℤ := Int.gcd m L
  let b : ℤ := Int.gcd A n
  let c : ℤ := Int.gcd A L
  have ac : a ∣ r^2+r*v+v^2 := by
    rw [show r^2+r*v+v^2=3*L-m*(n-r) by nlinarith only [norm,congrArg (fun x : ℤ => x*(n-r)) step]]
    exact dvd_sub ((Int.gcd_dvd_right m L).mul_left _) ((Int.gcd_dvd_left m L).mul_right _)
  have bc : b ∣ r^2-r*v+v^2 := by
    rw [show r^2-r*v+v^2=3*A-n*(n-r-v) by dsimp [A]; linarith only [norm]]
    exact dvd_sub ((Int.gcd_dvd_left A n).mul_left _) ((Int.gcd_dvd_right A n).mul_right _)
  have cc : c ∣ v := by
    have cl : c∣L := Int.gcd_dvd_right A L
    apply (normcop.of_isCoprime_of_dvd_left cl).dvd_of_dvd_mul_left
    rw [show r*v=L-A by dsimp [A]; ring]
    exact dvd_sub cl (Int.gcd_dvd_left A L)
  have copN : Nat.Coprime m.natAbs n.natAbs := Int.isCoprime_iff_nat_coprime.mp cop
  have p := gcd_mul_dvd_mul_gcd (m.natAbs*A.natAbs) n.natAbs L.natAbs
  have p1 := gcd_mul_dvd_mul_gcd n.natAbs m.natAbs A.natAbs
  have p2 := gcd_mul_dvd_mul_gcd L.natAbs m.natAbs A.natAbs
  change Nat.gcd (m.natAbs*A.natAbs) (n.natAbs*L.natAbs) ∣
    Nat.gcd (m.natAbs*A.natAbs) n.natAbs * Nat.gcd (m.natAbs*A.natAbs) L.natAbs at p
  change Nat.gcd n.natAbs (m.natAbs*A.natAbs) ∣ Nat.gcd n.natAbs m.natAbs * Nat.gcd n.natAbs A.natAbs at p1
  change Nat.gcd L.natAbs (m.natAbs*A.natAbs) ∣ Nat.gcd L.natAbs m.natAbs * Nat.gcd L.natAbs A.natAbs at p2
  rw [Nat.gcd_comm n.natAbs (m.natAbs*A.natAbs),Nat.gcd_comm n.natAbs m.natAbs,
    copN.gcd_eq_one,one_mul,Nat.gcd_comm n.natAbs A.natAbs] at p1
  rw [Nat.gcd_comm L.natAbs (m.natAbs*A.natAbs),Nat.gcd_comm L.natAbs m.natAbs,
    Nat.gcd_comm L.natAbs A.natAbs] at p2
  have prodN := p.trans (mul_dvd_mul p1 p2)
  have prod : (Int.gcd (m*A) (n*L):ℤ) ∣ b*(a*c) := by
    have castProd := Int.natCast_dvd_natCast.mpr
      (show Int.gcd (m*A) (n*L) ∣ Int.gcd A n*(Int.gcd m L*Int.gcd A L) from by
        simpa only [Int.gcd,Int.natAbs_mul] using prodN)
    simpa only [Nat.cast_mul,a,b,c] using castProd
  exact prod.trans (by
    convert mul_dvd_mul bc (mul_dvd_mul ac cc) using 1
    ring)

open ResearchClaims PrimitiveRoots WholeSquarePhysicalScale

/-- On a full grid this product is the same at each parallel line.
The use of the common gap gcd is where exact additivity enters. -/
theorem common_gap_factors {g : Grid ℤ} (hg : SortedRootGrid g) (i : Fin 3)
    {x y z s t m n δ U V : ℤ} (s0 : 0 < s) (t0 : 0 < t) (δ0 : 0 < δ)
    (left : y=x+t*m) (right : z=x+t*n)
    (sum : δ*U=x+y+z) (last : δ*V=z*n+x*(n-m))
    (ex : g i 0=s*x) (ey : g i 1=s*y) (ez : g i 2=s*z) :
    let L := x*U+t*V
    let v := U*(n-m)
    commonGapGcd g=s^3*t*δ*(Int.gcd (m*(L-t*v)) (n*L):ℤ) := by
  dsimp only
  have a : y^3-x^3=(t*δ)*(m*((x*U+t*V)-t*(U*(n-m)))) := by
    rw [show (t*δ)*(m*((x*U+t*V)-t*(U*(n-m)))) =
      t*m*(x*(δ*U)+t*(δ*V)-t*(δ*U)*(n-m)) by ring,sum,last,left,right]
    ring
  have b : z^3-x^3=(t*δ)*(n*(x*U+t*V)) := by
    rw [show (t*δ)*(n*(x*U+t*V))=t*n*(x*(δ*U)+t*(δ*V)) by ring,sum,last,left,right]
    ring
  have e : (g 0 1)^3-(g 0 0)^3=s^3*(y^3-x^3) := by
    have r := AxialSearch.rectangle hg i 0 1 0
    rw [ex,ey] at r
    linear_combination -r
  have f : (g 0 2)^3-(g 0 0)^3=s^3*(z^3-x^3) := by
    have r := AxialSearch.rectangle hg i 0 2 0
    rw [ex,ez] at r
    linear_combination -r
  have ae : (g 0 1)^3-(g 0 0)^3 =
      (s^3*(t*δ))*(m*((x*U+t*V)-t*(U*(n-m)))) := by rw [e,a]; ring
  have bf : (g 0 2)^3-(g 0 0)^3 =
      (s^3*(t*δ))*(n*(x*U+t*V)) := by rw [f,b]; ring
  unfold commonGapGcd
  rw [ae,bf,Int.gcd_mul_left,Nat.cast_mul,
    ←Int.eq_natAbs_of_nonneg (show 0 ≤ s^3*(t*δ) by positivity)]
  ring

/-- In a full primitive grid the exact complementary factors multiply
the left-hand side of the crossed height inequality. -/
theorem crossed_with_inverse_contents {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    (i j : Fin 3) {p q A B : ℤ} (p0 : 0 ≤ p) (q0 : 0 ≤ q)
    (h : p*(rowHeight g i:ℤ) ≤ A) (v : q*(colHeight g j:ℤ) ≤ B) :
    (g 2 2).natAbs * (crossGcd g i j:ℤ) * (p*q) ≤ A*B := by
  have ha : 0 ≤ p*(rowHeight g i:ℤ) := by positivity
  have hb : 0 ≤ q*(colHeight g j:ℤ) := by positivity
  have cross := crossed_height hg prim i j
  have c : ((g 2 2).natAbs:ℤ)*(crossGcd g i j:ℤ) ≤
      (rowHeight g i:ℤ)*(colHeight g j:ℤ) := by exact_mod_cast cross
  calc
    _ ≤ ((rowHeight g i:ℤ)*(colHeight g j:ℤ))*(p*q) :=
      mul_le_mul_of_nonneg_right c (mul_nonneg p0 q0)
    _ = (p*(rowHeight g i:ℤ))*(q*(colHeight g j:ℤ)) := by ring
    _ ≤ A*B := mul_le_mul h v hb (ha.trans h)

/-- The ratio of the two tail lengths in cube and root coordinates
differs by a factor between one and three. -/
theorem tail_vs_step {x y z t m n : ℤ} (xp : 0 < x) (xy : x < y) (yz : y < z)
    (tp : 0 < t) (mp : 0 < m) (mn : m < n)
    (left : y=x+t*m) (right : z=x+t*n) :
    (n-m)*(z^3-x^3) ≤ n*(z^3-y^3) ∧
    n*(z^3-y^3) ≤ 3*(n-m)*(z^3-x^3) := by
  let Qx := z^2+z*x+x^2
  let Qy := z^2+z*y+y^2
  have yp := xp.trans xy
  have zp := yp.trans yz
  have q1 : Qx ≤ Qy := by
    have e := mul_nonneg (sub_nonneg.mpr xy.le) (show 0 ≤ z+y+x by positivity)
    dsimp [Qx,Qy]
    nlinarith only [e]
  have q3 : Qy ≤ 3*Qx := by
    have e := mul_nonneg (sub_nonneg.mpr yz.le) (show 0 ≤ 2*z+y by positivity)
    have h : 0 ≤ z*x := by positivity
    dsimp [Qx,Qy]
    nlinarith only [e,h,sq_nonneg x]
  have a : z^3-x^3=t*n*Qx := by dsimp [Qx]; linear_combination (z^2+z*x+x^2)*right
  have b : z^3-y^3=t*(n-m)*Qy := by
    dsimp [Qy]
    linear_combination (z^2+z*y+y^2)*(right-left)
  have s := mul_nonneg (mul_nonneg tp.le (mp.trans mn).le) (sub_nonneg.mpr mn.le)
  rw [a,b]
  constructor
  · have q := mul_le_mul_of_nonneg_left q1 s
    nlinarith only [q]
  · have q := mul_le_mul_of_nonneg_left q3 s
    nlinarith only [q]

/-- The actual cube equations make both physical tail gaps equal at
every row, including the row containing the middle cell. -/
theorem same_physical_tail {g : Grid ℤ} (hg : SortedRootGrid g) (i j : Fin 3) :
    g i 2^3-g i 1^3=g j 2^3-g j 1^3 ∧ g i 2^3-g i 0^3=g j 2^3-g j 0^3 := by
  have a := AxialSearch.rectangle hg i j 2 1
  have b := AxialSearch.rectangle hg i j 2 0
  exact ⟨by linarith only [a],by linarith only [b]⟩

/-- A small common tail ratio forces a lower bound on the other
primitive polar, regardless of the inverse content there. -/
theorem polar_tail_floor {n m n' m' U' V' d' H K : ℤ}
    (K0 : 0 < K) (U0 : 0 < U') (d0 : 0 < d') (step : m'<n')
    (npos : 0 ≤ n) (n0 : 0 < n') (mn0 : 0 < n-m)
    (h : n*H ≤ 3*(n-m)*K) (h' : (n'-m')*K ≤ n'*H)
    (polar : 3*V'-d'=U'*n') :
    U'*n < 9*(n-m)*V' := by
  have a : K ≤ n'*H := by
    have aux := (show 1*K ≤ (n'-m')*K from mul_le_mul_of_nonneg_right (by omega) K0.le).trans h'
    simpa only [one_mul] using aux
  have bound : n ≤ 3*(n-m)*n' := by
    apply (mul_le_mul_iff_right₀ K0).mp
    have u := mul_le_mul_of_nonneg_left a npos
    have v := mul_le_mul_of_nonneg_right h n0.le
    nlinarith only [u,v]
  have q := mul_le_mul_of_nonneg_left bound U0.le
  have e := mul_pos (show 0 < 3*(n-m) from mul_pos (by decide) mn0) d0
  nlinarith only [q,e,congrArg (fun x : ℤ => 3*(n-m)*x) polar]

/-- The extra carrier at a parallel line, after crediting the selected
line's three extracted factors, comes from its remaining cofactor. -/
theorem parallel_carrier {C D G : ℕ} (d : 0 < D) (h : D∣C*G) :
    D / Nat.gcd D C ∣ G := by
  have gp := Nat.gcd_pos_of_pos_left C d
  have fact : D/Nat.gcd D C*Nat.gcd D C=D := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
  have link := dvd_gcd_mul_of_dvd_mul h
  change D∣Nat.gcd D C*G at link
  apply Nat.dvd_of_mul_dvd_mul_left gp
  rwa [mul_comm (Nat.gcd D C) (D/Nat.gcd D C),fact]

/-- In the unbounded one-line control, a quadratic divisor really
does survive in the near-sharp cofactor. -/
theorem retained_quadratic {r v n L : ℤ}
    (unit : IsCoprime (r^2-r*v+v^2) 3)
    (div : r^2-r*v+v^2∣n)
    (h : 3*L=(v*n)^2-v*n*(r+v)+(r+v)^2) :
    r^2-r*v+v^2∣(Int.gcd ((n-1)*(L-r*v)) (n*L):ℤ) := by
  have a : r^2-r*v+v^2∣L-r*v := by
    apply unit.dvd_of_dvd_mul_left
    rw [show 3*(L-r*v)=r^2-r*v+v^2+n*(v^2*n-v*(r+v)) by linarith only [h]]
    exact dvd_add (dvd_refl _) (div.mul_right _)
  exact Int.dvd_coe_gcd (a.mul_left _) (div.mul_right _)

#print axioms inverse_factors
#print axioms recover_sum_factor
#print axioms near_maximal_content
#print axioms inverse_height_with_content
#print axioms near_gap_cofactor
#print axioms common_gap_factors
#print axioms crossed_with_inverse_contents
#print axioms tail_vs_step
#print axioms same_physical_tail
#print axioms polar_tail_floor
#print axioms parallel_carrier
#print axioms retained_quadratic

end OMA.SemiMagicCubes.WholeSquarePolarComplement
