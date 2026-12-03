import WholeSquareLineContentMinor

/-! A quantitative separation bound for two ordinary transverse slopes,
using both cube spans of their rectangle. -/
namespace OMA.SemiMagicCubes.WholeSquareSlopeSeparation
open ResearchClaims PrimitiveRoots WholeSquareRunge WholeSquareLineContentMinor

private theorem endpoint_bounds {x X y Y V : ℤ} (hx : 0 < x) (hX : x < X) (hy : 0 < y)
    (hY : y < Y) (hV : 0 < V) (fx : y^3 = x^3+V) (fX : Y^3 = X^3+V) :
    (X-x)*x^2 < (Y-y)*y^2 ∧ (Y-y)*Y^2 < (X-x)*X^2 := by
  have cube := (Odd.strictMono_pow (by decide : Odd 3) : StrictMono (fun t : ℤ => t^3))
  have ratio : x*Y < X*y := by
    apply cube.lt_iff_lt.mp
    rw [mul_pow,mul_pow,fx,fX]
    nlinarith only [mul_pos (sub_pos.mpr (cube hX)) hV]
  let q := y^2+y*Y+Y^2
  have Xp := hx.trans hX
  have Yp := hy.trans hY
  have qp : 0 < q := by dsimp [q]; positivity
  have scale : (Y-y)*q = (X-x)*(x^2+x*X+X^2) := by
    dsimp [q]; linear_combination fX-fx
  have factors := mul_pos (sub_pos.mpr hX) (sub_pos.mpr ratio)
  have low : 0 < ((Y-y)*y^2-(X-x)*x^2)*q := calc
    0 < (X-x)*(X*y-x*Y)*(x*y+X*y+x*Y) := mul_pos factors (by positivity)
    _ = _ := by dsimp [q] at scale ⊢; linear_combination -(y^2)*scale
  have high : 0 < ((X-x)*X^2-(Y-y)*Y^2)*q := calc
    0 < (X-x)*(X*y-x*Y)*(X*Y+X*y+x*Y) := mul_pos factors (by positivity)
    _ = _ := by dsimp [q] at scale ⊢; linear_combination Y^2*scale
  exact ⟨sub_pos.mp (pos_of_mul_pos_left low qp.le), sub_pos.mp (pos_of_mul_pos_left high qp.le)⟩

private theorem scale_odds {p q s t a b m n M N : ℤ}
    (sp : 0 < s) (qp : 0 < q) (mp : 0 < M) (mn : m < n)
    (left : m*s=(n-m)*p) (right : (N-M)*q=M*t)
    (bound : p*t*a < s*q*b) :
    m*(N-M)*a < (n-m)*M*b := by
  have eq : m*(N-M)*(s*q)=(n-m)*M*(p*t) := calc
    _ = (m*s)*((N-M)*q) := by ring
    _ = _ := by rw [left,right]; ring
  apply lt_of_mul_lt_mul_right (a := s*q) _ (mul_pos sp qp).le
  nlinarith only [mul_lt_mul_of_pos_left bound (mul_pos (sub_pos.mpr mn) mp),
    congrArg (fun z : ℤ => z*a) eq]

/-- The gap of the two slopes, with denominators cleared, is bounded by the
product of the two cube spans divided by the product of the opposite cubes. -/
theorem corner_separation {g : Grid ℤ} (hg : SortedRootGrid g) {j k : I} (jk : j < k)
    {m n M N : ℤ} (mp : 0 < m) (mn : m < n) (Mp : 0 < M) (MN : M < N)
    (v : AtColumn g j m n) (w : AtColumn g k M N) :
    (m*N-M*n)*(g 2 j*g 0 k)^3 <
      m*(N-M)*(g 2 j^3-g 0 j^3)*(g 0 k^3-g 0 j^3) := by
  let x (i : I) := g i j
  let y (i : I) := g i k
  let V := y 0^3-x 0^3
  have c := Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)
  have Vp : 0 < V := sub_pos.mpr (c (hg.2.2.1 0 jk))
  have lev (i : I) : y i^3=x i^3+V := by
    dsimp [x,y,V]; linarith only [AxialSearch.rectangle hg i 0 k j]
  have hx : StrictMono x := hg.2.2.2.1 j
  have hy : StrictMono y := hg.2.2.2.1 k
  have px (i : I) : 0 < x i := hg.2.1 _ _
  have py (i : I) : 0 < y i := hg.2.1 _ _
  have ix : (0:I) < 1 := by decide
  have iy : (1:I) < 2 := by decide
  have first := (endpoint_bounds (px 0) (hx ix) (py 0) (hy ix) Vp (lev 0) (lev 1)).1
  have last := (endpoint_bounds (px 1) (hx iy) (py 1) (hy iy) Vp (lev 1) (lev 2)).2
  have comp := mul_lt_mul_of_pos_left last (mul_pos (sub_pos.mpr (hx ix)) (pow_pos (px 0) 2))
  have comp' := mul_lt_mul_of_pos_right first (mul_pos (sub_pos.mpr (hx iy)) (pow_pos (px 2) 2))
  have product : (x 1-x 0)*(y 2-y 1)*(x 0*y 2)^2 <
      (x 2-x 1)*(y 1-y 0)*(x 2*y 0)^2 := by linarith only [comp,comp']
  change n*(x 1-x 0)=m*(x 2-x 0) at v
  change N*(y 1-y 0)=M*(y 2-y 0) at w
  have odds := scale_odds (N := N) (sub_pos.mpr (hx iy)) (sub_pos.mpr (hy ix)) Mp mn
    (by linear_combination -v) (by linear_combination w) product
  have id : (x 2*y 0)^3-(x 0*y 2)^3=(x 2^3-x 0^3)*V := by
    dsimp [V]; linear_combination -(x 0)^3 * (lev 2)
  have order : x 0*y 2 < x 2*y 0 := by
    apply c.lt_iff_lt.mp
    apply sub_pos.mp
    rw [id]; exact mul_pos (sub_pos.mpr (c (hx (ix.trans iy)))) Vp
  have f := mul_lt_mul_of_pos_right odds (mul_pos (px 2) (py 0))
  have h := mul_lt_mul_of_pos_left order
    (mul_pos (mul_pos mp (sub_pos.mpr MN)) (pow_pos (mul_pos (px 0) (py 2)) 2))
  change (m*N-M*n)*(x 2*y 0)^3 < m*(N-M)*(x 2^3-x 0^3)*V
  rw [mul_assoc (m*(N-M))]
  rw [← id]
  linarith only [f,h]

/-- The full row content is bounded with the same two-span gain. -/
theorem content_height {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    {d X : ℤ} (dp : 0 < d) (row : ∀ l, d∣g 2 l) (pivot : g 2 2=d*X)
    {j k : I} (jk : j < k) {m n M N : ℤ} (mp : 0 < m) (mn : m < n)
    (Mp : 0 < M) (MN : M < N) (v : AtColumn g j m n) (w : AtColumn g k M N) :
    g 2 2*(g 2 j*g 0 k)^3 <
      3*X*((N-M)*n)^2*(m*(N-M))*((g 2 j^3-g 0 j^3)*(g 0 k^3-g 0 j^3)) := by
  have xp := pos_of_mul_pos_right (pivot ▸ hg.2.1 2 2) dp.le
  let A := (N-M)*n
  let B := (n-m)*N
  have ap : 0 < A := mul_pos (sub_pos.mpr MN) (mp.trans mn)
  have bp : 0 < B := mul_pos (sub_pos.mpr mn) (Mp.trans MN)
  have gap := slopes_ordered hg jk (mp.trans mn) (Mp.trans MN) v w
  have ab : A-B=m*N-M*n := by dsimp [A,B]; ring
  have less : B < A := sub_pos.mp (by rw [ab]; exact gap)
  have bound := (far_height hg prim dp row pivot jk mp mn Mp MN v w).1
  change g 2 2 ≤ X*(A^3-B^3) at bound
  have slack : A^3-B^3 < 3*A^2*(m*N-M*n) := by
    rw [← ab]
    nlinarith only [mul_pos (pow_pos (sub_pos.mpr less) 2) (add_pos (add_pos ap ap) bp)]
  have z := bound.trans_lt (mul_lt_mul_of_pos_left slack xp)
  have sep := corner_separation hg jk mp mn Mp MN v w
  have positive := pow_pos (mul_pos (hg.2.1 2 j) (hg.2.1 0 k)) 3
  have step := mul_lt_mul_of_pos_right z positive
  have tail := mul_lt_mul_of_pos_left sep (mul_pos (mul_pos (by decide : (0:ℤ) < 3) xp) (pow_pos ap 2))
  change g 2 2*(g 2 j*g 0 k)^3 < 3*X*A^2*(m*(N-M))*_
  linarith only [step,tail]

/-- For the two outer columns the complementary form retains the least root
and the actual height, with no row-content or aspect-ratio hypothesis. -/
theorem exterior_gap {g : Grid ℤ} (hg : SortedRootGrid g)
    {m n M N : ℤ} (mp : 0 < m) (mn : m < n) (Mp : 0 < M) (MN : M < N)
    (v : AtColumn g 0 m n) (w : AtColumn g 2 M N) :
    (m*N-M*n)*(g 0 0*g 2 2)^3 <
      M*(n-m)*((g 2 0^3-g 0 0^3)*(g 0 2^3-g 0 0^3)) := by
  have sep := corner_separation hg (by decide : (0:I) < 2) mp mn Mp MN v w
  have rect := hg.2.2.2.2 2 2
  have id : (g 2 0*g 0 2)^3 = (g 0 0*g 2 2)^3+
      (g 2 0^3-g 0 0^3)*(g 0 2^3-g 0 0^3) := by
    first | linear_combination -(g 0 0)^3*rect | linear_combination (g 0 0)^3*rect
  rw [id] at sep
  linarith only [sep]

/-- A numerical cutoff from a product bound expressed using just the least
root, the two full cube spans, and the two transverse step fractions. -/
theorem cutoff_from_least {g : Grid ℤ} (hg : SortedRootGrid g)
    {m n M N C : ℤ} (mp : 0 < m) (mn : m < n) (Mp : 0 < M) (MN : M < N)
    (v : AtColumn g 0 m n) (w : AtColumn g 2 M N)
    (cap : M*(n-m)*((g 2 0^3-g 0 0^3)*(g 0 2^3-g 0 0^3)) ≤ C*(g 0 0)^5) :
    (m*N-M*n)*g 2 2 < C := by
  have h := (exterior_gap hg mp mn Mp MN v w).trans_le cap
  have gap := slopes_ordered hg (by decide : (0:I) < 2) (mp.trans mn) (Mp.trans MN) v w
  have ap := hg.2.1 0 0
  have zp := hg.2.1 2 2
  have ge := ((hg.2.2.1 0 (by decide : (0:I) < 2)).trans
    (hg.2.2.2.1 2 (by decide : (0:I) < 2))).le
  have sq := pow_le_pow_left₀ ap.le ge 2
  have up := mul_le_mul_of_nonneg_left sq
    (mul_pos (mul_pos gap zp) (pow_pos ap 3)).le
  apply lt_of_mul_lt_mul_right (a := (g 0 0)^5) _ (pow_pos ap 5).le
  linarith only [h,up]

#print axioms exterior_gap
#print axioms cutoff_from_least
#print axioms corner_separation
#print axioms content_height
end OMA.SemiMagicCubes.WholeSquareSlopeSeparation
