import WholeSquareTieDemjanenko

/-! Fixed abelian coordinates and the dimension constraints on a physical anomaly. -/
namespace OMA.SemiMagicCubes.WholeSquareTieAnomalous

def anomaly (ambient index subvariety coset : ℕ) : Prop :=
  0 < subvariety ∧ index+coset+1 ≤ ambient+subvariety

theorem index_four_shapes {d h : ℕ} (dy : d ≤ 3) :
    anomaly 6 4 d h ↔
      (d=1 ∧ h≤2) ∨ (d=2 ∧ h≤3) ∨ (d=3 ∧ h≤4) := by
  unfold anomaly
  omega

/-- The profile image has dimension at most two and any positive-dimensional
vertical part fills a physical fibre spanning the three axial factors. -/
theorem graph_only {d h p b k : ℕ}
    (an : anomaly 6 4 d h) (dmax : d ≤ 3) (proj : p ≤ d) (pmax : p ≤ 2) (fibre : d ≤ p+1)
    (sum : h=b+k) (curve : p=1 → 2≤b) (surface : p=2 → 3≤b)
    (vertical : p<d → 3≤k) :
    p=d ∧ k=0 ∧ ((d=1 ∧ b=2) ∨ (d=2 ∧ b=3)) := by
  have hs := (index_four_shapes dmax).mp an
  have hp₁ : p=1 → 2≤b := curve
  have hp₂ : p=2 → 3≤b := surface
  by_cases hv : p<d
  · have hk := vertical hv
    rcases hs with h₁ | h₂ | h₃
    · omega
    · by_cases hp : p=1
      · have hb := hp₁ hp
        omega
      · omega
    · by_cases hp : p=2
      · have hb := hp₂ hp
        omega
      · by_cases hp' : p=1
        · have hb := hp₁ hp'
          omega
        · omega
  · have hd : p=d := by omega
    rcases hs with h₁ | h₂ | h₃
    · have hb := hp₁ (by omega)
      omega
    · have hb := hp₂ (by omega)
      omega
    · omega

theorem index_five_excludes {d h p b k : ℕ}
    (dmax : d ≤ 3) (proj : p ≤ d) (pmax : p ≤ 2) (fibre : d ≤ p+1)
    (sum : h=b+k) (curve : p=1 → 2≤b) (surface : p=2 → 3≤b)
    (vertical : p<d → 3≤k) : ¬anomaly 6 5 d h := by
  intro an
  have hw : anomaly 6 4 d h := ⟨an.1, by have := an.2; omega⟩
  obtain ⟨_,hk,hg⟩ := graph_only hw dmax proj pmax fibre sum curve surface vertical
  have hh := an.2
  rcases hg with h₁ | h₂ <;> omega

theorem vertical_at_rank_index {n r h : ℕ} (hr : r≤n) :
    anomaly n (n-r) 1 h ↔ h≤r := by unfold anomaly; omega

theorem two_overlaps_insufficient {n a b : ℕ}
    (hp : 0<n) (ha : 3*a≤n) (hb : 3*b≤n) : a+b<n := by omega

theorem eisenstein_no_residue_two :
    ¬ ∃ a : ZMod 2, a^2+a+1=0 := by decide

theorem private_places_independent {a b d p q j : ZMod 3}
    (hc : a+b+d+p+q+j=0) (hD : b=0) (hF : d=0)
    (hx : p+j=0) (hz : q+j=0) (he : b+d+j=0) :
    a=0 ∧ b=0 ∧ d=0 ∧ p=0 ∧ q=0 ∧ j=0 := by
  have hj : j=0 := by simpa [hD,hF] using he
  have hp : p=0 := by simpa [hj] using hx
  have hq : q=0 := by simpa [hj] using hz
  exact ⟨by simpa [hD,hF,hp,hq,hj] using hc, hD,hF,hp,hq,hj⟩

theorem generic_degrees :
    (3:ℕ)^6=729 ∧ (3:ℕ)^3=27 ∧ 729=27*(3*9) := by norm_num

/-- Real and imaginary parts of a CM relation split modulo torsion. The two
relations are conjugate and the action is an order-three action of trace zero. -/
theorem real_cm_relation {G : Type*} [AddCommGroup G] (j : G →+ G) {P Q : G}
    (a : P+j Q=0) (b : P+j (j Q)=0) (cyc : j (j (j Q))=Q)
    (tr : Q+j Q+j (j Q)=0) : 3 • P=0 ∧ 3 • Q=0 := by
  have e : j Q=j (j Q) := add_left_cancel (a.trans b.symm)
  have h := congrArg j e
  rw [cyc] at h
  have eq : j Q=Q := e.trans h
  simp only [eq] at tr
  have hQ : 3 • Q=0 := by linear_combination (norm := module) tr
  rw [eq] at a
  have hP := congrArg (fun z : G => 3 • z) a
  simp only [nsmul_add,nsmul_zero,hQ,add_zero] at hP
  exact ⟨hP,hQ⟩

theorem fixed_quotient_three_torsion {G : Type*} [AddCommGroup G]
    (j : G → G) {P : G} (h : j P=P) (tr : P+j P+j (j P)=0) : 3 • P=0 := by
  simp only [h] at tr
  linear_combination (norm := module) tr

section Coordinates

variable {K : Type*} [Field K]

def ordValue (T s : K) : K := 2*(T*s-1)/(T-1)
def centreValue (T L x z : K) : K := -2*(1-T*x)*(1-T*z)/((T-1)*(1-T*L))
def abscissaCube (u : K) : K := u*(u-2)

theorem ordinate_product {T L : K} (hT : T ≠ 0) (h1 : T-1 ≠ 0) (hE : 1-T*L ≠ 0)
    (h2 : (2:K) ≠ 0) :
    let b := ordValue T L
    (2*T)*b*(-4/(T*b)) = -8 := by
  dsimp only
  have hb : ordValue T L ≠ 0 := by
    apply div_ne_zero _ h1
    exact mul_ne_zero h2 (sub_ne_zero.mpr (sub_ne_zero.mp hE).symm)
  have he : T*ordValue T L ≠ 0 := mul_ne_zero hT hb
  rw [show 2*T*ordValue T L=2*(T*ordValue T L) by ring, mul_assoc]
  field_simp [he]
  ring

theorem axial_ordinates {T L x z : K} (h1 : T-1 ≠ 0) (hE : 1-T*L ≠ 0)
    (hxz : x*z=L) :
    let v := ordValue T L
    let p := ordValue T x
    let q := ordValue T z
    p*q=v*centreValue T L x z ∧ p+q+((T-1)/2)*(p*q)=2+T*v := by
  dsimp only
  unfold ordValue centreValue
  constructor
  · field_simp [h1,hE]
    ring
  · rw [← hxz]
    by_cases h : (2:K)=0
    · simp [h]
    · field_simp [h1,h]
      ring

theorem axial_abscissa {T s : K} (h1 : T-1 ≠ 0) :
    abscissaCube (ordValue T s) = (4*T/(T-1)^2)*(1-s)*(1-T*s) := by
  unfold abscissaCube ordValue
  field_simp [h1]
  ring

theorem centre_abscissa {T L x z : K} (h1 : T-1 ≠ 0) (hE : 1-T*L ≠ 0)
    (hxz : x*z=L) :
    abscissaCube (centreValue T L x z) =
      (4*T/((T-1)^2*(1-T*L)^2))*(1-x)*(1-T*x)*(1-z)*(1-T*z) := by
  have hd := mul_ne_zero h1 hE
  have hj : centreValue T L x z-2 = -2*T*(1-x)*(1-z)/((T-1)*(1-T*L)) := by
    unfold centreValue
    apply mul_right_cancel₀ hd
    rw [sub_mul, div_mul_cancel₀ _ hd, div_mul_cancel₀ _ hd]
    linear_combination -2*T*(T-1)*hxz
  unfold abscissaCube
  rw [hj]
  unfold centreValue
  rw [div_mul_div_comm, ← pow_two ((T-1)*(1-T*L)), mul_pow (T-1) (1-T*L)]
  ring

theorem translate_abscissa {u : K} (hu : u-2 ≠ 0) :
    abscissaCube (-4/(u-2)) = (2/(u-2))^3*abscissaCube u := by
  unfold abscissaCube
  field_simp [hu]
  ring

theorem split_twist {c t X Y : K} (ht : t ≠ 0) (hc : t^3=c) :
    Y^2=X^3+c^2 ↔ (Y/c)^2=(X/t^2)^3+1 := by
  rw [←hc]
  simpa only [one_mul,one_pow] using
    (WholeSquareTieFibreTrace.remove_cube_twist (X:=X) (Y:=Y) (c:=1) ht)

theorem ordinate_recovery {T L x : K} (hT : T ≠ 0) (h1 : T-1 ≠ 0) (h2 : (2:K) ≠ 0) :
    T=(2*T-1+1)/2 ∧
      L=(1+(T-1)*ordValue T L/2)/T ∧ x=(1+(T-1)*ordValue T x/2)/T := by
  unfold ordValue
  exact ⟨by field_simp [h2]; ring, by field_simp [hT,h1,h2]; ring,
    by field_simp [hT,h1,h2]; ring⟩

end Coordinates

#print axioms index_four_shapes
#print axioms graph_only
#print axioms index_five_excludes
#print axioms vertical_at_rank_index
#print axioms two_overlaps_insufficient
#print axioms eisenstein_no_residue_two
#print axioms private_places_independent
#print axioms generic_degrees
#print axioms real_cm_relation
#print axioms fixed_quotient_three_torsion
#print axioms ordinate_product
#print axioms axial_ordinates
#print axioms axial_abscissa
#print axioms centre_abscissa
#print axioms translate_abscissa
#print axioms split_twist
#print axioms ordinate_recovery

end OMA.SemiMagicCubes.WholeSquareTieAnomalous
