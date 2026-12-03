import Scale133GenusTwoLocalLift
import Scale133GenusTwoLocalHeight

/-! Covered prime products from the level-128 row sieve. -/

namespace OMA.SemiMagicCubes.Scale133Local

private theorem coeff3517 {a b c w i j : ℕ} (e : sieve3517.Rep128 a b c w i j) :
    decode3517 (sieve3517.pair128 (rowMark (a:ZMod 3517) b c w))=((i:ZMod 128),(j:ZMod 128)) := by
  rw [Sieve.tags128 valid3517 shifted3517 e]
  have ea : sieve3517.pair128 knownA=(89,119) := by decide +kernel
  have eb : sieve3517.pair128 knownB=(59,106) := by decide +kernel
  rw [ea,eb]
  have unit : (101*(106*89-59*119):ZMod 128)=1 := by decide +kernel
  apply Prod.ext
  · change 101*(106*(i • (89:ZMod 128)+j • 59)-59*(i • 119+j • 106))=i
    simp only [nsmul_eq_mul]
    calc _ = (101*(106*89-59*119):ZMod 128)*i := by ring
         _ = _ := by rw [unit,one_mul]
  · change 101*(89*(i • (119:ZMod 128)+j • 106)-119*(i • 89+j • 59))=j
    simp only [nsmul_eq_mul]
    calc _ = (101*(106*89-59*119):ZMod 128)*j := by ring
         _ = _ := by rw [unit,one_mul]

/-- At 3517 each of the three admissible mod-64 classes has just one mod-128 lift. -/
theorem row_classes128 {a b c w i j : ℕ} (bg : b^3=a^3+152551*w^3)
    (cg : c^3=a^3+8727992*w^3) (hi : i<128) (hj : j<128)
    (small : CommonRep a b c w (i%64) (j%64)) (big : sieve3517.Rep128 a b c w i j) : Three i j := by
  have old := row_classes64 bg cg (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) small
  have h := Sieve.passWith valid3517 (by decide +kernel : pass3517 .infinity=true) rows3517 bg cg
  simp only [pass3517,coeff3517 big,ZMod.val_natCast,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj,
    decide_eq_true_eq] at h
  exact h old

/-- With the extra bit at 1213 the first affine class fixes its abscissa there as well. -/
theorem branchA1213 {a b c w : ℕ} (bg : b^3=a^3+152551*w^3) (cg : c^3=a^3+8727992*w^3)
    (big : sieve1213.Rep128 a b c w 1 0) : 103*a*b ≡ 660*c*w [MOD 1213] := by
  have h := Sieve.passWith valid1213 (by decide +kernel : pass1213 .infinity=true) rows1213 bg cg
  apply Sieve.abscissa_modEq (s:=(24:ZMod 1213)^3) (by decide)
  apply of_decide_eq_true h
  simpa only [one_nsmul,zero_nsmul,add_zero] using Sieve.tags128 valid1213 shifted1213 big

private theorem reduce128 {G : Type*} [AddCommGroup G] {R A B Q : G} {i j : ℕ}
    (e : R=i • A+j • B+(128:ℕ) • Q) :
    ∃ U, R=(i%64) • A+(j%64) • B+(64:ℕ) • U := by
  have split (t : ℕ) (X : G) : t • X=(t%64) • X+(64:ℕ) • ((t/64) • X) := by
    calc t • X = (t%64+64*(t/64)) • X := congrArg (· • X) (Nat.mod_add_div t 64).symm
         _ = _ := by rw [add_nsmul,←smul_smul]
  have d : (128:ℕ) • Q=(64:ℕ) • ((2:ℕ) • Q) := by rw [smul_smul]; rfl
  exact ⟨(i/64) • A+(j/64) • B+(2:ℕ) • Q,by rw [e,split i A,split j B,d]; simp only [nsmul_add]; abel⟩

theorem weakening128 {p : ℕ} [Fact p.Prime] {S : Sieve p} {a b c w i j : ℕ}
    (rep : S.Rep128 a b c w i j) : S.RepRow a b c w (i%64) (j%64) := by
  intro t ht; obtain ⟨R,A,B,Q,hr,ha,hb,e⟩ := rep t ht
  obtain ⟨U,u⟩ := reduce128 e; exact ⟨R,A,B,U,hr,ha,hb,u⟩

private theorem maps128 {G : Type*} [AddCommGroup G] {R A B Q : G} {i j a b c w : ℕ}
    {p : ℕ} [Fact p.Prime] {S : Sieve p} (e : R=i • A+j • B+(128:ℕ) • Q)
    (maps : Specializes R A B S a b c w) : S.Rep128 a b c w i j := by
  intro t ht; obtain ⟨f,hr,ha,hb⟩ := maps t ht
  exact ⟨f R,f A,f B,f Q,hr,ha,hb,by rw [e]; simp⟩

/-- Simultaneous finite representations supplied by the common global class at level 128. -/
def Common128 (a b c w i j : ℕ) := CommonRep a b c w (i%64) (j%64) ∧
  sieve1213.Rep128 a b c w i j ∧ sieve3517.Rep128 a b c w i j

theorem common128_from_upper {G : Type*} [AddCommGroup G] {R A B : G} {a b c w : ℕ}
    (upper : Nonempty ((G ⧸ twice G) ↪ Fin 4))
    (f : Specializes R A B sieve571 a b c w) (g : Specializes R A B sieve1213 a b c w)
    (h : Specializes R A B sieve1321 a b c w) (k : Specializes R A B sieve1741 a b c w)
    (l : Specializes R A B sieve3517 a b c w) : ∃ i j : Fin 128, Common128 a b c w i j := by
  obtain ⟨i,j,Q,e⟩ := lift_span (span_of_upper_bound upper h) 7 R
  change R=i.val • A+j.val • B+128 • Q at e
  exact ⟨i,j,⟨weakening128 (maps128 e f),weakening128 (maps128 e h),weakening128 (maps128 e k)⟩,
    maps128 e g,maps128 e l⟩

#print axioms row_classes128
#print axioms branchA1213
#print axioms weakening128
#print axioms common128_from_upper


theorem single_odd3517 : sieve3517.allowed 1 3=true := by decide +kernel

#print axioms single_odd3517

open Scale133GenusTwo

abbrev affine128 : ℕ := 5602358111542351
def residualA := firstModulus/affine128
def residualB := secondModulus/affine128

private theorem merge_affine {x y : ℕ} (a : x ≡ y [MOD 1313220631]) (b : x ≡ y [MOD 1213])
    (c : x ≡ y [MOD 3517]) : x ≡ y [MOD affine128] :=
  (Nat.modEq_and_modEq_iff_modEq_mul (m:=1313220631) (n:=1213*3517) (by decide +kernel)).mp
    ⟨a,(Nat.modEq_and_modEq_iff_modEq_mul (by decide +kernel : Nat.Coprime 1213 3517)).mp ⟨b,c⟩⟩

theorem affineA128 {a b c w : ℕ} (bg : b^3=a^3+152551*w^3) (cg : c^3=a^3+8727992*w^3)
    (r : Common128 a b c w 1 0) : 103*a*b ≡ 660*c*w [MOD affine128] :=
  merge_affine (localA_product bg cg r.1) (branchA1213 bg cg r.2.1)
    (Sieve.branchA valid3517 bg cg (weakening128 r.2.2) (by decide) (by decide))

theorem affineB128 {a b c w : ℕ} (bg : b^3=a^3+152551*w^3) (cg : c^3=a^3+8727992*w^3)
    (r : Common128 a b c w 0 1) : 1857*a*b ≡ 20470*c*w [MOD affine128] :=
  merge_affine (localB_product bg cg r.1)
    (Sieve.branchB valid1213 bg cg (weakening128 r.2.1) (by decide) (by decide))
    (Sieve.branchB valid3517 bg cg (weakening128 r.2.2) (by decide) (by decide))

theorem row_congruences128 {a b c w : ℕ} (bg : b^3=a^3+152551*w^3) (cg : c^3=a^3+8727992*w^3)
    (global : ∃ i j : Fin 128, Common128 a b c w i j) :
    1321∣w ∨ 103*a*b ≡ 660*c*w [MOD affine128] ∨ 1857*a*b ≡ 20470*c*w [MOD affine128] := by
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩,r⟩ := global
  change Common128 a b c w i j at r
  rcases row_classes128 bg cg hi hj r.1 r.2.2 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inl (Sieve.branchO valid1321 bg cg r.1.2.1 (by decide))
  · exact Or.inr (Or.inl (affineA128 bg cg r))
  · exact Or.inr (Or.inr (affineB128 bg cg r))

private theorem separation_dvd {a b c w D U : ℕ} (h : D*a*b ≡ U*c*w [MOD affine128]) :
    affine128∣abscissaSeparation a b c w D U := by
  unfold abscissaSeparation
  rcases le_total (D*a*b) (U*c*w) with l|l
  · rw [max_eq_right l,min_eq_left l]; exact h.dvd'
  · rw [max_eq_left l,min_eq_right l]; exact h.symm.dvd'

theorem residual_products :
    infinityModulus=1321*remainingO ∧ Nat.Coprime 1321 remainingO ∧
    firstModulus=affine128*residualA ∧ affine128.Coprime residualA ∧
    secondModulus=affine128*residualB ∧ affine128.Coprime residualB := by decide +kernel

/-- The remaining divisors have 51, 84 and 85 distinct prime factors. -/
theorem height128 {a b c w : ℕ} (hw : 0<w)
    (bg : b^3=a^3+152551*w^3) (cg : c^3=a^3+8727992*w^3)
    (newA : a^3≠13824*w^3) (newB : 27*a^3≠1520875*w^3)
    (global : ∃ i j : Fin 128, Common128 a b c w i j)
    (o : Common128 a b c w 0 0 → remainingO∣w)
    (u : Common128 a b c w 1 0 → residualA∣abscissaSeparation a b c w 103 660)
    (v : Common128 a b c w 0 1 → residualB∣abscissaSeparation a b c w 1857 20470) :
    10^183 < w := by
  obtain ⟨dA,dB⟩ := separations_of_unknown hw bg cg newA newB
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩,r⟩ := global
  change Common128 a b c w i j at r
  obtain ⟨eO,o',eA,u',eB,v'⟩ := residual_products
  apply height_from_marked_certificate hw bg cg dA dB
  rcases row_classes128 bg cg hi hj r.1 r.2.2 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [eO]; exact Or.inl (o'.mul_dvd_of_dvd_of_dvd (Sieve.branchO valid1321 bg cg r.1.2.1 (by decide)) (o r))
  · rw [eA]; exact Or.inr (Or.inl (u'.mul_dvd_of_dvd_of_dvd (separation_dvd (affineA128 bg cg r)) (u r)))
  · rw [eB]; exact Or.inr (Or.inr (v'.mul_dvd_of_dvd_of_dvd (separation_dvd (affineB128 bg cg r)) (v r)))

private theorem known_local {p : ℕ} [Fact p.Prime] {S : Sieve p} (v : S.Valid)
    (torsion : add S.k (add S.k (some (0,S.k)) (some (0,S.k))) (some (0,S.k))=none) :
    S.Rep128 1 1 1 0 0 0 ∧ S.Rep128 24 55 206 1 1 0 ∧ S.Rep128 115 178 619 3 0 1 := by
  have points (t : ZMod p) (ht : t∈[S.tau₁,S.tau₂]) :
      ∃ I A B : (curve S.k).Point, raw I=some (0,S.k) ∧ (3:ℕ) • I=0 ∧
        raw A=project S.k t knownA ∧ raw B=project S.k t knownB := by
    have t₃ : t^3=152551 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
      rcases ht with rfl|rfl; exacts [v.roots.1,v.roots.2.1]
    obtain ⟨I,hI⟩ := local_point v (a:=1) (b:=1) (c:=1) (w:=0) t₃ (by simp) (by simp)
    obtain ⟨A,hA⟩ := local_point v (a:=24) (b:=55) (c:=206) (w:=1) t₃ (by norm_num) (by norm_num)
    obtain ⟨B,hB⟩ := local_point v (a:=115) (b:=178) (c:=619) (w:=3) t₃ (by norm_num) (by norm_num)
    rw [v.knownRowA] at hA; rw [v.knownRowB] at hB
    have i : raw I=some (0,S.k) := by simpa [rowMark,project] using hI
    refine ⟨I,A,B,i,?_,hA,hB⟩
    apply raw_injective
    rw [show (3:ℕ)=2+1 by decide,succ_nsmul,two_nsmul,raw_add,raw_add,i]
    exact torsion
  refine ⟨?_,?_,?_⟩
  · intro t ht; obtain ⟨I,A,B,i,h,ha,hb⟩ := points t ht
    refine ⟨I,A,B,(2:ℕ) • I,by simpa [rowMark,project] using i,ha,hb,?_⟩
    simp only [zero_nsmul,zero_add]
    calc I = (3*85+1:ℕ) • I := by rw [add_nsmul,mul_nsmul,h]; simp
         _ = (128:ℕ) • ((2:ℕ) • I) := by rw [smul_smul]; rfl
  · intro t ht; obtain ⟨_,A,B,_,_,ha,hb⟩ := points t ht
    exact ⟨A,A,B,0,by simpa only [Nat.cast_ofNat,Nat.cast_one,v.knownRowA] using ha,ha,hb,by simp⟩
  · intro t ht; obtain ⟨_,A,B,_,_,ha,hb⟩ := points t ht
    exact ⟨B,A,B,0,by simpa only [Nat.cast_ofNat,v.knownRowB] using hb,ha,hb,by simp⟩

/-- The three simultaneous classes have representatives: a projective point at infinity
and the two known affine rows. -/
theorem marked_realized : Common128 1 1 1 0 0 0 ∧ Common128 24 55 206 1 1 0 ∧
    Common128 115 178 619 3 0 1 := by
  obtain ⟨o₁,a₁,b₁⟩ := known_local valid571 (by decide +kernel)
  obtain ⟨o₂,a₂,b₂⟩ := known_local valid1213 (by decide +kernel)
  obtain ⟨o₃,a₃,b₃⟩ := known_local valid1321 (by decide +kernel)
  obtain ⟨o₄,a₄,b₄⟩ := known_local valid1741 (by decide +kernel)
  obtain ⟨o₅,a₅,b₅⟩ := known_local valid3517 (by decide +kernel)
  exact ⟨⟨⟨weakening128 o₁,weakening128 o₃,weakening128 o₄⟩,o₂,o₅⟩,
    ⟨⟨weakening128 a₁,weakening128 a₃,weakening128 a₄⟩,a₂,a₅⟩,
    ⟨⟨weakening128 b₁,weakening128 b₃,weakening128 b₄⟩,b₂,b₅⟩⟩

#print axioms marked_realized

#print axioms row_congruences128
#print axioms residual_products
#print axioms height128

end OMA.SemiMagicCubes.Scale133Local
