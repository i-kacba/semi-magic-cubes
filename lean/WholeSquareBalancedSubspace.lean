import WholeSquareBalancedApprox
import WholeSquareShiftNinthTrace

/-! Eliminating the rational exceptional planes in the balanced approximation. -/
namespace OMA.SemiMagicCubes.WholeSquareBalancedSubspace
open WholeSquareHesseCusp (Scores)
open WholeSquareBalancedApprox (first second identities product_bound)

abbrev Plane := ℤ × ℤ × ℤ
def nonzero (a : Plane) := a.1≠0 ∨ a.2.1≠0 ∨ a.2.2≠0
def onPlane (a : Plane) (S r x : ℤ) := a.1*S+a.2.1*r+a.2.2*x=0
noncomputable def direction (α : ℝ) (k : ℤ) (a : Plane) : ℝ :=
  2*a.1+a.2.1*α+a.2.2*k/α

theorem direction_ne {α : ℝ} (ar : α^3=2) {k : ℤ} (kp : 0<k)
    {a : Plane} (nz : nonzero a) : direction α k a ≠ 0 := by
  have nc : ¬ CubeProgressions.CubeValue 2 := by
    rintro ⟨z,ze⟩
    exact fermatLastTheoremFor_iff_rat.mp fermatLastTheoremThree (1:ℚ) 1 z one_ne_zero one_ne_zero
      (by rintro rfl; norm_num at ze) (by linarith)
  obtain ⟨B,hp⟩ := WholeSquareShiftNinthTrace.cubic_basis nc (show α^3=((2:ℚ):ℝ) by simpa using ar)
  intro h
  have an : α≠0 := by rintro rfl; norm_num at ar
  dsimp only [direction] at h
  field_simp [an] at h
  have e : (((a.2.2*k:ℤ):ℚ):ℝ)+((2*a.1:ℤ):ℚ)*α+(a.2.1:ℚ)*α^2=0 := by
    push_cast; linear_combination h
  obtain ⟨z,x,y⟩ := WholeSquareShiftNinthTrace.unique_coefficients B hp e
  have z' : a.2.2*k=0 := by exact_mod_cast z
  have x' : 2*a.1=0 := by exact_mod_cast x
  have y' : a.2.1=0 := by exact_mod_cast y
  rcases nz with h|h|h
  · omega
  · exact h y'
  · exact h ((mul_eq_zero.mp z').resolve_right kp.ne')

/-- The finite rational-plane conclusion of the real Subspace Theorem,
written with an auxiliary height scale u and a saving theta^N >= u. -/
def PlaneCover (α : ℝ) (k : ℤ) : Prop :=
  ∀ (C : ℝ) (N : ℕ), 0<N → ∃ E : Finset Plane, (∀ a∈E, nonzero a) ∧
    ∀ (u S r x : ℤ) (θ : ℝ), 0<u → u≤S → (S:ℝ)≤C*u → |(r:ℝ)|≤C*u → |(x:ℝ)|≤C*u →
    1≤θ → (u:ℝ)≤θ^N →
    θ*|(S:ℝ)| * |(r:ℝ)/α-S/2| * |(r:ℝ)/α+α*x/k-S|≤C →
    ∃ a∈E, onPlane a S r x

theorem plane_bound {α : ℝ} (ap : 0<α) (ar : α^3=2) {k : ℤ} (kp : 0<k)
    (H : ℝ) {a : Plane} (nz : nonzero a) :
    ∃ M : ℤ, ∀ {S r x : ℤ}, onPlane a S r x →
      |(r:ℝ)/α-S/2|≤H → |(r:ℝ)/α+α*x/k-S|≤H → S≤M := by
  let B : ℝ := a.2.1
  let D : ℝ := a.2.2*k/α
  let F := direction α k a
  let J := |B*α-D|+|D|
  have fn : 0 < |F| := abs_pos.mpr (direction_ne ar kp nz)
  obtain ⟨M,hM⟩ := exists_int_gt (2*(J*H)/|F|)
  refine ⟨M,fun {S r x} pl l w => ?_⟩
  let L : ℝ := (r:ℝ)/α-S/2
  let W : ℝ := (r:ℝ)/α+α*x/k-S
  have eq : (S:ℝ)*F/2 = -((B*α-D)*L+D*W) := by
    have pe : (a.1:ℝ)*S+a.2.1*r+a.2.2*x=0 := by exact_mod_cast pl
    dsimp [B,D,F,direction,L,W]
    have kn : (k:ℝ)≠0 := by exact_mod_cast kp.ne'
    field_simp [ap.ne',kn]
    linear_combination 2*α^2*pe
  have val := congrArg abs eq
  rw [abs_div,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)] at val
  have mag : |(B*α-D)*L+D*W| ≤ |B*α-D| * H+|D| * H := (abs_add_le _ _).trans (by
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left l (abs_nonneg _))
      (mul_le_mul_of_nonneg_left w (abs_nonneg _)))
  have cap : |(S:ℝ)|≤2*(J*H)/|F| := (le_div_iff₀ fn).mpr (by dsimp [J]; linarith only [mag,val])
  exact_mod_cast ((le_abs_self (S:ℝ)).trans (cap.trans hM.le))

/-- The subspace input covers the triples on this strip with finitely many
rational planes. The resulting integer upper bound may be ineffective. -/
theorem bounded_strip {α : ℝ} (ar : α^3=2) (a1 : 1≤α) (a2 : α≤2) {k : ℤ}
    (kp : 0<k) (cover : PlaneCover α k) {N : ℕ} (np : 0<N) :
    ∃ B : ℤ, ∀ {u v p q r : ℤ} (θ : ℝ), Scores k u v p q r → v≤2*u →
      1≤θ → (u:ℝ)≤θ^N → θ*(1+(v:ℝ)-u)^2*u≤(p:ℝ)^3 → u≤B := by
  classical
  let C : ℝ := 420*(k:ℝ)^9+4+k
  let H : ℝ := 32*(k:ℝ)^6+2*(k:ℝ)^2+4*(k:ℝ)^3
  have K : (0:ℝ)<k := by exact_mod_cast kp
  have ap : 0<α := by linarith
  obtain ⟨E,valid,points⟩ := cover C N np
  choose M hM using fun a : E => plane_bound ap ar kp H (valid a.val a.property)
  refine ⟨∑ a : E, |M a|,fun {u v p q r} θ st near one ht prec => ?_⟩
  have pp := kp.trans st.kp'
  have qp := pp.trans_le st.pq
  have up := qp.trans st.qu
  have vp := up.trans_le st.uv
  have rp := vp.trans st.vr
  have UI : 1≤(u:ℝ) := by exact_mod_cast (show 1≤u by omega)
  have UR : 0<(u:ℝ) := by exact_mod_cast up
  have pr : p*q≤k*u := (mul_le_mul_iff_left₀ rp).mp (st.prod ▸
    mul_le_mul_of_nonneg_left st.vr.le (mul_pos kp up).le)
  have r2 : r<2*v := by
    apply (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).lt_iff_lt.mp
    nlinarith only [st.cubes,(Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)) st.kp',
      pow_le_pow_left₀ up.le st.uv 3,pow_pos qp 3,pow_pos vp 3]
  have C4 : 4≤C := by dsimp [C]; linarith only [pow_pos K 9,K]
  have Ck : (k:ℝ)≤C := by dsimp [C]; linarith only [pow_pos K 9]
  have C0 : 420*(k:ℝ)^9≤C := by dsimp [C]; linarith
  obtain ⟨el,prod⟩ := product_bound ar a1 a2 st near θ one prec
  let S : ℤ := u+v
  let L : ℝ := (r:ℝ)/α-S/2
  let W : ℝ := (r:ℝ)/α+α*(p*q:ℤ)/k-S
  have cf : first α u v r=L := by dsimp [first,L,S]; push_cast; ring
  have cs : second α k u v r ((p:ℝ)*q)=W := by dsimp [second,W,S]; push_cast; ring
  rw [cf] at el prod
  rw [cs] at prod
  have sm : u≤S := by dsimp [S]; omega
  have sh : (S:ℝ)≤C*u := by
    have le : S≤4*u := by dsimp [S]; omega
    exact (show (S:ℝ)≤4*u by exact_mod_cast le).trans (mul_le_mul_of_nonneg_right C4 UR.le)
  have rh : |(r:ℝ)|≤C*u := by
    rw [abs_of_pos (show (0:ℝ)<r by exact_mod_cast rp)]
    exact (show (r:ℝ)≤4*u by exact_mod_cast (show r≤4*u by omega)).trans (mul_le_mul_of_nonneg_right C4 UR.le)
  have xh : |((p*q:ℤ):ℝ)|≤C*u := by
    rw [abs_of_pos (show (0:ℝ)<(p*q:ℤ) by exact_mod_cast mul_pos pp qp)]
    exact (show ((p*q:ℤ):ℝ)≤k*u by exact_mod_cast pr).trans (mul_le_mul_of_nonneg_right Ck UR.le)
  obtain ⟨a,am,pl⟩ := points u S r (p*q) θ up sm sh rh xh one ht (by
    change θ*|(S:ℝ)| * |L| * |W|≤C
    simpa [S] using prod.trans C0)
  let h : ℝ := (v:ℝ)-u
  have hn : 0≤h := sub_nonneg.mpr (by exact_mod_cast st.uv)
  have hs : θ*(1+h)^2*u≤(p:ℝ)^3 := by convert prec using 1 <;> dsimp [h] <;> ring
  have el' : θ*(1+h)^2*|L|≤4*(k:ℝ)^3 := by convert el using 1 <;> dsimp [h] <;> ring
  have mp : 1≤θ*(1+h)^2 := by
    have h1 : 1≤(1+h)^2 := by nlinarith only [hn,sq_nonneg h]
    simpa only [one_mul] using mul_le_mul one h1 (by norm_num : (0:ℝ)≤1) (by linarith : 0≤θ)
  have lh : |L|≤4*(k:ℝ)^3 := by linarith only [mul_le_mul_of_nonneg_right mp (abs_nonneg L),el']
  have sp := pow_pos K 3
  have sq := pow_pos K 2
  have six := pow_pos K 6
  have LH : |L|≤H := lh.trans (by dsimp [H]; linarith)
  have p1 : 1≤(p:ℝ) := by exact_mod_cast (show 1≤p by omega)
  have p2 : (p:ℝ)^2≤k*u := by
    exact_mod_cast (show p^2≤k*u by simpa [pow_two] using (mul_le_mul_of_nonneg_left st.pq pp.le).trans pr)
  have h2 : h^2≤(k:ℝ)^2*u := by
    apply (mul_le_mul_iff_left₀ UR).mp
    have h0 : h^2≤θ*(1+h)^2 := by
      have hh := mul_le_mul_of_nonneg_right one (sq_nonneg (1+h))
      nlinarith only [hn,hh]
    have p4 := pow_le_pow_right₀ p1 (by decide : 3≤4)
    nlinarith only [mul_le_mul_of_nonneg_right h0 UR.le,hs,p4,
      pow_le_pow_left₀ (sq_nonneg (p:ℝ)) p2 2]
  have id := (identities ar K (show (k:ℝ)*u*v=(p:ℝ)*q*r by exact_mod_cast st.prod)
    (show (k:ℝ)^3+(u:ℝ)^3+(v:ℝ)^3=(p:ℝ)^3+(q:ℝ)^3+(r:ℝ)^3 by exact_mod_cast st.cubes)).2
  rw [cf,cs] at id
  let t : ℝ := (r:ℝ)/α
  have tp : 0<t := div_pos (by exact_mod_cast rp) ap
  have ut : (u:ℝ)≤2*t := by
    have e : t*α=(r:ℝ) := div_mul_cancel₀ _ ap.ne'
    linarith only [mul_le_mul_of_nonneg_left a2 tp.le,e,show (u:ℝ)≤r by exact_mod_cast (st.uv.trans st.vr.le)]
  have wabs : t*|W|≤L^2+h^2 := by
    change t*W=L^2-h^2/4 at id
    rw [←abs_of_pos tp,←abs_mul,id]
    apply abs_le.mpr
    constructor <;> nlinarith only [sq_nonneg L,sq_nonneg h]
  have WH : |W|≤H := by
    apply (mul_le_mul_iff_left₀ UR).mp
    have le : L^2≤16*(k:ℝ)^6 := by
      simpa only [sq_abs] using (show |L|^2≤16*(k:ℝ)^6 by
        nlinarith only [pow_le_pow_left₀ (abs_nonneg L) lh 2])
    dsimp [H]
    nlinarith only [mul_le_mul_of_nonneg_right ut (abs_nonneg W),wabs,h2,le,
      mul_le_mul_of_nonneg_left UI six.le,mul_nonneg sp.le UR.le]
  let i : E := ⟨a,am⟩
  exact sm.trans ((hM i pl LH WH).trans ((le_abs_self (M i)).trans
    (Finset.single_le_sum (f:=fun a : E => |M a|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))))

#print axioms bounded_strip

#print axioms direction_ne
#print axioms plane_bound
end OMA.SemiMagicCubes.WholeSquareBalancedSubspace
