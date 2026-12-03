import WholeSquareCanonicalAxialCutoff
import WholeSquareHesseCuspFiniteness

/-! Effective primitive root cutoff from the three anchored rectangle denominators
and the marked first vertical complement. -/
namespace OMA.SemiMagicCubes.WholeSquareHesseCuspMarked

open ResearchClaims WholeSquarePrimitiveFiniteness WholeSquareCanonicalAxialCutoff

private theorem product_bound {g : Grid ℤ} (hg : g ∈ candidates)
    (n d : Fin 4 → ℤ) (np : ∀ i, 0<n i) (nd : ∀ i, n i≤d i)
    (fr : ∀ i, n i*axes g i=d i*g 0 0) : (g 2 2)^3<2*(∏ i,d i)^3 := by
  let D := ∏ i,n i
  let rem (i : Fin 4) := ∏ j ∈ Finset.univ.erase i, n j
  have prod (i) : rem i*n i=D := Finset.prod_erase_mul _ _ (Finset.mem_univ i)
  have dp : 0<D := Finset.prod_pos fun i _ => np i
  have mx (i) : D*axes g i=(rem i*d i)*g 0 0 := by rw [←prod i,mul_assoc,fr,←mul_assoc]
  have dvd (i) : g 0 0∣D*axes g i := ⟨rem i*d i,(mx i).trans (mul_comm _ _)⟩
  have aa : g 0 0∣D*g 0 0 := dvd_mul_left _ _
  have bound : g 0 0≤D := Int.le_of_dvd dp (clear_axes hg
    (by intro j; fin_cases j; exact aa; exact dvd 0; exact dvd 1)
    (by intro j; fin_cases j; exact aa; exact dvd 2; exact dvd 3))
  have small (i : Fin 4) (ip : 0<axes g i) : axes g i≤∏ j,d j := by
    have mid : axes g i≤rem i*d i := by
      apply (mul_le_mul_iff_right₀ (hg.1.2.1 0 0)).mp
      simpa only [mul_comm (rem i*d i) (g 0 0)] using
        (mul_le_mul_of_nonneg_right bound ip.le).trans (mx i).le
    apply mid.trans
    rw [←Finset.prod_erase_mul (s:=Finset.univ) d (Finset.mem_univ i)]
    exact mul_le_mul_of_nonneg_right
      (Finset.prod_le_prod (fun j _ => (np j).le) (fun j _ => nd j)) ((np i).le.trans (nd i))
  have mono := (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).monotone
  have a := mono (small 1 (hg.1.2.1 0 2))
  have b := mono (small 3 (hg.1.2.1 2 0))
  change (g 0 2)^3≤(∏ i,d i)^3 at a
  change (g 2 0)^3≤(∏ i,d i)^3 at b
  linarith only [a,b,hg.1.2.2.2.2 2 2,pow_pos (hg.1.2.1 0 0) 3]

def invAxis (g : Grid ℤ) (i : Fin 4) : ℚ := (g 0 0 : ℚ)/(axes g i : ℚ)
def rect (g : Grid ℤ) (i j : Fin 3) : ℚ := (g 0 0 : ℚ)*g i j/((g i 0 : ℚ)*g 0 j)
def comp (q : ℚ) := 1-q^3
def marker (g : Grid ℤ) := comp (invAxis g 2)

private theorem div_bound {a b : ℚ} (bp : 0<b) (b1 : b≤1) :
    (a/b).den≤a.den*b.den := by
  rw [div_eq_mul_inv]
  apply (Nat.le_of_dvd (Nat.mul_pos a.den_pos (Rat.den_pos _)) (Rat.mul_den_dvd _ _)).trans
  apply Nat.mul_le_mul_left
  rw [Rat.den_inv_of_ne_zero bp.ne']
  have ni := Rat.num_le_denom_iff.mpr b1
  have pos := Rat.num_pos.mpr bp
  exact_mod_cast (show (b.num.natAbs:ℤ)≤b.den by simpa [Int.natCast_natAbs,abs_of_pos pos] using ni)

private theorem cden (q : ℚ) : (comp q).den = q.den^3 := by
  change ((1:ℤ)-q^3 : ℚ).den=_
  rw [Rat.intCast_sub_den,Rat.den_pow]

/-- Three rectangle denominators of size R and the marked denominator T suffice. -/
theorem effective_marked {g : Grid ℤ} (hg : g ∈ candidates) (R : ℕ)
    (r11 : (rect g 1 1).den≤R) (r12 : (rect g 1 2).den≤R) (r21 : (rect g 2 1).den≤R) :
    (g 2 2)^3 < 2*(R:ℤ)^12*((marker g).den:ℤ)^4 := by
  let w := invAxis g
  let t := marker g
  let L := comp (rect g 1 1)
  let M := comp (rect g 1 2)
  let N := comp (rect g 2 1)
  have ap (i : Fin 4) : 0<axes g i := by
    fin_cases i <;> first | exact hg.1.2.1 _ _
  have order (i : Fin 4) : g 0 0<axes g i := by
    fin_cases i
    · exact hg.1.2.2.1 _ (show (0:Fin 3)<1 by decide)
    · exact hg.1.2.2.1 _ (show (0:Fin 3)<2 by decide)
    · exact hg.1.2.2.2.1 _ (show (0:Fin 3)<1 by decide)
    · exact hg.1.2.2.2.1 _ (show (0:Fin 3)<2 by decide)
  have wp (i) : 0<w i := div_pos (by exact_mod_cast hg.1.2.1 0 0) (by exact_mod_cast ap i)
  have w1 (i) : w i<1 := (div_lt_one (by exact_mod_cast ap i : 0<(axes g i:ℚ))).mpr
    (by exact_mod_cast order i)
  have cp (i) : 0<comp (w i) := by
    dsimp [comp]; have h := (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)) (w1 i)
    norm_num at h; linarith
  have c1 (i) : comp (w i)≤1 := by dsimp [comp]; linarith only [pow_pos (wp i) 3]
  have fac (i j : Fin 3) :
      comp (rect g i j)=comp ((g 0 0:ℚ)/g i 0)*comp ((g 0 0:ℚ)/g 0 j) := by
    have eq : (g i j:ℚ)^3+(g 0 0:ℚ)^3=(g i 0:ℚ)^3+(g 0 j:ℚ)^3 := by exact_mod_cast hg.1.2.2.2.2 i j
    have nz (i j : Fin 3) : (g i j : ℚ)≠0 := by exact_mod_cast (hg.1.2.1 i j).ne'
    dsimp [comp,rect]; field_simp [nz]; linear_combination -(g 0 0 : ℚ)^3*eq
  have l : L=t*comp (w 0) := fac 1 1
  have m : M=t*comp (w 1) := fac 1 2
  have n : N=comp (w 3)*comp (w 0) := fac 2 1
  have tp : 0<t := cp 2
  have lp : 0<L := l ▸ mul_pos tp (cp 0)
  have l1 : L≤1 := by
    rw [l]
    change comp (w 2)*comp (w 0)≤1
    exact (mul_le_mul (c1 2) (c1 0) (cp 0).le zero_le_one).trans_eq (one_mul _)
  have wl : comp (w 0)=L/t := (eq_div_iff tp.ne').mpr (by rw [l,mul_comm])
  have wm : comp (w 1)=M/t := (eq_div_iff tp.ne').mpr (by rw [m,mul_comm])
  have wn : comp (w 3)=(N*t)/L := (eq_div_iff lp.ne').mpr (by rw [n,l]; ring)
  have cb {q : ℚ} (h : q.den≤R) : (comp q).den≤R^3 := (cden q) ▸ Nat.pow_le_pow_left h 3
  have b0 : (w 0).den^3≤R^3*t.den := by
    rw [←cden,wl]; exact (div_bound tp (c1 2)).trans (Nat.mul_le_mul_right _ (cb r11))
  have b1 : (w 1).den^3≤R^3*t.den := by
    rw [←cden,wm]; exact (div_bound tp (c1 2)).trans (Nat.mul_le_mul_right _ (cb r12))
  have b2 : (w 2).den^3=t.den := (cden _).symm
  have b3 : (w 3).den^3≤R^6*t.den := by
    rw [←cden,wn]
    calc _ ≤ (N*t).den*L.den := div_bound lp l1
         _ ≤ (N.den*t.den)*L.den := by
           gcongr; exact Nat.le_of_dvd (Nat.mul_pos N.den_pos t.den_pos) (Rat.mul_den_dvd N t)
         _ ≤ (R^3*t.den)*R^3 := Nat.mul_le_mul (Nat.mul_le_mul_right _ (cb r21)) (cb r11)
         _ = _ := by ring
  have comb : ((w 0).den*(w 1).den*(w 2).den*(w 3).den)^3≤R^12*t.den^4 := by
    simp only [mul_pow,b2]
    calc _ ≤ (R^3*t.den)*(R^3*t.den)*t.den*(R^6*t.den) := by gcongr
         _ = _ := by ring
  have fr (i) : (w i).num*axes g i=((w i).den:ℤ)*g 0 0 := by
    have r := Rat.num_div_den (w i)
    change ((w i).num:ℚ)/(w i).den=(g 0 0:ℚ)/axes g i at r
    have cross := (div_eq_div_iff (by exact_mod_cast (w i).den_ne_zero)
      (by exact_mod_cast (ap i).ne')).mp r
    exact_mod_cast (cross.trans (mul_comm _ _))
  have h := product_bound hg (fun i => (w i).num) (fun i => ((w i).den:ℤ))
    (fun i => Rat.num_pos.mpr (wp i)) (fun i => Rat.num_le_denom_iff.mpr (w1 i).le) fr
  rw [Fin.prod_univ_four] at h
  have bound : (((w 0).den:ℤ)*(w 1).den*(w 2).den*(w 3).den)^3≤(R:ℤ)^12*(t.den:ℤ)^4 := by exact_mod_cast comb
  change (g 2 2)^3<2*(R:ℤ)^12*(t.den:ℤ)^4
  linarith only [h,bound]

open WholeSquareHesseCusp WholeSquareCyclicGrowth
open WholeSquareCanonicalFibres (content)
open WholeSquareCanonicalCyclic (cycle trGrid)

/-- All three rectangle denominators are bounded by the reverse score. -/
theorem reverse_height {g : Grid ℤ} (hg : g ∈ candidates) :
    (g 2 2)^3 < 2*(score z g)^12*((marker g).den:ℤ)^4 := by
  have st := grid_scores hg
  have k := st.kp
  have pk := st.kp'
  have qu := st.qu
  have pq := st.pq
  have uv := st.uv
  have vr := st.vr
  have cap := top_score st
  dsimp only [smallerCycle,largerCycle] at qu uv vr
  let R := (score z g).natAbs
  have er : (R:ℤ)=score z g := Int.natAbs_of_nonneg (by omega)
  have rcap : score z g≤(R:ℤ) := er.ge
  have gn : (content g : ℚ)≠0 := by exact_mod_cast (WholeSquareCanonicalFibres.computed_budget hg).1.ne'
  have nz (i j : Fin 3) : (g i j : ℚ)≠0 := by exact_mod_cast (hg.1.2.1 i j).ne'
  obtain ⟨ea,eb,ec,ex,ey,_⟩ := scale_scores hg
  have bound (i j : Fin 3) (f h : Grid ℤ → ℤ)
      (eq : rect g i j=(f g:ℚ)/(h g:ℚ))
      (ef : f g=(content g : ℤ)^2*score f g)
      (eh : h g=(content g : ℤ)^2*score h g)
      (hp : 0<score h g) (hr : score h g≤(R:ℤ)) : (rect g i j).den≤R := by
    have hn : (score h g:ℚ)≠0 := by exact_mod_cast hp.ne'
    have rat : rect g i j=(score f g:ℚ)/(score h g:ℚ) := by
      rw [eq,ef,eh]; push_cast; field_simp [gn,hn]
    rw [rat,←Rat.divInt_eq_div]
    exact_mod_cast (Int.le_of_dvd hp (Rat.den_dvd _ _)).trans hr
  have h11 : (rect g 1 1).den≤R :=
    bound 1 1 a x (by dsimp [rect,a,x]; push_cast; field_simp [nz]) ea ex (by omega) (by omega)
  have h12 : (rect g 1 2).den≤R :=
    bound 1 2 y b (by dsimp [rect,y,b,cycle]; push_cast; field_simp [nz])
      ey eb (by omega) (by omega)
  have h21 : (rect g 2 1).den≤R :=
    bound 2 1 y c (by dsimp [rect,y,c,cycle,trGrid]; push_cast; field_simp [nz])
      ey ec (by omega) (by omega)
  simpa only [er] using effective_marked hg R h11 h12 h21

/-- The gap and the marked denominator directly control the primitive root height. -/
theorem grid_height {g : Grid ℤ} (hg : g ∈ candidates) :
    3^4*(splitGap g)^4*(g 2 2)^3 <
      2^13*(score a g)^4*(smallerCycle g)^16*((marker g).den:ℤ)^4 := by
  let k := score a g
  let u := smallerCycle g
  let v := largerCycle g
  let r := score z g
  let D := splitGap g
  let T : ℤ := (marker g).den
  have st := grid_scores hg
  have kp := st.kp
  have pp := kp.trans st.kp'
  have qp := pp.trans_le st.pq
  have up : 0<u := qp.trans st.qu
  have vp : 0<v := up.trans_le st.uv
  have rp : 0<r := vp.trans st.vr
  have tp : 0<T := by dsimp [T]; exact_mod_cast (marker g).den_pos
  have h : min (score x g) (score y g)*max (score x g) (score y g)=score x g*score y g := by
    rcases le_total (score x g) (score y g) with le|le <;>
      simp [min_eq_left le,max_eq_right le,min_eq_right le,max_eq_left le,mul_comm]
  have sg : 0<D ∧ 3*D*v^3<k*u^4 := by simpa only [D,splitGap,k,u,v,h] using split_gap st
  have rr : r<2*v := by
    let mono := Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)
    apply mono.lt_iff_lt.mp
    nlinarith only [st.cubes,mono st.kp',mono.monotone st.uv,pow_pos vp 3,pow_pos qp 3]
  have rc : r^12≤(2*v)^12 := pow_le_pow_left₀ rp.le rr.le 12
  have rat : (g 2 2)^3<2*r^12*T^4 := reverse_height hg
  have zu : (g 2 2)^3<2*(2*v)^12*T^4 := rat.trans_le (by gcongr)
  have dp := sg.1
  have power := pow_lt_pow_left₀ sg.2 (by positivity) (show 4≠0 by decide)
  change 3^4*D^4*(g 2 2)^3 < 2^13*k^4*u^16*T^4
  calc _ < 3^4*D^4*(2*(2*v)^12*T^4) := mul_lt_mul_of_pos_left zu (by positivity)
       _ = (3*D*v^3)^4*(2^13*T^4) := by ring
       _ < (k*u^4)^4*(2^13*T^4) := mul_lt_mul_of_pos_right power (by positivity)
       _ = _ := by ring

/-- A single effective sufficient condition valid also for growing identity score. -/
theorem effective_global {g : Grid ℤ} (hg : g ∈ candidates) (B : ℤ)
    (cond : (score a g)^4*(max (score a g) (splitGap g))^1536*((marker g).den:ℤ)^4
      ≤ B*(splitGap g)^4*(g 2 2)^2) :
    81*(g 2 2)<8192*cutoff^16*B := by
  let t := max (score a g) (splitGap g)
  have st := grid_scores hg
  have up := ((st.kp.trans st.kp').trans_le st.pq).trans st.qu
  have ub : smallerCycle g≤cutoff*t^96 := (grid_cutoff hg).1
  have pow := pow_le_pow_left₀ up.le ub 16
  have multiply := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left pow (show 0≤(score a g)^4 by positivity))
    (show 0≤((marker g).den:ℤ)^4 by positivity)
  have est := grid_height hg
  have dp : 0<splitGap g := by
    have d := (split_gap st).1
    unfold splitGap
    rcases le_total (score x g) (score y g) with le|le <;>
      simpa only [min_eq_left le,max_eq_right le,min_eq_right le,max_eq_left le,mul_comm (score y g)] using d
  apply (mul_lt_mul_iff_left₀ (show 0<(splitGap g)^4*(g 2 2)^2 by
    have := hg.1.2.1 2 2; positivity)).mp
  change (score a g)^4*t^1536*((marker g).den:ℤ)^4 ≤ _ at cond
  dsimp only [t] at multiply cond
  nlinarith only [est, mul_le_mul_of_nonneg_left multiply (show (0:ℤ)≤2^13 by decide),
    mul_le_mul_of_nonneg_left cond (show (0:ℤ)≤8192*cutoff^16 by positivity)]

#print axioms effective_marked
#print axioms reverse_height
#print axioms effective_global
#print axioms grid_height
end OMA.SemiMagicCubes.WholeSquareHesseCuspMarked
