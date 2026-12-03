import WitnessCubeClassJoinCertified

/-! Complete lookup and exact transport from the catalogue to a rational gap. -/

namespace OMA.WitnessReverseHole

open OMA.WitnessCubeClassJoin
open OMA.WitnessCubeClassJoin.Certified (groups source_group all_checked key_order)

def integralGap (d : ℚ) : ℕ := d.num.natAbs*d.den^2

theorem integral_gap_cast {d : ℚ} (hd : 0<d) :
    (integralGap d:ℚ)=d*(d.den:ℚ)^3 := by
  have hn : (0:ℚ)<d.den := by exact_mod_cast d.den_pos
  have hnum := (div_eq_iff hn.ne').mp (Rat.num_div_den d)
  have hn' : 0<d.num := by exact_mod_cast (hnum ▸ mul_pos hd hn)
  have e : (d.num.natAbs:ℚ)=d.num := by rw [← Int.cast_natCast,Int.natAbs_of_nonneg hn'.le]
  unfold integralGap
  push_cast
  rw [e,hnum]
  ring

def groupFor (d : ℚ) : Option Group :=
  let k := keyOf (integralGap d)
  groups.find? (fun g => g.key==k)

theorem group_lookup {d : ℚ} (hd : 0<d) {g : Group} (hg : g ∈ groups) {s : ℚ}
    (hs : 0<s) (hG : 0<g.gap) (he : (g.gap:ℚ)*s^3=d) : groupFor d=some g := by
  have hp : (0:ℚ)<d.den := by exact_mod_cast d.den_pos
  have hc : 0 < integralGap d := by
    exact_mod_cast (show (0:ℚ) < integralGap d from integral_gap_cast hd ▸ mul_pos hd (pow_pos hp 3))
  have same : SameClass g.gap (integralGap d) := by
    refine ⟨s*(d.den:ℚ),mul_pos hs hp,?_⟩
    rw [integral_gap_cast hd, mul_pow, ← mul_assoc,he]
  have sig := class_signature hG.ne' hc.ne' same
  have vg := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp all_checked _ hg)).1
  have kg : g.key = keyOf (integralGap d) := by rw [key_of_valid vg,keyOf,keyOf,sig]
  have top : (g.key==keyOf (integralGap d))=true := beq_iff_eq.mpr kg
  unfold groupFor
  dsimp only
  cases h : groups.find? (fun a => a.key==keyOf (integralGap d)) with
  | none => exact ((List.find?_eq_none.mp h) g hg top).elim
  | some a =>
    have ea₀ : (a.key==keyOf (integralGap d))=true := List.find?_some (p := fun v : Group => v.key==keyOf (integralGap d)) h
    have ea := beq_iff_eq.mp ea₀
    have eq := List.inj_on_of_nodup_map key_order.nodup (List.mem_of_find?_eq_some h) hg (ea.trans kg.symm)
    exact congrArg some eq

def scaleFor (D : ℕ) (d : ℚ) : Option ℚ :=
  let s := root (d/(D:ℚ))
  if 0<s ∧ (D:ℚ)*s^3=d then some s else none

theorem scale_lookup {d s : ℚ} {D : ℕ} (hD : 0<D) (hs : 0<s)
    (he : (D:ℚ)*s^3=d) : scaleFor D d=some s := by
  have hn : (D:ℚ)≠0 := by exact_mod_cast hD.ne'
  have e : s^3=d/(D:ℚ) := (eq_div_iff hn).mpr (by simpa only [mul_comm] using he)
  unfold scaleFor
  rw [← e,root_of_positive_cube hs,if_pos ⟨hs,he⟩]

def catalogue (d : ℚ) : Option (Group × ℚ) := do
  let g ← groupFor d
  let s ← scaleFor g.gap d
  pure (g,s)

def scalePoint (s : ℚ) (p : Point) : Point := (s*p.1,s*p.2)

def cataloguePoints (d : ℚ) : List Point :=
  match catalogue d with
  | none => []
  | some (g,s) => (points g).map (scalePoint s)

def catalogueOffsets (d : ℚ) : List ℚ :=
  match catalogue d with
  | none => []
  | some (g,s) => (existing g).map (fun c => s^3*c.2)

theorem represents_mark {m : Mark} (hm : m ∈ archive) {d s : ℚ} (hd : 0<d) (hs : 0<s)
    (he : (m.gap:ℚ)*s^3=d) :
    ∃ g ∈ groups, ∃ u ∈ g.members, ∃ a : ℚ, u.mark=m ∧ catalogue d=some (g,a) ∧ a*u.scale=s := by
  obtain ⟨g,hg,u,hu,e⟩ := source_group hm
  have vg := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp all_checked _ hg)).1
  obtain ⟨_,hg₀,hu₀,eu⟩ := scales_of_valid vg hu
  let a := s/u.scale
  have ha : 0<a := div_pos hs hu₀
  have ea : a*u.scale=s := div_mul_cancel₀ _ hu₀.ne'
  have hscale : (g.gap:ℚ)*a^3=d := by
    rw [← eu,e,mul_assoc,← mul_pow,mul_comm u.scale,ea,he]
  refine ⟨g,hg,u,hu,a,e,?_,ea⟩
  simp [catalogue,group_lookup hd hg ha hg₀ hscale,scale_lookup hg₀ ha hscale]

theorem all_catalogue_points {m : Mark} (hm : m ∈ archive) {d s : ℚ} (hd : 0<d) (hs : 0<s)
    (he : (m.gap:ℚ)*s^3=d) : scalePoint s (m.y,m.x) ∈ cataloguePoints d := by
  obtain ⟨g,_,u,hu,a,eu,eg,ea⟩ := represents_mark hm hd hs he
  unfold cataloguePoints
  rw [eg]
  refine List.mem_map.mpr ⟨scaled u,List.mem_eraseDups.mpr (List.mem_map.mpr ⟨u,hu,rfl⟩),?_⟩
  simp only [scalePoint,scaled,eu,← mul_assoc,ea]

theorem all_catalogue_offsets {m : Mark} (hm : m ∈ archive) {d s : ℚ} (hd : 0<d) (hs : 0<s)
    (he : (m.gap:ℚ)*s^3=d) {z : ℕ} (hz : m.z=some z) :
    (s*z)^3-(s*m.x)^3 ∈ catalogueOffsets d := by
  obtain ⟨g,_,u,hu,a,eu,eg,ea⟩ := represents_mark hm hd hs he
  unfold catalogueOffsets
  rw [eg]
  have hp : (scaled u,u.scale*z) ∈ profiles g := by
    refine List.mem_eraseDups.mpr (List.mem_filterMap.mpr ⟨u,hu,?_⟩)
    simp [profile,eu,hz]
  refine List.mem_map.mpr ⟨(scaled u,offset (scaled u) (u.scale*z)),
    List.mem_map.mpr ⟨_,hp,rfl⟩,?_⟩
  simp only [offset,scaled,eu]
  calc
    _ = (a*(u.scale*z))^3-(a*(u.scale*m.x))^3 := by ring
    _ = _ := by simp only [← mul_assoc,ea]

end OMA.WitnessReverseHole

#print axioms OMA.WitnessReverseHole.integral_gap_cast
#print axioms OMA.WitnessReverseHole.group_lookup
#print axioms OMA.WitnessReverseHole.scale_lookup
#print axioms OMA.WitnessReverseHole.represents_mark
#print axioms OMA.WitnessReverseHole.all_catalogue_points
#print axioms OMA.WitnessReverseHole.all_catalogue_offsets
