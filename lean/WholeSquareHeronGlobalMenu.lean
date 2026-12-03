import WholeSquareHeronSexticMenu
import WholeSquareHeronFixedTwist
import WholeSquareRarityCornerProduct

/-! The finite-support and packet-list criteria on the physical integer squares. -/
namespace OMA.SemiMagicCubes.WholeSquareHeronGlobalMenu

open WholeSquareUnitaryCubes (I cubes disc third)
open WholeSquareUnitaryScale (ZTable rationalRoots reducedX joint inverseValue)
open WholeSquareHeronFixedTwist (Packet Model Allowed rowPacket)
open WholeSquareHeronSexticMenu (sixthPart liftScale activePrimes)
open WholeSquareRarityCornerProduct (Physical)

abbrev Square := {g : ZTable // PrimitiveRoots.Primitive g ∧ ∃ s : ℤ, Physical g s}

def raw (g : ZTable) : ℤ := WholeSquareHeronSexticMenu.D (fun i j => g i j ^ 3)

theorem raw_cast (g : ZTable) : (raw g : ℚ) = -disc (cubes (rationalRoots g)) := by
  simp [raw, WholeSquareHeronSexticMenu.D, WholeSquareUnitaryScaleLocal.localJ,
    WholeSquareUnitaryScaleLocal.corner, WholeSquareUnitaryScaleLocal.trace,
    WholeSquareUnitaryScaleLocal.pair, disc, WholeSquareUnitaryCubes.heron,
    WholeSquareUnitaryCubes.pairProduct, cubes, rationalRoots,
    WholeSquareUnitaryCubes.first, WholeSquareUnitaryCubes.second, third]
  ring

theorem raw_ne_zero (g : Square) : raw g.val ≠ 0 := by
  obtain ⟨_,h⟩ := g.property.2
  have nz (i j : I) : rationalRoots g.val i j ≠ 0 := by
    unfold rationalRoots
    exact_mod_cast (h.pos i j).ne'
  intro e
  have v := raw_cast g.val
  rw [e] at v
  exact WholeSquareUnitaryCubes.disc_ne_zero _ nz (by simpa using v)

noncomputable def signedPart (a : ℤ) : ℤ :=
  if a < 0 then -(sixthPart a.natAbs : ℤ) else (sixthPart a.natAbs : ℤ)

theorem signed_extraction {a : ℤ} (ha : a ≠ 0) :
    a = signedPart a * (liftScale a.natAbs : ℤ)^6 := by
  have h : (a.natAbs : ℤ) = (sixthPart a.natAbs : ℤ)*(liftScale a.natAbs : ℤ)^6 := by
    exact_mod_cast WholeSquareHeronSexticMenu.extract_sixth (Int.natAbs_ne_zero.mpr ha)
  rw [Int.natCast_natAbs] at h
  by_cases neg : a<0
  · rw [abs_of_neg neg] at h
    simp only [signedPart, if_pos neg, neg_mul]
    omega
  · simpa [signedPart,neg,abs_of_nonneg (le_of_not_gt neg)] using h

noncomputable def key (g : Square) := signedPart (raw g.val)

theorem model_at_key (g : Square) : ∃ m : Model (key g : ℚ), m.roots = g.val := by
  obtain ⟨s,h⟩ := g.property.2
  let a := raw g.val
  let u := liftScale a.natAbs
  have hn : a ≠ 0 := raw_ne_zero g
  have hx : a = key g * (u : ℤ)^6 := signed_extraction hn
  have up : 0 < u := by
    by_contra! h
    have hu : u=0 := by omega
    rw [hu] at hx
    exact hn (by simpa using hx)
  have he : disc (cubes (rationalRoots g.val)) = -(key g : ℚ)*(u:ℚ)^6 := by
    have hq : (raw g.val : ℚ) = (key g : ℚ)*(u:ℚ)^6 := by exact_mod_cast hx
    rw [raw_cast] at hq
    linear_combination -hq
  refine ⟨⟨g.val,u,h.pos,g.property.1,up,⟨(s:ℚ),?_,?_⟩,he⟩,rfl⟩
  · intro i
    unfold cubes rationalRoots
    exact_mod_cast h.rows i
  · intro j
    unfold cubes rationalRoots
    exact_mod_cast h.cols j

/-- A packet triple determines a candidate integer table by clearing the joint
denominator of the nine recovered fourth powers and taking two square roots. -/
def decode (p : I → Packet) (i j : I) : ℤ :=
  let v := inverseValue (fun r c => (p r c).1)
  let a : ℚ := (joint v : ℚ) * v (third i) (third j)
  (a.num.natAbs.sqrt.sqrt : ℤ)

theorem decode_packets {d : ℚ} (m : Model d) : decode (rowPacket m) = m.roots := by
  funext i j
  have flip (k : I) : third (third k) = k := by fin_cases k <;> decide
  have nz (r c : I) : rationalRoots m.roots r c ≠ 0 := by
    unfold rationalRoots
    exact_mod_cast (m.positive r c).ne'
  have us : (m.scale : ℚ) ≠ 0 := by exact_mod_cast m.scale_pos.ne'
  let x := reducedX (rationalRoots m.roots) m.scale
  have val : (joint (inverseValue x) : ℚ) * inverseValue x (third i) (third j) =
      ((m.roots i j : ℤ) : ℚ)^4 := by
    rw [WholeSquareUnitaryScale.inverse_joint _ m.primitive (fun r c => (m.positive r c).ne') m.scale_pos,
        WholeSquareUnitaryScale.inverse_physical _ nz us,flip,flip]
    simp only [rationalRoots, Nat.cast_pow]
    field_simp
  let q : ℚ := (joint (inverseValue x) : ℚ) * inverseValue x (third i) (third j)
  change (q.num.natAbs.sqrt.sqrt : ℤ) = m.roots i j
  have qeq : q = (((m.roots i j)^4 : ℤ) : ℚ) := by simpa only [Int.cast_pow] using val
  rw [qeq]
  have fourth (v : ℕ) : v^4=(v*v)*(v*v) := by ring
  simp [Int.natAbs_pow, fourth, abs_of_pos (m.positive i j)]

/-- This finite calculation needs actual packet coordinates for the classes
in the supplied list. Cardinality bounds for the packet sets do not suffice. -/
def candidates (D : Finset ℤ) (roster : ℤ → Finset Packet) : Finset ZTable :=
  D.biUnion fun d =>
    (Finset.univ : Finset (I → ↥(roster d))).image (fun f => decode (fun i => (f i).val))

theorem candidates_cover (D : Finset ℤ) (roster : ℤ → Finset Packet)
    (keys : ∀ g : Square, key g ∈ D)
    (covers : ∀ d ∈ D, ∀ p : Packet, Allowed (d : ℚ) p → p ∈ roster d)
    (g : Square) : g.val ∈ candidates D roster := by
  obtain ⟨m,hm⟩ := model_at_key g
  let f (i : I) : ↥(roster (key g)) :=
    ⟨rowPacket m i,covers _ (keys g) _ (WholeSquareHeronFixedTwist.row_packet_allowed m i)⟩
  exact Finset.mem_biUnion.mpr ⟨_,keys g,Finset.mem_image.mpr
    ⟨f,Finset.mem_univ _,(decode_packets m).trans hm⟩⟩

def cutoff (D : Finset ℤ) (roster : ℤ → Finset Packet) : ℕ :=
  (candidates D roster).sup fun t => (Finset.univ : Finset (I × I)).sup
    (fun ij => (t ij.1 ij.2).natAbs)

theorem explicit_cutoff (D : Finset ℤ) (roster : ℤ → Finset Packet)
    (keys : ∀ g : Square, key g ∈ D)
    (covers : ∀ d ∈ D, ∀ p : Packet, Allowed (d : ℚ) p → p ∈ roster d)
    (g : Square) (i j : I) : (g.val i j).natAbs ≤ cutoff D roster :=
  (Finset.le_sup (f := fun ij : I × I => (g.val ij.1 ij.2).natAbs)
    (Finset.mem_univ (i,j))).trans
      (Finset.le_sup (f := fun t : ZTable => (Finset.univ : Finset (I × I)).sup
        (fun ij => (t ij.1 ij.2).natAbs)) (candidates_cover D roster keys covers g))

/-- Every square is obtained from the stated finite packet lists. -/
theorem menu_count (D : Finset ℤ) (roster : ℤ → Finset Packet)
    (keys : ∀ g : Square, key g ∈ D)
    (covers : ∀ d ∈ D, ∀ p : Packet, Allowed (d : ℚ) p → p ∈ roster d) :
    Finite Square ∧ Nat.card Square ≤ ∑ d ∈ D, (roster d).card^3 := by
  classical
  let packed (g : Square) := (model_at_key g).choose
  let code (g : Square) : Σ d : ↥D, I → ↥(roster d.val) :=
    ⟨⟨key g,keys g⟩, fun r => ⟨rowPacket (packed g) r,covers _ (keys g) _
      (WholeSquareHeronFixedTwist.row_packet_allowed _ _)⟩⟩
  let read (c : Σ d : ↥D, I → ↥(roster d.val)) := decode (fun r => (c.2 r).val)
  have inv (g : Square) : read (code g) = g.val :=
    (decode_packets (packed g)).trans (model_at_key g).choose_spec
  have inj : Function.Injective code := fun g h e =>
    Subtype.ext ((inv g).symm.trans ((congrArg read e).trans (inv h)))
  refine ⟨Finite.of_injective code inj,(Nat.card_le_card_of_injective code inj).trans_eq ?_⟩
  rw [Nat.card_sigma]
  simp only [Nat.card_fun, Nat.card_fin, Nat.card_eq_finsetCard]
  exact Finset.sum_coe_sort D (fun d => (roster d).card^3)

/-- Only primes at least five with nonzero sextic digit need belong to T. -/
def Supported (T : Finset ℕ) (g : Square) := ∀ p ∈ activePrimes (raw g.val).natAbs, 5 ≤ p → p ∈ T

theorem support_to_menu (T : Finset ℕ) (ht : ∀ p ∈ T, 5 ≤ p)
    (cover : ∀ g : Square, Supported T g) :
    ∀ g : Square, key g ∈ Finset.Icc (-(6^5*(∏ p ∈ T, p)^5 : ℕ) : ℤ)
      ((6^5*(∏ p ∈ T, p)^5 : ℕ) : ℤ) := by
  intro g
  have bound := WholeSquareHeronSexticMenu.finite_menu_bound _ T ht (cover g)
  set b := 6^5*(∏ p ∈ T, p)^5
  have h : (sixthPart (raw g.val).natAbs : ℤ) ≤ (b:ℤ) := by exact_mod_cast bound
  simp only [Finset.mem_Icc,key,signedPart]
  split <;> constructor <;> omega

/-- The outstanding geometric packet-finiteness assumption is needed only
for those signed representatives actually attained by an integer square. -/
theorem finite_iff_tame_support
    (packetFinite : ∀ g : Square, {p : Packet | Allowed (key g : ℚ) p}.Finite) :
    Finite Square ↔ ∃ T : Finset ℕ, (∀ p ∈ T, 5 ≤ p) ∧ ∀ g : Square, Supported T g := by
  classical
  constructor
  · intro fin
    let _ : Fintype Square := Fintype.ofFinite Square
    let ps (g : Square) := (activePrimes (raw g.val).natAbs).filter (fun p => 5 ≤ p)
    refine ⟨Finset.univ.biUnion ps,?_,?_⟩
    · intro p hp
      obtain ⟨g,_,hg⟩ := Finset.mem_biUnion.mp hp
      exact (Finset.mem_filter.mp hg).2
    · intro g p hp h5
      exact Finset.mem_biUnion.mpr ⟨g,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hp,h5⟩⟩
  · rintro ⟨T,ht,cover⟩
    have finiteKeys : (Set.range key).Finite :=
      ((Finset.finite_toSet _)).subset (by rintro _ ⟨g,rfl⟩; exact support_to_menu T ht cover g)
    let D := finiteKeys.toFinset
    have mem (g : Square) : key g ∈ D := finiteKeys.mem_toFinset.mpr ⟨g,rfl⟩
    have pf (d : ℤ) (h : d ∈ D) : {p : Packet | Allowed (d : ℚ) p}.Finite := by
      obtain ⟨g,rfl⟩ := finiteKeys.mem_toFinset.mp h
      exact packetFinite g
    let roster (d : ℤ) := if h : d ∈ D then (pf d h).toFinset else ∅
    apply (menu_count D roster mem ?_).1
    intro d hd p hp
    simpa [roster,hd] using hp

#print axioms raw_cast
#print axioms raw_ne_zero
#print axioms signed_extraction
#print axioms model_at_key
#print axioms decode_packets
#print axioms candidates_cover
#print axioms explicit_cutoff
#print axioms menu_count
#print axioms support_to_menu
#print axioms finite_iff_tame_support

end OMA.SemiMagicCubes.WholeSquareHeronGlobalMenu
