import WitnessTaxicabGraphBlock210
import WitnessTaxicabGraphBlock211
import WitnessTaxicabGraphBlock212
import WitnessTaxicabGraphBlock310
import WitnessTaxicabGraphBlock311
import WitnessTaxicabGraphBlock312
import WitnessTaxicabGraphBlock320
import WitnessTaxicabGraphBlock321
import WitnessTaxicabGraphBlock322
import WitnessTaxicabGraphBlock410
import WitnessTaxicabGraphBlock411
import WitnessTaxicabGraphBlock412
import WitnessTaxicabGraphBlock430
import WitnessTaxicabGraphBlock431
import WitnessTaxicabGraphBlock432

/-! Exact finite coverage and exclusion of a four-rectangle join. -/

namespace OMA.WitnessTaxicabGraph

def parameterList : List Parameter :=
  lambdas.flatMap (fun mn => pBlocks.flatMap (onBlock mn.1 mn.2))

theorem pBlocks_exact {p : ℕ} : p ∈ pBlocks.flatten ↔ 1≤p ∧ p≤12 := by
  simp [pBlocks]
  omega

theorem parameterList_exact {a : Parameter} : a ∈ parameterList ↔ domain a := by
  simp only [parameterList,List.mem_flatMap,domain,List.mem_flatten]
  constructor
  · rintro ⟨⟨m,n⟩,hm,ps,hs,ha⟩
    obtain ⟨rfl,rfl,hp,hq⟩ := mem_block.mp ha
    exact ⟨hm,⟨ps,hs,hp⟩,hq⟩
  · rintro ⟨hm,⟨ps,hs,hp⟩,hq⟩
    exact ⟨(a.m,a.n),hm,ps,hs,mem_block.mpr ⟨rfl,rfl,hp,hq⟩⟩

theorem enumeration_counts :
    parameterList.length=915 ∧
      (parameterList.flatMap rectangles).length=890 ∧
      ((parameterList.flatMap rectangles).flatMap arcs).length=7120 := by
  simp only [parameterList,lambdas,pBlocks,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,List.flatMap_append,List.length_append]
  refine ⟨?_,?_,?_⟩
  · rw [check210.1,check211.1,check212.1,check310.1,check311.1,check312.1,
      check320.1,check321.1,check322.1,check410.1,check411.1,check412.1,
      check430.1,check431.1,check432.1]
  · rw [check210.2.1,check211.2.1,check212.2.1,check310.2.1,check311.2.1,check312.2.1,
      check320.2.1,check321.2.1,check322.2.1,check410.2.1,check411.2.1,check412.2.1,
      check430.2.1,check431.2.1,check432.2.1]
  · rw [check210.2.2.1,check211.2.2.1,check212.2.2.1,check310.2.2.1,check311.2.2.1,
      check312.2.2.1,check320.2.2.1,check321.2.2.1,check322.2.2.1,check410.2.2.1,
      check411.2.2.1,check412.2.2.1,check430.2.2.1,check431.2.2.1,check432.2.2.1]

private theorem pair_in_block {m n : ℕ} {ps : List ℕ}
    (hm : (m,n) ∈ lambdas) (hp : ps ∈ pBlocks)
    {a : Parameter} (ha : a ∈ onBlock m n ps) {q : Arc} (hq : q ∈ generated a) :
    accepted table (encode q)=true := by
  simp only [lambdas,List.mem_cons,List.mem_nil_iff,or_false,Prod.mk.injEq] at hm
  simp only [pBlocks,List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases hp with rfl | rfl | rfl
  all_goals first
    | exact covered_by_block check210 ha hq
    | exact covered_by_block check211 ha hq
    | exact covered_by_block check212 ha hq
    | exact covered_by_block check310 ha hq
    | exact covered_by_block check311 ha hq
    | exact covered_by_block check312 ha hq
    | exact covered_by_block check320 ha hq
    | exact covered_by_block check321 ha hq
    | exact covered_by_block check322 ha hq
    | exact covered_by_block check410 ha hq
    | exact covered_by_block check411 ha hq
    | exact covered_by_block check412 ha hq
    | exact covered_by_block check430 ha hq
    | exact covered_by_block check431 ha hq
    | exact covered_by_block check432 ha hq

theorem generated_covered {a : Parameter} (ha : domain a) {q : Arc}
    (hq : q ∈ generated a) : accepted table (encode q)=true := by
  obtain ⟨hm,hp,hqa⟩ := ha
  obtain ⟨ps,hs,hps⟩ := List.mem_flatten.mp hp
  exact pair_in_block hm hs (mem_block.mpr ⟨rfl,rfl,hps,hqa⟩) hq

private theorem mem_flatten_of_bucket {T : List (List Entry)} {u : ℕ} {e : Entry}
    (he : e ∈ bucket T u) : e ∈ T.flatten := by
  unfold bucket at he
  cases h : T[u%32]? with
  | none => simp [h] at he
  | some rows =>
    exact List.mem_flatten.mpr ⟨rows,List.mem_of_getElem? h,by simpa [h] using he⟩

theorem accepted_exact (k : Code) :
    accepted table k=true ↔ ∃ a, domain a ∧ ∃ q ∈ generated a, encode q=k := by
  constructor
  · intro hk
    obtain ⟨e,he,hek⟩ := List.any_eq_true.mp hk
    obtain ⟨hs,q,hq,hcode⟩ :=
      entry_origin (List.all_eq_true.mp table_origins _ (mem_flatten_of_bucket he))
    exact ⟨e.source,hs,q,hq,hcode.trans (beq_iff_eq.mp hek)⟩
  · rintro ⟨a,ha,q,hq,rfl⟩
    exact generated_covered ha hq

def joined (u v : ℚ) : Prop := ∃ a, domain a ∧ (u,v) ∈ generated a

private theorem around_swap {e a b : ℤ} {u v : ℚ} (h : (u,v) ∈ around e a b) :
    (v,u) ∈ around e a b := by
  simp only [around,List.mem_cons,List.mem_nil_iff,or_false,Prod.mk.injEq] at h ⊢
  rcases h with ⟨hu,hv⟩ | ⟨hu,hv⟩
  · exact Or.inr ⟨hv,hu⟩
  · exact Or.inl ⟨hv,hu⟩

theorem joined_swap {u v : ℚ} (h : joined u v) : joined v u := by
  obtain ⟨a,ha,harc⟩ := h
  obtain ⟨R,hR,harc⟩ := List.mem_flatMap.mp harc
  refine ⟨a,ha,List.mem_flatMap.mpr ⟨R,hR,?_⟩⟩
  simp only [arcs,List.mem_append] at harc ⊢
  rcases harc with ((h | h) | h) | h
  · exact Or.inl (Or.inl (Or.inl (around_swap h)))
  · exact Or.inl (Or.inl (Or.inr (around_swap h)))
  · exact Or.inl (Or.inr (around_swap h))
  · exact Or.inr (around_swap h)

theorem no_two_neighbors {u v w : ℚ} (hv : 0≤v) (hw : 0≤w)
    (huv : joined u v) (huw : joined u w) : v=w := by
  obtain ⟨a,ha,hav⟩ := huv
  obtain ⟨b,hb,hbw⟩ := huw
  have h₁ : accepted table (ratioKey u,ratioKey v)=true :=
    generated_covered (q := (u,v)) ha hav
  have h₂ : accepted table (ratioKey u,ratioKey w)=true :=
    generated_covered (q := (u,w)) hb hbw
  exact ratioKey_injective hv hw
    (single_neighbor table_shape (u := ratioKey u) (v := ratioKey v) (w := ratioKey w) h₁ h₂)

theorem no_four_rectangles {u₀ u₁ v₀ v₁ : ℚ} (different : v₀≠v₁)
    (hv₀ : 0≤v₀) (hv₁ : 0≤v₁) :
    ¬ (joined u₀ v₀ ∧ joined u₀ v₁ ∧ joined u₁ v₀ ∧ joined u₁ v₁) := by
  rintro ⟨h₀,h₁,_,_⟩
  exact different (no_two_neighbors hv₀ hv₁ h₀ h₁)

end OMA.WitnessTaxicabGraph

#print axioms OMA.WitnessTaxicabGraph.pBlocks_exact
#print axioms OMA.WitnessTaxicabGraph.parameterList_exact
#print axioms OMA.WitnessTaxicabGraph.enumeration_counts
#print axioms OMA.WitnessTaxicabGraph.generated_covered
#print axioms OMA.WitnessTaxicabGraph.accepted_exact
#print axioms OMA.WitnessTaxicabGraph.joined_swap
#print axioms OMA.WitnessTaxicabGraph.no_two_neighbors
#print axioms OMA.WitnessTaxicabGraph.no_four_rectangles
