import RandomThresholds.LocalGlobalEvenCycles

/-! Minimal even edge families are actual simple graph circuits. We use the
finite degree-sum formula on active vertices and the cycle criterion for
finite graphs, then verify parity of every closed trail. -/

namespace RandomThresholds.LocalGlobal
open Finset TopComb

variable {V : Type*} [DecidableEq V]

/-- The active-vertex simple graph of a set of two-element edge labels. -/
def edgeFamilyGraph (C : Finset (Finset V)) : SimpleGraph ↥(C.biUnion id) where
  Adj v w := v ≠ w ∧ ({v.val,w.val}:Finset V) ∈ C
  symm := ⟨by intro v w h; exact ⟨h.1.symm, by simpa [Finset.pair_comm] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The edge's two labels obtained by forgetting the active subtype. -/
def edgeLabel (C : Finset (Finset V)) (e : Sym2 ↥(C.biUnion id)) : Finset V :=
  e.toFinset.map ⟨Subtype.val,Subtype.val_injective⟩

theorem edgeLabel_injective (C : Finset (Finset V)) : Function.Injective (edgeLabel C) := by
  intro e f h
  apply Sym2.ext
  intro v
  rw [← Sym2.mem_toFinset,← Sym2.mem_toFinset]
  have hm (e : Sym2 ↥(C.biUnion id)) : v.val ∈ edgeLabel C e ↔ v ∈ e.toFinset := by simp [edgeLabel]
  rw [← hm e,← hm f,h]

@[simp] theorem edgeLabel_pair (C : Finset (Finset V)) (v w : ↥(C.biUnion id)) :
    edgeLabel C s(v,w) = {v.val,w.val} := by simp [edgeLabel,Sym2.toFinset_mk_eq]

theorem edgeLabel_mem_family {C : Finset (Finset V)} {e : Sym2 ↥(C.biUnion id)}
    (he : e ∈ (edgeFamilyGraph C).edgeSet) : edgeLabel C e ∈ C := by
  induction e using Sym2.inductionOn with
  | _ v w =>
    rw [edgeLabel_pair]
    exact ((edgeFamilyGraph C).mem_edgeSet.mp he).2

/-- Every active vertex has degree at least two in a nonempty even family. -/
theorem edgeFamilyGraph_two_le_degree {C : Finset (Finset V)}
    (hcard : ∀ e ∈ C, e.card = 2) (heven : EvenEdges (fun e => e) C)
    (v : ↥(C.biUnion id)) [Fintype ((edgeFamilyGraph C).neighborSet v)] :
    2 ≤ (edgeFamilyGraph C).degree v := by
  classical
  let U := C.filter (fun e => v.val ∈ e)
  obtain ⟨e,he,hv⟩ := mem_biUnion.mp v.property
  have heU : e ∈ U := mem_filter.mpr ⟨he,hv⟩
  have hp := heven v.val
  unfold parity at hp
  rw [sum_boole] at hp
  have hl : 2 ≤ U.card := by
    by_contra! hn
    have hpos := card_pos.mpr ⟨e,heU⟩
    have h1 : U.card = 1 := by omega
    change (U.card : ZMod 2) = 0 at hp
    rw [h1] at hp
    exact one_ne_zero hp
  let G := edgeFamilyGraph C
  -- A direct embedding using the unique other endpoint of each incident edge.
  have hex : ∀ e : ↥U, ∃ w : G.neighborSet v, e.val = {v.val,w.val.val} := by
    intro e
    have he := (mem_filter.mp e.property).1
    have hv := (mem_filter.mp e.property).2
    obtain ⟨a,b,hab,heq⟩ := card_eq_two.mp (hcard e.val he)
    have h : v.val = a ∨ v.val = b := by simpa [heq] using hv
    have ha : a ∈ C.biUnion id := mem_biUnion.mpr ⟨e.val,he,by simp [heq]⟩
    have hb : b ∈ C.biUnion id := mem_biUnion.mpr ⟨e.val,he,by simp [heq]⟩
    rcases h with h | h
    · refine ⟨⟨⟨b,hb⟩,⟨fun hh => hab (h.symm.trans (congrArg Subtype.val hh)),?_⟩⟩,?_⟩
      · rw [h,← heq]; exact he
      · simp [h,heq]
    · refine ⟨⟨⟨a,ha⟩,⟨fun hh => hab (h.symm.trans (congrArg Subtype.val hh)).symm,?_⟩⟩,?_⟩
      · rw [h,Finset.pair_comm,← heq]; exact he
      · simp [h,heq,Finset.pair_comm]
  have hinj : Function.Injective (fun e : ↥U => (hex e).choose) := by
    intro a b h
    change (hex a).choose = (hex b).choose at h
    exact Subtype.ext ((hex a).choose_spec.trans (by rw [h,← (hex b).choose_spec]))
  have hle := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_coe] at hle
  change U.card ≤ Fintype.card ((edgeFamilyGraph C).neighborSet v) at hle
  rw [SimpleGraph.card_neighborSet_eq_degree] at hle
  exact hl.trans hle

/-- There is a genuine graph cycle in any nonempty even family of
non-loop edges. -/
theorem edgeFamilyGraph_exists_cycle {C : Finset (Finset V)} (hne : C.Nonempty)
    (hcard : ∀ e ∈ C, e.card = 2) (heven : EvenEdges (fun e => e) C) :
    ∃ (v : ↥(C.biUnion id)) (p : (edgeFamilyGraph C).Walk v v), p.IsCycle := by
  classical
  let G := edgeFamilyGraph C
  obtain ⟨e,he⟩ := hne
  obtain ⟨x,hx⟩ : e.Nonempty := card_pos.mp (by rw [hcard e he]; decide)
  let _ : Nonempty ↥(C.biUnion id) := ⟨⟨x,mem_biUnion.mpr ⟨e,he,hx⟩⟩⟩
  let _ : DecidableRel G.Adj := Classical.decRel _
  have hdeg : ∀ v, 2 ≤ G.degree v := fun v => edgeFamilyGraph_two_le_degree hcard heven v
  have hsum : (∑ v : ↥(C.biUnion id), 2) ≤ ∑ v, G.degree v := sum_le_sum fun v _ => hdeg v
  rw [sum_const,card_univ,smul_eq_mul,G.sum_degrees_eq_twice_card_edges] at hsum
  apply SimpleGraph.exists_isCycle_of_card_le
  rw [Nat.card_eq_fintype_card,← Set.fintypeCard_eq_ncard,← G.edgeFinset_card]
  omega

/-- The actual domain edge labels used by a graph walk. -/
def walkLabels (C : Finset (Finset V)) {v w : ↥(C.biUnion id)}
    (p : (edgeFamilyGraph C).Walk v w) : Finset (Finset V) :=
  p.edges.toFinset.image (edgeLabel C)

theorem walkLabels_subset (C : Finset (Finset V)) {v w : ↥(C.biUnion id)}
    (p : (edgeFamilyGraph C).Walk v w) : walkLabels C p ⊆ C := by
  intro e he
  obtain ⟨x,hx,rfl⟩ := mem_image.mp he
  exact edgeLabel_mem_family (p.edges_subset_edgeSet (List.mem_toFinset.mp hx))

/-- Every trail has mod-two incidence at precisely its two endpoints,
with coincident endpoints cancelling. -/
theorem walkLabels_parity (C : Finset (Finset V)) {v w : ↥(C.biUnion id)}
    (p : (edgeFamilyGraph C).Walk v w) (hp : p.IsTrail) (x : V) :
    parity id (walkLabels C p) x =
      (if x = v.val then 1 else 0) + (if x = w.val then 1 else 0) := by
  induction p with
  | nil =>
    rw [walkLabels,SimpleGraph.Walk.edges_nil,List.toFinset_nil,image_empty,parity,sum_empty]
    split <;> decide
  | @cons u v w h p ih =>
    obtain ⟨hp',hnot⟩ := (SimpleGraph.Walk.isTrail_cons h p).mp hp
    have hn : edgeLabel C s(u,v) ∉ walkLabels C p := by
      intro he
      obtain ⟨e,he,heq⟩ := mem_image.mp he
      exact hnot ((edgeLabel_injective C heq) ▸ List.mem_toFinset.mp he)
    have heq : walkLabels C (SimpleGraph.Walk.cons h p) = insert (edgeLabel C s(u,v)) (walkLabels C p) := by
      simp [walkLabels,SimpleGraph.Walk.edges_cons,List.toFinset_cons]
    rw [heq,parity,sum_insert hn,edgeLabel_pair]
    change (if x ∈ ({u.val,v.val}:Finset V) then 1 else 0) + parity id (walkLabels C p) x = _
    rw [ih hp']
    have huv : u.val ≠ v.val := fun hh => h.1 (Subtype.ext hh)
    simp only [mem_insert,mem_singleton]
    have hxor : (if x = u.val ∨ x = v.val then (1 : ZMod 2) else 0) =
        (if x = u.val then 1 else 0) + (if x = v.val then 1 else 0) := by
      by_cases hx : x = u.val
      · have hy : x ≠ v.val := fun hy => huv (hx.symm.trans hy)
        rw [ite_eq_left (Or.inl hx),ite_eq_left hx,ite_eq_right hy,add_zero]
      · by_cases hy : x = v.val
        · rw [ite_eq_left (Or.inr hy),ite_eq_right hx,ite_eq_left hy,zero_add]
        · rw [ite_eq_right (fun h => h.elim hx hy),ite_eq_right hx,ite_eq_right hy,zero_add]
    rw [hxor]
    by_cases hy : x = v.val
    · rw [ite_eq_left hy]
      have htwo : (1 : ZMod 2) + 1 = 0 := by decide
      calc
        _ = ((if x = u.val then 1 else 0) + (if x = w.val then 1 else 0)) + ((1 : ZMod 2) + 1) := by ac_rfl
        _ = _ := by rw [htwo,add_zero]
    · rw [ite_eq_right hy,add_zero,zero_add]


/-- A minimal nonempty even family is the entire edge set of a single
actual simple graph cycle, not a union or a walk with repeated vertices. -/
theorem minimal_even_family_is_cycle {C : Finset (Finset V)}
    (hne : C.Nonempty) (hcard : ∀ e ∈ C, e.card = 2)
    (heven : EvenEdges (fun e => e) C)
    (hmin : ∀ S ⊆ C, EvenEdges (fun e => e) S → S = ∅ ∨ S = C) :
    ∃ (v : ↥(C.biUnion id)) (p : (edgeFamilyGraph C).Walk v v),
      p.IsCycle ∧ walkLabels C p = C := by
  classical
  obtain ⟨v,p,hp⟩ := edgeFamilyGraph_exists_cycle hne hcard heven
  have hEven : EvenEdges id (walkLabels C p) := by
    intro x
    rw [walkLabels_parity C p hp.isTrail x]
    split <;> decide
  have hNonempty : (walkLabels C p).Nonempty := by
    unfold walkLabels
    apply Nonempty.image
    apply (List.toFinset_nonempty_iff _).mpr
    intro hnil
    have hp0 : p.length = 0 := by rw [← SimpleGraph.Walk.length_edges,hnil]; rfl
    exact hp.not_nil (SimpleGraph.Walk.length_eq_zero_iff.mp hp0)
  exact ⟨v,p,hp,(hmin _ (walkLabels_subset C p) hEven).resolve_left hNonempty.ne_empty⟩

/-- A bond in a closed simplicial triangulation with sphere Euler count
is a single actual simple cycle of domain edges. Both face sides must
be nonempty and dual-connected. -/
theorem simplex_dual_bond_is_cycle {n : ℕ} (K : AbstractSimplicialComplex (Fin n))
    (hdeg : ∀ e ∈ sizeFaces K 2, ((sizeFaces K 3).filter fun f => e ∈ f.powersetCard 2).card ≤ 2)
    (hclosed : ∀ e ∈ (simplexIncidence K hdeg).edges, (simplexIncidence K hdeg).degree (sizeFaces K 3) e = 2)
    (hG : (simplexGraph K).Connected) (hconn : (simplexIncidence K hdeg).DualConnected (sizeFaces K 3))
    (hEuler : n + (sizeFaces K 3).card = (sizeFaces K 2).card + 2)
    (root : Fin n) {S : Finset (Finset (Fin n))} (hS : S ⊆ sizeFaces K 3)
    (hne : S.Nonempty) (hce : ((sizeFaces K 3) \ S).Nonempty)
    (hs : (simplexIncidence K hdeg).DualConnected S)
    (hc : (simplexIncidence K hdeg).DualConnected ((sizeFaces K 3) \ S)) :
    let C := (simplexIncidence K hdeg).boundary S
    ∃ (v : ↥(C.biUnion id)) (p : (edgeFamilyGraph C).Walk v v),
      p.IsCycle ∧ walkLabels C p = C := by
  classical
  let D := simplexIncidence K hdeg
  let T := simplexPrimalTree K hG root
  have hfaces : ∀ f ∈ D.faces, EvenEdges (fun e : Finset (Fin n) => e) (D.sides f) :=
    fun f hf => simplex_triangle_even ((mem_sizeFaces K f).mp hf).2
  have hcount : (D.edges \ T.edges).card + 1 = D.faces.card := by
    have hsub : T.edges ⊆ D.edges := simplexPrimalTree_edges_subset K hG root
    have hcard := simplexPrimalTree_card K hG root
    rw [card_sdiff_of_subset hsub]
    have hle := card_le_card hsub
    change T.edges.card + 1 = n at hcard
    change T.edges.card ≤ (sizeFaces K 2).card at hle
    change (sizeFaces K 2).card - T.edges.card + 1 = (sizeFaces K 3).card
    omega
  have hB : (D.boundary S).Nonempty := by
    by_contra h
    have hzero := not_nonempty_iff_eq_empty.mp h
    have hsub : D.boundary S ⊆ D.boundary D.faces := by rw [hzero]; exact empty_subset _
    rcases D.all_or_none_of_dualConnected subset_rfl hS hsub hconn with h | h
    · obtain ⟨f,hf⟩ := hce
      exact (mem_sdiff.mp hf).2 (h (mem_sdiff.mp hf).1)
    · obtain ⟨f,hf⟩ := hne
      exact disjoint_left.mp h (hS hf) hf
  exact minimal_even_family_is_cycle hB (fun e he => (mem_sizeFaces K e).mp (mem_filter.mp he).1 |>.2)
    (D.boundary_even id hfaces hS) (fun C hC heven => D.even_subset_of_dual_bond id T hclosed hconn hfaces
      (hS hne.choose_spec) hcount hS hs hc hC heven)

end RandomThresholds.LocalGlobal
