module

public import TopComb.Probability.RandomGraph.ActualCliqueComponents
public import TopComb.Probability.RandomGraph.NewmanCrossPolytopeMoments

/-!
# Actual terminal cross-polytope boundaries

The top-face families remaining after collapse are copies of the
cross-polytope boundary graph in the original graph. Copies are identified
by their required edge set, not by the choice of signed-axis labels.
Under the rare-overlap condition these boundaries are vertex-disjoint.
-/

@[expose] public section
noncomputable section

open Finset Set SimpleGraph
open scoped Classical

namespace TopComb.RandomGraph

variable {V : Type} [DecidableEq V]

/-- An ambient graph containing all facets of a boundary contains all
required cross-polytope edges. -/
theorem crossCopy_of_all_facets {d : ℕ} {G : SimpleGraph V}
    (f : CrossVertex d ↪ V)
    (h : ∀ c, crosspolytopeFacet f c ∈ allCliqueFaces G) : CrossCopy G f := by
  intro E hE
  induction E using Sym2.ind with
  | _ x y =>
    obtain ⟨a,b,hab,he⟩ := (mem_crossEdges_iff f x y).mp hE
    let c : Fin (d+1) → Bool := fun i => if i = a.1 then a.2 else b.2
    have ha : f a ∈ crosspolytopeFacet f c := by
      refine Finset.mem_image.mpr ⟨a.1,mem_univ _,?_⟩
      simp [c]
    have hb : f b ∈ crosspolytopeFacet f c := by
      refine Finset.mem_image.mpr ⟨b.1,mem_univ _,?_⟩
      simp [c,hab.symm]
    have hne : f a ≠ f b := fun he => hab (congrArg Prod.fst (f.injective he))
    have hag : G.Adj (f a) (f b) := (h c) ha hb hne
    rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (mem_edgeSet G).mpr hag
    · exact (mem_edgeSet G).mpr hag.symm

/-- A selected vertex on any axis belongs to the corresponding facet. -/
theorem mem_crosspolytopeFacet_axis {d : ℕ} (f : CrossVertex d ↪ V)
    (c : Fin (d+1) → Bool) (i : Fin (d+1)) :
    f (i,c i) ∈ crosspolytopeFacet f c :=
  Finset.mem_image.mpr ⟨i,mem_univ _,rfl⟩

/-- Two embeddings with the same required edges describe the same
boundary, in the sense that every facet of one is a facet of the other. -/
theorem crossFacet_exists_eq_of_crossEdges_eq {d : ℕ} (hd : 0 < d)
    (e f : CrossVertex d ↪ V) (he : crossEdges e = crossEdges f)
    (c : Fin (d+1) → Bool) :
    ∃ b : Fin (d+1) → Bool, crosspolytopeFacet e c = crosspolytopeFacet f b := by
  classical
  have hvertex (i : Fin (d+1)) : ∃ y : CrossVertex d, f y = e (i,c i) := by
    let j : Fin (d+1) := if i = 0 then ⟨1,by omega⟩ else 0
    have hij : i ≠ j := by
      by_cases hi : i = 0
      · simp [j,hi]
      · simp [j,hi]
    have hE : s(e (i,c i),e (j,c j)) ∈ crossEdges f := by
      rw [← he]
      exact (mem_crossEdges_iff e _ _).mpr ⟨(i,c i),(j,c j),hij,Or.inl ⟨rfl,rfl⟩⟩
    obtain ⟨x,y,_,hxy⟩ := (mem_crossEdges_iff f _ _).mp hE
    rcases hxy with ⟨hx,_⟩ | ⟨_,hy⟩
    · exact ⟨x,hx⟩
    · exact ⟨y,hy⟩
  choose y hy using hvertex
  have hi : Function.Injective (fun i => (y i).1) := by
    intro i j hij
    by_contra hne
    have hE : s(f (y i),f (y j)) ∈ crossEdges f := by
      rw [hy i,hy j,← he]
      exact (mem_crossEdges_iff e _ _).mpr ⟨(i,c i),(j,c j),hne,Or.inl ⟨rfl,rfl⟩⟩
    obtain ⟨u,v,huv,huv'⟩ := (mem_crossEdges_iff f _ _).mp hE
    rcases huv' with ⟨hu,hv⟩ | ⟨hu,hv⟩
    · exact huv (by rw [f.injective hu,f.injective hv]; exact hij)
    · exact huv (by rw [f.injective hu,f.injective hv]; exact hij.symm)
  let E : Equiv.Perm (Fin (d+1)) := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hi)
  let b (i : Fin (d+1)) := (y (E.symm i)).2
  have hE (i : Fin (d+1)) : f (E i,b (E i)) = e (i,c i) := by
    rw [show (E i,b (E i)) = y i from Prod.ext rfl (by simp [b]),hy]
  refine ⟨b,?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨E i,mem_univ _,hE i⟩
  · intro hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    refine Finset.mem_image.mpr ⟨E.symm i,mem_univ _,?_⟩
    simpa using (hE (E.symm i)).symm

omit [DecidableEq V] in
theorem coe_crossSupport {d : ℕ} (f : CrossVertex d ↪ V) :
    (crossSupport f : Set V) = Set.range f := by
  ext v
  simp [crossSupport]

/-- The clean ambient-copy condition upgrades a terminal top-face family
to a genuinely vertex-disjoint family. Representatives are chosen once
per actual required edge set. -/
theorem CrosspolytopeTopFamily.vertexDisjoint_of_clean {d : ℕ} (hd : 0 < d)
    {G : SimpleGraph V} {T : Set (Finset V)}
    (hT : T ⊆ allCliqueFaces G) (hcross : CrosspolytopeTopFamily d T)
    (hclean : ∀ f g : CrossVertex d ↪ V, CrossCopy G f → CrossCopy G g →
      crossEdges f ≠ crossEdges g → Disjoint (crossSupport f) (crossSupport g)) :
    VertexDisjointCrosspolytopeTopFamily d T := by
  classical
  let S : Set (Finset (Sym2 V)) := {E | ∃ f : CrossVertex d ↪ V,
    crossEdges f = E ∧ ∀ c, crosspolytopeFacet f c ∈ T}
  let rep (E : S) : CrossVertex d ↪ V := E.property.choose
  have hrep (E : S) : crossEdges (rep E) = E.val ∧ ∀ c, crosspolytopeFacet (rep E) c ∈ T :=
    E.property.choose_spec
  let B : Set (CrossVertex d ↪ V) := Set.range rep
  refine ⟨B,?_,?_⟩
  · rintro f ⟨E,rfl⟩ g ⟨F,rfl⟩ hne
    have hEdges : crossEdges (rep E) ≠ crossEdges (rep F) := by
      rw [(hrep E).1,(hrep F).1]
      intro he
      exact hne (congrArg rep (Subtype.ext he))
    have hdj := hclean _ _ (crossCopy_of_all_facets _ (fun c => hT ((hrep E).2 c)))
      (crossCopy_of_all_facets _ (fun c => hT ((hrep F).2 c))) hEdges
    rw [← coe_crossSupport,← coe_crossSupport]
    exact Finset.disjoint_coe.mpr hdj
  · intro s hs
    constructor
    · intro hsT
      obtain ⟨f,c,he,hf⟩ := hcross s hsT hs
      let E : S := ⟨crossEdges f,f,rfl,hf⟩
      have heq : crossEdges f = crossEdges (rep E) := (hrep E).1.symm
      obtain ⟨b,hb⟩ := crossFacet_exists_eq_of_crossEdges_eq hd f (rep E) heq c
      exact ⟨rep E,⟨E,rfl⟩,b,he.trans hb⟩
    · rintro ⟨f,⟨E,rfl⟩,c,rfl⟩
      exact (hrep E).2 c

/-- No facet of an existing boundary can be the upper face of a free
pair when all the facets of that boundary are still present. -/
theorem no_freePair_upper_crossFacet {d : ℕ} {K : Set (Finset V)}
    (f : CrossVertex d ↪ V) (hK : ∀ c, crosspolytopeFacet f c ∈ K)
    (ρ : Finset V) (c : Fin (d+1) → Bool) :
    ¬ FreePair K ρ (crosspolytopeFacet f c) := by
  intro hp
  obtain ⟨x,hxT,hxρ⟩ := Finset.exists_of_ssubset hp.proper
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hxT
  let b := Function.update c i (!c i)
  let τ' := crosspolytopeFacet f b
  have hmem : f (i,!c i) ∈ τ' := Finset.mem_image.mpr ⟨i,mem_univ _,by simp [b]⟩
  have hnot : f (i,!c i) ∉ crosspolytopeFacet f c := by
    intro h
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp h
    have he := f.injective hj
    have hij : j = i := congrArg Prod.fst he
    subst j
    have hz : c i = !c i := congrArg Prod.snd he
    cases hci : c i <;> rw [hci] at hz <;> cases hz
  have hneq : τ' ≠ crosspolytopeFacet f c := fun h => hnot (h ▸ hmem)
  have hsub : ρ ⊆ τ' := by
    intro y hy
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp (hp.proper.subset hy)
    have hji : j ≠ i := fun h => hxρ (h ▸ hy)
    exact Finset.mem_image.mpr ⟨j,mem_univ _,by simp [b,Function.update_of_ne hji]⟩
  have hproper : ρ ⊂ τ' := Finset.ssubset_iff_subset_ne.mpr ⟨hsub,fun h => by
    have hz := congrArg Finset.card h
    change ρ.card = (crosspolytopeFacet f b).card at hz
    rw [crosspolytopeFacet_card] at hz
    have hc := hp.card_succ
    rw [crosspolytopeFacet_card] at hc
    omega⟩
  exact hneq (hp.unique τ' (hK b) hproper)

/-- If every facet of an original boundary is maximal, the entire
boundary persists throughout any elementary collapse sequence. -/
theorem HighCollapses.crossFacets_survive {d k : ℕ} {K T : Set (Finset V)}
    (h : HighCollapses k K T) (f : CrossVertex d ↪ V)
    (hfacets : ∀ c, crosspolytopeFacet f c ∈ K)
    (hmax : ∀ c u, u ∈ K → ¬ crosspolytopeFacet f c ⊂ u) :
    ∀ c, crosspolytopeFacet f c ∈ T := by
  induction h with
  | refl K => exact hfacets
  | @cons K T ρ τ hp _ tail ih =>
    apply ih
    · intro c
      refine ⟨hfacets c,?_,?_⟩
      · intro he
        exact hmax c τ hp.upper_mem (he.symm ▸ hp.proper)
      · intro he
        exact no_freePair_upper_crossFacet f hfacets ρ c (he.symm ▸ hp)
    · intro c u hu
      exact hmax c u hu.1

/-- The graph condition of no single extending vertex implies actual
maximality of every facet among ambient cliques. -/
theorem crossFacet_maximal_of_no_extension {d : ℕ} {G : SimpleGraph V}
    (f : CrossVertex d ↪ V) (h : ∀ c w, w ∉ crosspolytopeFacet f c →
      ¬ ∀ u ∈ crosspolytopeFacet f c, G.Adj w u) :
    ∀ c u, u ∈ allCliqueFaces G → ¬ crosspolytopeFacet f c ⊂ u := by
  intro c u hu hproper
  obtain ⟨w,hw,hnot⟩ := Finset.exists_of_ssubset hproper
  exact h c w hnot (fun x hx =>
    hu hw (hproper.subset hx) (fun he => hnot (he ▸ hx)))

/-- Upgrade the raw global almost collapse to the disjoint version,
and preserve every original maximal boundary throughout the sequence. -/
theorem graph_almostVertexDisjointHighCollapsible_of_clean {d : ℕ}
    (hd : 0 < d) (G : SimpleGraph V) (h : AlmostHighCollapsible d (allCliqueFaces G))
    (hclean : ∀ f g : CrossVertex d ↪ V, CrossCopy G f → CrossCopy G g →
      crossEdges f ≠ crossEdges g → Disjoint (crossSupport f) (crossSupport g)) :
    AlmostVertexDisjointHighCollapsible d (allCliqueFaces G) := by
  obtain ⟨T,hT,hcross⟩ := h
  exact ⟨T,hT,hcross.vertexDisjoint_of_clean hd hT.subset hclean⟩

/-- The final statement in the actual precomplex type: the ordinary
clique complex collapses onto a complex whose high faces form a
vertex-disjoint union of boundary facets, and every original boundary
with maximal facets remains present. -/
theorem graph_collapses_to_disjoint_crosspolytope_of_clean {d : ℕ}
    (hd : 0 < d) (G : SimpleGraph V) (h : AlmostHighCollapsible d (allCliqueFaces G))
    (hclean : ∀ f g : CrossVertex d ↪ V, CrossCopy G f → CrossCopy G g →
      crossEdges f ≠ crossEdges g → Disjoint (crossSupport f) (crossSupport g))
    (hmax : ∀ f : CrossVertex d ↪ V, CrossCopy G f → ∀ c w,
      w ∉ crosspolytopeFacet f c → ¬ ∀ u ∈ crosspolytopeFacet f c, G.Adj w u) :
    ∃ L : PreAbstractSimplicialComplex V,
      PreAbstractSimplicialComplex.CollapsesTo G.cliqueComplex.toPreAbstractSimplicialComplex L ∧
      VertexDisjointCrosspolytopeTopFamily d L.faces ∧
      (∀ f : CrossVertex d ↪ V, CrossCopy G f → ∀ c, crosspolytopeFacet f c ∈ L) := by
  obtain ⟨T,hT,hcross⟩ := graph_almostVertexDisjointHighCollapsible_of_clean hd G h hclean
  let L := toNonemptyComplex T (hT.downwardClosed (allCliqueFaces_downward G))
  refine ⟨L,?_,?_,?_⟩
  · rw [← toNonemptyComplex_allCliqueFaces]
    exact hT.toNonemptyComplex hd (allCliqueFaces_downward G)
  · refine hcross.of_agreeAbove (fun s hs => ?_)
    have hne : s.Nonempty := Finset.card_pos.mp (Nat.zero_lt_of_lt hs)
    change s ∈ T ↔ s ∈ T ∧ s.Nonempty
    exact ⟨fun hs => ⟨hs,hne⟩,fun hs => hs.1⟩
  · intro f hf c
    change crosspolytopeFacet f c ∈ T ∧ (crosspolytopeFacet f c).Nonempty
    refine ⟨hT.crossFacets_survive f (crossCopy_facet_isClique hf)
      (crossFacet_maximal_of_no_extension f (hmax f hf)) c,?_⟩
    exact Finset.card_pos.mp (by rw [crosspolytopeFacet_card]; omega)

end TopComb.RandomGraph
