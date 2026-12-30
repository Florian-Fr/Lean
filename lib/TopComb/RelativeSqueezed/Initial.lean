module

public import TopComb.RelativeSqueezed.Shell
public import TopComb.RelativeSqueezed.Skeleton
public import TopComb.StellarMoves.ManifoldMoves

/-!
# The beginning of the sweep
-/

@[expose] public section

noncomputable section

open Finset TopComb.ManyNeighborly PreAbstractSimplicialComplex TopComb.StellarMoves
open PaperLib.PreAbstractSimplicialComplex

namespace TopComb.RelativeSqueezed

variable {n k : ℕ} {X Y Z T : Finset ℕ} {I J : Finset (Finset ℕ)}

/-- All small subsets extend to a configuration beginning at the first position. -/
theorem Wide.contains (hw : Wide n k I) (hk : 1 ≤ k) (hn : 2*k ≤ n)
    (ht : T ⊆ Icc 1 n) (he : T.Nonempty) (hc : T.card ≤ k-1) :
    T ∈ body I := by
  have hne : 0 ∉ T := fun hm => by have := mem_Icc.mp (ht hm); omega
  obtain ⟨Y,rfl⟩ := decr hne
  have hr : insert 0 Y ⊆ range n := by
    refine insert_subset (mem_range.mpr (by omega)) ?_
    intro i hi
    exact mem_range.mpr (mem_Icc.mp (ht (mem_up.mpr hi))).2
  have hb : (insert 0 Y).card ≤ k := by
    rw [card_up] at hc
    have := card_insert_le 0 Y
    omega
  obtain ⟨X,hx,hl,hs,hu⟩ := Polytope.exists_dominoes hr
    (fun _ h _ => (card_le_card h).trans hb) hn
  have hx' : 0 ∈ X :=
    (mem_union.mp (hu (mem_insert_self _ _))).resolve_right zero_notMem_up
  refine mem_body.mpr ⟨he,X,hw X ⟨hx,hs,hl⟩ hx',?_⟩
  rw [show facet X = up (tile X) by simp [facet,tile,up,image_union]]
  exact image_mono _ ((subset_insert 0 Y).trans hu)

/-- A lower ideal consisting of the first slice only has no lower translate to remove. -/
theorem initial_layer (hb : ∀ X ∈ I, 0 ∈ X) : layer I = I := by
  ext X
  have he : up X ∉ I := fun h => zero_notMem_up (hb _ h)
  simp [he]

theorem seed (hi : Lower n k I) (he : I.Nonempty) (hb : ∀ X ∈ I, 0 ∈ X)
    (hk : 1 ≤ k) (hn : 2*k ≤ n) :
    Witness n k I (coneOff (outside n k I) (n+2)) := by
  have hd : 1 ≤ 2*k-1 := by omega
  have hc := circle_sphere hk hn
  have hs := body_le hk hn hi.tag
  have hm := hi.ball he hk hn
  have hp : {n+2} ∉ outside n k I :=
    fun h => no_apex hk hn (sdiffFacets_le _ _ _ h) (mem_singleton_self _)
  have hd' := deletion_coneOff hp
  have hc' : (coneOff (outside n k I) (n+2)).IsCombinatorialSphere (2*k-1) :=
    isCombinatorialSphere_coneOff (hc.sphere.isCombinatorialBall_eraseFacets hd hm hs) hp
  have ha : {n+2} ∈ coneOff (outside n k I) (n+2) := singleton_mem_coneOff
  have ho (T : Finset ℕ) (h : n+2 ∉ T) :
      T ∈ coneOff (outside n k I) (n+2) ↔ T ∈ outside n k I := by
    have := congrArg (fun K : PreAbstractSimplicialComplex ℕ => T ∈ K) hd'
    simp only [mem_deletion,singleton_subset_iff,h,not_false_eq_true,and_true] at this
    exact iff_of_eq this
  refine ⟨hc',ha,?_,?_,?_⟩
  · intro T ht h
    rw [ho T h,outside_top hk ht,relative,initial_layer hb]
  · intro T ht h
    exact (ho T (no_apex hk hn ht)).mpr (initial_small hi hb hk hn ht h)
  intro hw T ht ht' hcard
  have heq : (body I).pseudomanifoldBoundary (2*k-1) =
      link (coneOff (outside n k I) (n+2)) {n+2} := by
    rw [← pseudomanifoldBoundary_eraseFacets hd hc.sphere hs]
    change (outside n k I).pseudomanifoldBoundary _ = _
    rw [show 2*k-1 = 2*k-2+1 by omega] at hc' ⊢
    have hlink := Pseudomanifold.IsCombinatorialSphere.pseudomanifoldBoundary_deletion hc' ha
    rwa [hd'] at hlink
  have ht'' := hw.contains hk hn ht ht' hcard
  have hl : T ∈ link (coneOff (outside n k I) (n+2)) {n+2} := by
    rw [← heq,← inf_eraseFacets_eq_pseudomanifoldBoundary hd hc.sphere
      hm.isCombinatorialManifold hs]
    exact mem_inf.mpr ⟨initial_small hi hb hk hn (hs ht'') (by omega),ht''⟩
  rw [mem_link,union_singleton] at hl
  exact hl.2.2

end TopComb.RelativeSqueezed
