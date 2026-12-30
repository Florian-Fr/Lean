module

public import TopComb.SphereReconstruction.Systems

/-!
# Facets of a pure complex with two facets through each ridge

A facet has a unique neighbor across the ridge opposite each of its vertices. This gives
the frames of the dual graph and identifies the face poset with the stars, ordered by
reverse inclusion. See Sections 2 and 4 of arXiv:2401.04220.
-/

@[expose] public section

open Set TopComb.Polytopes

namespace TopComb.SphereReconstruction

variable {V ι : Type*}

/-- The facets containing a given set of vertices. -/
def star (F : V → Finset ι) (σ : Finset ι) : Set V := {v | σ ⊆ F v}

/-- The stars of all faces, including the empty face. -/
def stars (F : V → Finset ι) : Set (Set V) :=
  {S | S.Nonempty ∧ ∃ σ, S = star F σ}

/-- Crossing a ridge from `v` to `w` removes the vertex `x`. -/
def Across (G : SimpleGraph V) (F : V → Finset ι) (v : V) (x : ι) (w : V) : Prop :=
  G.Adj v w ∧ x ∉ F w ∧ ∀ y ∈ F v, y ≠ x → y ∈ F w

/-- A facet-ridge graph with facets of size `d` and exactly two facets at every ridge. -/
structure IsFacetGraph (G : SimpleGraph V) (F : V → Finset ι) (d : ℕ) : Prop where
  card : ∀ v, (F v).card = d
  across : ∀ v x, x ∈ F v → ∃! w, Across G F v x w
  adj : ∀ v w, G.Adj v w → ∃ x ∈ F v, Across G F v x w

variable {G : SimpleGraph V} {F : V → Finset ι} {d : ℕ} {v w : V} {σ τ : Finset ι} {x : ι}

theorem mem_star : v ∈ star F σ ↔ σ ⊆ F v := Iff.rfl

theorem mem_stars (hv : v ∈ star F σ) : star F σ ∈ stars F := ⟨⟨v, hv⟩, σ, rfl⟩

theorem Across.mem_star (h : Across G F v x w) (hv : v ∈ star F σ) :
    w ∈ star F σ ↔ x ∉ σ := by
  refine ⟨fun hw hx => h.2.1 (SphereReconstruction.mem_star.mp hw hx), fun hx y hy => ?_⟩
  exact h.2.2 y (SphereReconstruction.mem_star.mp hv hy) fun he => hx (he ▸ hy)

theorem IsFacetGraph.star_subset_iff (h : IsFacetGraph G F d) (hv : v ∈ star F σ) :
    star F σ ⊆ star F τ ↔ τ ⊆ σ := by
  refine ⟨fun hs x hx => ?_, fun hsub _ hw => hsub.trans (mem_star.mp hw)⟩
  obtain ⟨w, hw, -⟩ := h.across v x (mem_star.mp (hs hv) hx)
  by_contra hn
  exact hw.2.1 (mem_star.mp (hs ((hw.mem_star hv).mpr hn)) hx)

theorem IsFacetGraph.ncard_neighbors (h : IsFacetGraph G F d) (hv : v ∈ star F σ) :
    (G.neighborSet v ∩ star F σ).ncard = d - σ.card := by
  classical
  have he : ((↑(F v \ σ) : Set ι)).ncard = d - σ.card := by
    rw [ncard_coe_finset, Finset.card_sdiff_of_subset (mem_star.mp hv), h.card]
  rw [← he, eq_comm]
  choose f hf using fun (x : ι) (hx : x ∈ F v) => (h.across v x hx).exists
  refine Set.ncard_congr (fun x hx => f x (Finset.mem_sdiff.mp hx).1) ?_ ?_ ?_
  · intro x hx
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hx
    exact ⟨(hf x h1).1, ((hf x h1).mem_star hv).mpr h2⟩
  · intro x y hx hy heq
    have hx' := (Finset.mem_sdiff.mp hx).1
    have hy' := (Finset.mem_sdiff.mp hy).1
    by_contra hne
    apply (hf x hx').2.1
    rw [heq]
    exact (hf y hy').2.2 x hx' hne
  · rintro w ⟨hadj, hw⟩
    obtain ⟨x, hx, hax⟩ := h.adj v w hadj
    exact ⟨x, Finset.mem_sdiff.mpr ⟨hx, (hax.mem_star hv).mp hw⟩,
      (h.across v x hx).unique (hf x hx) hax⟩

theorem IsFacetGraph.exists_star_frame (h : IsFacetGraph G F d) (v : V)
    (T : Set V) (hT : T ⊆ G.neighborSet v) :
    ∃ σ, v ∈ star F σ ∧ G.neighborSet v ∩ star F σ = T := by
  classical
  let σ := (F v).filter fun x => ∀ w ∈ T, x ∈ F w
  have hv : v ∈ star F σ := Finset.filter_subset _ _
  refine ⟨σ, hv, Set.Subset.antisymm ?_ (fun w hw => ⟨hT hw, ?_⟩)⟩
  · rintro w ⟨hadj, hw⟩
    obtain ⟨x, hx, hax⟩ := h.adj v w hadj
    have hn : ¬ ∀ u ∈ T, x ∈ F u :=
      fun he => (hax.mem_star hv).mp hw (Finset.mem_filter.mpr ⟨hx, he⟩)
    push Not at hn
    obtain ⟨u, hu, hxu⟩ := hn
    obtain ⟨y, hy, hay⟩ := h.adj v u (hT hu)
    have : x = y := by_contra fun hne => hxu (hay.2.2 x hx hne)
    subst y
    rwa [(h.across v x hx).unique hax hay]
  · exact fun x hx => (Finset.mem_filter.mp hx).2 w hw

/-- The structural assertions on stars underlying Lemma 4.7 of arXiv:2401.04220. -/
theorem IsFacetGraph.isStarSystem (h : IsFacetGraph G F d) : IsStarSystem G (stars F) := by
  classical
  refine ⟨fun S hS => hS.1, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨-, σ, rfl⟩ v hv w hw
    rw [h.ncard_neighbors hv, h.ncard_neighbors hw]
  · intro v T hT
    obtain ⟨σ, hv, hσ⟩ := h.exists_star_frame v T hT
    exact ⟨_, mem_stars hv, hv, hσ⟩
  · rintro _ ⟨-, σ, rfl⟩ _ ⟨-, τ, rfl⟩ v ⟨hv, hv'⟩ hsub
    apply (h.star_subset_iff hv).mpr
    intro x hx
    obtain ⟨w, hw, -⟩ := h.across v x (mem_star.mp hv' hx)
    by_contra hn
    exact hw.2.1 (mem_star.mp (hsub ⟨hw.1, (hw.mem_star hv).mpr hn⟩) hx)
  · rintro _ ⟨-, σ, rfl⟩ _ ⟨-, τ, rfl⟩ hne
    refine ⟨hne, σ ∪ τ, ?_⟩
    ext w
    exact Finset.union_subset_iff.symm

/-- A face is determined by its star. -/
noncomputable def IsFacetGraph.starOrderIso (h : IsFacetGraph G F d) :
    {σ : Finset ι // (star F σ).Nonempty} ≃o (stars F)ᵒᵈ where
  toEquiv := Equiv.ofBijective (fun σ => OrderDual.toDual ⟨star F σ.val,
    σ.property, σ.val, rfl⟩) (by
      constructor
      · intro σ τ he
        have he' : star F σ.val = star F τ.val :=
          congrArg (fun S : (stars F)ᵒᵈ => (OrderDual.ofDual S).val) he
        obtain ⟨v, hv⟩ := σ.property
        obtain ⟨w, hw⟩ := τ.property
        exact Subtype.ext (Finset.Subset.antisymm ((h.star_subset_iff hw).mp he'.ge)
          ((h.star_subset_iff hv).mp he'.le))
      · rintro ⟨S, hS, σ, rfl⟩
        exact ⟨⟨σ, hS⟩, rfl⟩)
  map_rel_iff' := by
    intro σ τ
    obtain ⟨v, hv⟩ := τ.property
    exact h.star_subset_iff hv

end TopComb.SphereReconstruction
