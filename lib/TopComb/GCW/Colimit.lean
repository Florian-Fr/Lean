module

public import TopComb.GCW.Basic

/-!
# Products of relative `G`-CW complexes with locally compact spaces

For a locally compact space `W`, the product of `W` with a pushout of spaces, or with a colimit of
a sequence of closed subspaces, is again a pushout, resp. a colimit (the product of a quotient map
with the identity of `W` is a quotient map). For relative `G`-CW complexes (T. tom Dieck,
*Transformation Groups*, Section II.1) this gives:

* `TopComb.GCellAttachment.isClosed_prod_of`: a subset of `W × B`, for `B` obtained from a closed
  `A` by attaching cells, is closed when it meets `W × A` in a closed set and its preimages in
  `W × (G × Dⁿ)` under the characteristic maps are closed;
* `TopComb.RelGCWComplex.continuousOn_prod_of_skeletonLT`: a function on `W × X` continuous on
  `W × X_n` for every `n` is continuous on `W × C`; `isClosed_prod_of_skeletonLT` is the
  corresponding statement for closed sets.

The closedness statements are the continuity statements for the indicator functions into `Prop`
(the Sierpiński space).
-/

@[expose] public section

noncomputable section

open Set Topology

namespace TopComb

universe u v

variable {G : Type v} {X : Type u} [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [MulAction G X]

/-- A subset `P ⊆ s` of a closed set `s` is closed if the indicator of its complement, a function
into the Sierpiński space `Prop`, is continuous on `s`. -/
theorem isClosed_of_continuousOn_notMem {Y : Type*} [TopologicalSpace Y] {s P : Set Y}
    (hs : IsClosed s) (hPs : P ⊆ s) (h : ContinuousOn (fun y ↦ y ∉ P) s) : IsClosed P := by
  have := h.preimage_isClosed_of_isClosed hs (t := {False})
    (by rw [← isOpen_compl_iff]; simp)
  convert this using 1
  ext y
  simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, eq_iff_iff, iff_false, not_not]
  exact ⟨fun hy ↦ ⟨hPs hy, hy⟩, fun hy ↦ hy.2⟩

/-- The indicator of the complement of a set meeting `s` in a relatively closed set is continuous
on `s`. -/
theorem continuousOn_notMem_of_isClosed_inter {Y : Type*} [TopologicalSpace Y] {s P : Set Y}
    (h : IsClosed (P ∩ s)) : ContinuousOn (fun y ↦ y ∉ P) s := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_Prop]
  have : {x : s | s.domRestrict (fun y ↦ y ∉ P) x} = ((↑) : s → Y) ⁻¹' (P ∩ s)ᶜ := by
    ext x
    simp [Set.domRestrict]
  rw [this]
  exact h.isOpen_compl.preimage continuous_subtype_val

namespace GCellAttachment

variable {A B : Set X} {n : ℕ} (c : GCellAttachment G A B n) [ContinuousSMul G X]

/-- **Closed subsets of `W × B`.** For a locally compact `W` and `B` obtained from a closed `A`
by attaching equivariant cells, a subset `P ⊆ W × B` is closed if `P ∩ (W × A)` is closed and
its preimages under `id × (g, x) ↦ g • φ_j x` are closed. -/
theorem isClosed_prod_of (hA : IsClosed A) {W : Type*} [TopologicalSpace W]
    [LocallyCompactSpace W] {P : Set (W × X)} (hPB : P ⊆ univ ×ˢ B)
    (hPA : IsClosed (P ∩ univ ×ˢ A))
    (hP : ∀ j, IsClosed {q : W × (G × CubeDisk n) | (q.1, c.cellMap j q.2) ∈ P}) :
    IsClosed P := by
  refine isClosed_of_continuousOn_notMem (isClosed_univ.prod (c.isClosed hA)) hPB ?_
  refine c.continuousOn_prod_of hA (continuousOn_notMem_of_isClosed_inter hPA) fun j ↦ ?_
  rw [continuous_Prop]
  exact (hP j).isOpen_compl

end GCellAttachment

namespace RelGCWComplex

variable {C D : Set X} (K : RelGCWComplex G C D)

/-- The map `∐ₙ X_n → C`. -/
def skeletonSigmaMap : (Σ n, K.skeletonLT n) → C := fun p ↦ ⟨p.2, K.skeletonLT_subset p.1 p.2.2⟩

theorem continuous_skeletonSigmaMap : Continuous K.skeletonSigmaMap :=
  continuous_sigma fun _ ↦ continuous_subtype_val.subtype_mk _

/-- `C` carries the colimit topology of its skeleta: `∐ₙ X_n → C` is a quotient map. -/
theorem isQuotientMap_skeletonSigmaMap : IsQuotientMap K.skeletonSigmaMap := by
  refine isQuotientMap_iff_isClosed.2 ⟨fun x ↦ ?_, fun S ↦
    ⟨fun h ↦ h.preimage K.continuous_skeletonSigmaMap, fun h ↦ ?_⟩⟩
  · obtain ⟨n, hn⟩ := mem_iUnion.1 (K.iUnion_skeletonLT.symm.subset x.2)
    exact ⟨⟨n, x, hn⟩, rfl⟩
  · have hT : IsClosed ((↑) '' S : Set X) := by
      refine K.isClosed_of_inter _ (by rintro _ ⟨x, -, rfl⟩; exact x.2) fun n ↦ ?_
      have hn := h.preimage (continuous_sigmaMk (σ := fun n ↦ K.skeletonLT n) (i := n))
      have : ((↑) '' S : Set X) ∩ K.skeletonLT n =
          (↑) '' ((fun x ↦ (⟨n, x⟩ : Σ n, K.skeletonLT n)) ⁻¹' (K.skeletonSigmaMap ⁻¹' S)) := by
        ext y
        constructor
        · rintro ⟨⟨x, hx, rfl⟩, hy⟩
          exact ⟨⟨_, hy⟩, hx, rfl⟩
        · rintro ⟨x, hx, rfl⟩
          exact ⟨⟨_, hx, rfl⟩, x.2⟩
      rw [this]
      exact (K.isClosed_skeletonLT n).isClosedMap_subtype_val _ hn
    have : S = (↑) ⁻¹' ((↑) '' S : Set X) := (Subtype.val_injective.preimage_image S).symm
    rw [this]
    exact hT.preimage continuous_subtype_val

/-- **Continuity on `W × C` from the skeleta.** For a locally compact `W`, a function on `W × X`
that is continuous on each `W × X_n` is continuous on `W × C`: the product of `W` with the
colimit of the skeleta is their colimit. -/
theorem continuousOn_prod_of_skeletonLT {W Z : Type*} [TopologicalSpace W] [LocallyCompactSpace W]
    [TopologicalSpace Z] {F : W × X → Z} (hF : ∀ n, ContinuousOn F (univ ×ˢ K.skeletonLT n)) :
    ContinuousOn F (univ ×ˢ C) := by
  rw [continuousOn_univ_prod_iff]
  refine K.isQuotientMap_skeletonSigmaMap.continuous_lift_prod_right
    (continuous_prod_sigma_iff.2 fun n ↦ ?_)
  exact continuousOn_univ_prod_iff.1 (hF n)

/-- A function on `X` continuous on each skeleton is continuous on `C`. -/
theorem continuousOn_of_skeletonLT {Z : Type*} [TopologicalSpace Z] {F : X → Z}
    (hF : ∀ n, ContinuousOn F (K.skeletonLT n)) : ContinuousOn F C := by
  have h := K.continuousOn_prod_of_skeletonLT (W := Unit) (F := fun p ↦ F p.2)
    fun n ↦ (hF n).comp continuous_snd.continuousOn fun p hp ↦ hp.2
  exact h.comp (f := fun x : X ↦ ((), x)) (continuous_const.prodMk continuous_id).continuousOn
    fun x hx ↦ ⟨mem_univ (), hx⟩

/-- **Closed subsets of `W × C`.** For a locally compact `W`, a subset of `W × C` is closed if it
meets each `W × X_n` in a closed set. -/
theorem isClosed_prod_of_skeletonLT {W : Type*} [TopologicalSpace W] [LocallyCompactSpace W]
    {P : Set (W × X)} (hPC : P ⊆ univ ×ˢ C) (hP : ∀ n, IsClosed (P ∩ univ ×ˢ K.skeletonLT n)) :
    IsClosed P :=
  isClosed_of_continuousOn_notMem (isClosed_univ.prod K.isClosed) hPC
    (K.continuousOn_prod_of_skeletonLT fun n ↦ continuousOn_notMem_of_isClosed_inter (hP n))

end RelGCWComplex

end TopComb
