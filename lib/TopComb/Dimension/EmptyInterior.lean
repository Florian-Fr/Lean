module

public import TopComb.Dimension.ManifoldDimension
public import PaperLib.Topology.Dimension.ZeroDimensional

/-!
# Closed sets with empty interior in a manifold

In Euclidean space, a translate of the set misses the entire rational grid
by the Baire category theorem. The remaining rational-coordinate strata
give a cover by as many zero-dimensional spaces as the ambient dimension.
The local-to-global theorem gives the same bound in a manifold. The
application to the nonprincipal locus is the dimension step on p. 37 of
Kushkuley and Balanov, *Geometric Methods in Degree Theory for Equivariant Maps*.
-/

@[expose] public section

open Set Topology TopologicalSpace

namespace TopComb

/-- A closed subset of `ℝⁿ⁺¹` with empty interior has covering dimension at
most `n`. The translate is chosen simultaneously for all rational points. -/
theorem hasCoveringDimLE_of_interior_eq_empty_euclidean {n : ℕ}
    {F : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hc : IsClosed F) (hi : interior F = ∅) :
    HasCoveringDimLE F n := by
  let v (q : Fin (n + 1) → ℚ) : EuclideanSpace ℝ (Fin (n + 1)) :=
    WithLp.toLp 2 fun i => (q i : ℝ)
  let U (q : Fin (n + 1) → ℚ) := (fun t => v q - t) ⁻¹' Fᶜ
  have ho (q) : IsOpen (U q) := hc.isOpen_compl.preimage (continuous_const.sub continuous_id)
  have hd (q) : Dense (U q) :=
    (interior_eq_empty_iff_dense_compl.mp hi).preimage (isOpenMap_sub_left (v q))
  obtain ⟨t, ht⟩ := (dense_iInter_of_isOpen ho hd).nonempty
  let Z := fun k : Fin (n + 1) => rationalCoordStratum (n + 1) k.val
  have hz (x : F) : x.val + t ∈ ⋃ k, Z k := by
    let J := {j : Fin (n + 1) | (x.val + t) j ∈ range ((↑) : ℚ → ℝ)}
    have hJ : J ⊂ univ := by
      refine ⟨subset_univ _, fun h => ?_⟩
      choose q hq using fun j => (show ∃ r : ℚ, (r : ℝ) = (x.val + t) j from h (mem_univ j))
      have he : v q = x.val + t := by ext j; exact hq j
      have hq' : v q - t ∉ F := mem_iInter.mp ht q
      rw [he, add_sub_cancel_right] at hq'
      exact hq' x.property
    have hlt := ncard_lt_ncard hJ
    rw [ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at hlt
    exact mem_iUnion.mpr ⟨⟨J.ncard, hlt⟩, rfl⟩
  have he : IsEmbedding (fun x : F => x.val + t) :=
    (Homeomorph.addRight t).isEmbedding.comp IsEmbedding.subtypeVal
  exact (he.codRestrict _ hz).hasCoveringDimLE (coveringDim_le_iff.mp
    (coveringDim_iUnion_fin_succ_le Z fun k => hasCoveringDimLE_rationalCoordStratum _ _))

/-- A closed subset with empty interior in a metrizable `(n + 1)`-manifold
has covering dimension at most `n`. -/
theorem hasCoveringDimLE_of_interior_eq_empty {X : Type*} [TopologicalSpace X]
    [MetrizableSpace X] {n : ℕ} (hX : ∀ x : X, IsLocallyEuclideanAt x (n + 1))
    {F : Set X} (hc : IsClosed F) (hi : interior F = ∅) : HasCoveringDimLE F n := by
  refine coveringDim_le_iff.mp (coveringDim_le_of_forall_exists_isOpen_of_metrizable fun x => ?_)
  obtain ⟨φ, hφ, hx⟩ := hX x
  let U : Set F := Subtype.val ⁻¹' range φ
  refine ⟨U, hφ.isOpen_range.preimage continuous_subtype_val, hx, coveringDim_le_iff.mpr ?_⟩
  have hi' : interior (φ ⁻¹' F) = ∅ := interior_eq_empty_iff_dense_compl.mpr
    ((interior_eq_empty_iff_dense_compl.mp hi).preimage hφ.isOpenMap)
  have hd := hasCoveringDimLE_of_interior_eq_empty_euclidean (hc.preimage hφ.continuous) hi'
  have hiU : IsEmbedding (fun u : U => u.val.val) :=
    IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  have he : IsEmbedding (fun u : U => (⟨u.val.val, u.property⟩ : range φ)) :=
    hiU.codRestrict (range φ) fun u => u.property
  let e := hφ.isEmbedding.toHomeomorph
  apply ((e.symm.isEmbedding.comp he).codRestrict (φ ⁻¹' F) ?_).hasCoveringDimLE hd
  intro u
  have eq : φ (e.symm ⟨u.val.val, u.property⟩) = u.val.val :=
    congrArg Subtype.val (e.apply_symm_apply _)
  exact (mem_preimage.mpr (eq.symm ▸ u.val.property))

end TopComb
