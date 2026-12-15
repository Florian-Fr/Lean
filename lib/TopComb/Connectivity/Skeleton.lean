module

public import PaperLib.AlgebraicTopology.SimplicialComplex.GroupComplexity
public import TauCeti.AlgebraicTopology.Homotopy.Relative.Skeleton
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Skeleton
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Subcomplex
public import TauCeti.Topology.Homotopy.HomotopyGroup.BasepointChange

/-!
# Connectivity of a simplicial complex is detected by a skeleton

A simplicial complex is `k`-connected if and only if its `(k + 1)`-skeleton is: Proposition 4.4.2
of J. Matoušek, *Using the Borsuk–Ulam Theorem* (Universitext, 2003). In the library's
convention `IsConnBelow m X` (`X` is `(m - 1)`-connected) this reads
`IsConnBelow m ‖K‖ ↔ IsConnBelow m ‖K^{≤ m}‖` for every `m`, including `m = 0`
(nonemptiness, `k = -1`).

The proof uses that the inclusion of the `m`-skeleton of a CW complex is an `m`-connected map
(Hatcher, Corollary 4.12; TauCeti's `isNConnected_inclusion_skeletonLT`) in the CW structure of
the realization, whose `m`-skeleton is the realization of the simplicial `m`-skeleton.
-/

@[expose] public section

noncomputable section

open Set Topology TopologicalSpace TauCeti

namespace TopComb

/-- An `n`-connected map `X → Y` transfers `(m - 1)`-connectedness in both directions, for
`m ≤ n`. -/
theorem isConnBelow_iff_of_isNConnected {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : C(X, Y)} {n : ℕ} (hf : f.IsNConnected n) {m : ℕ} (hmn : m ≤ n) :
    IsConnBelow m X ↔ IsConnBelow m Y := by
  constructor
  · rintro ⟨⟨x⟩, hX⟩
    refine ⟨⟨f x⟩, fun y k hk => ?_⟩
    obtain ⟨x', ⟨γ⟩⟩ := hf.exists_joined y
    have := hX x' k hk
    have hs : Subsingleton (HomotopyGroup (Fin k) Y (f x')) :=
      (hf.surjective k (by omega) x').subsingleton
    exact (homotopyGroupEquivOfPath γ).symm.subsingleton
  · rintro ⟨⟨y⟩, hY⟩
    obtain ⟨x, -⟩ := hf.exists_joined y
    refine ⟨⟨x⟩, fun x' k hk => ?_⟩
    have := hY (f x') k hk
    exact (hf.injective k (by omega) x').subsingleton

open AbstractSimplicialComplex in
/-- **Proposition 4.4.2** of J. Matoušek, *Using the Borsuk–Ulam Theorem*: a simplicial complex
is `(m - 1)`-connected if and only if its `m`-skeleton is. -/
theorem isConnBelow_realization_iff_skeleton {ι : Type*} (K : AbstractSimplicialComplex ι)
    (m : ℕ) : IsConnBelow m K.Realization ↔ IsConnBelow m (K.skeleton m).Realization := by
  classical
  let _ : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  let _ := realizationCWComplex K
  let A : Set K.Realization := {x | x.1.support.card ≤ m + 1}
  have hA : (RelCWComplex.skeletonLT (univ : Set K.Realization) (m + 1) : Set _) = A := by
    rw [skeletonLT_realizationCWComplex]
    ext x
    simp only [mem_ofPred_eq, A]
    norm_cast
  have hf := isNConnected_inclusion_skeletonLT hA (subset_univ A)
  rw [IsConnBelow.homeomorph_iff (Homeomorph.Set.univ _).symm,
    ← isConnBelow_iff_of_isNConnected hf le_rfl]
  refine IsConnBelow.homeomorph_iff ?_ m
  exact ((isClosedEmbedding_realizationMap (K.skeleton_le m)).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (range_realizationMap_skeleton K m))).symm

end TopComb
