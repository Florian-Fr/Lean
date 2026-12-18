module

public import TopComb.Dimension.NerveMap
public import TopComb.Homotopy.RelativeExtension
public import TopComb.Homotopy.BorsukExtension
public import PaperLib.AlgebraicTopology.SimplicialComplex.GroupComplexity

/-!
# Extending maps into connected compact polyhedra

`TopComb.exists_extension_of_hasCoveringDimLE`: let `X` be paracompact Hausdorff with
`dim X ≤ n` (PaperLib's `HasCoveringDimLE`) and let `L` be a simplicial complex on a finite vertex
type whose realization is `(n - 1)`-connected. Every map from a closed subset `A ⊆ X` to `|L|`
extends to `X`. The form `TopComb.exists_extension_of_hasCoveringDimLE_of_homeomorph` takes a space
homeomorphic to `|L|`.

This is Lemma II.9.1 of G. E. Bredon, *Introduction to Compact Transformation Groups* (p. 104).
The proof follows the book: the map is homotopic to a map that factors through the nerve of a
partition of unity on `A` (`TopComb.exists_partitionOfUnity_homotopic_vertexSimplicialMap`), the
factor extends over the nerve of the partition on `X`
(`TopComb.HomotopyExtension.exists_extension_realizationMap_of_isConnBelow`), and Borsuk's theorem
(`TopComb.HomotopyExtension.exists_extension_of_homotopic`) extends the given map.
-/

@[expose] public section

noncomputable section

open Set AbstractSimplicialComplex

namespace TopComb

variable {X : Type*} [TopologicalSpace X] {n : ℕ}

/-- **Maps into `(n - 1)`-connected compact polyhedra extend over spaces of dimension at most
`n`.** Let `X` be paracompact Hausdorff with `dim X ≤ n`, `A ⊆ X` closed, and `L` a simplicial
complex on a finite vertex type whose realization is `(n - 1)`-connected. Every map `A → |L|`
extends to a map `X → |L|`. -/
theorem exists_extension_of_hasCoveringDimLE [ParacompactSpace X] [T2Space X]
    (hdim : HasCoveringDimLE X n) {V : Type*} [Finite V] (L : AbstractSimplicialComplex V)
    (hL : TopologicalSpace.IsConnBelow n L.Realization) {A : Set X} (hA : IsClosed A)
    (φ : C(A, L.Realization)) :
    ∃ F : C(X, L.Realization), ∀ a : A, F a = φ a := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Nonempty V := by
    obtain ⟨y⟩ := hL.1
    obtain ⟨v, -⟩ := HomotopyExtension.support_nonempty L y
    exact ⟨v⟩
  obtain ⟨ρ, ψ, hdimρ, hφ⟩ :=
    exists_partitionOfUnity_homotopic_vertexSimplicialMap hdim (Set.toFinite L.faces) hA φ
  obtain ⟨F, hF⟩ := HomotopyExtension.exists_extension_realizationMap_of_isConnBelow
    (Nerve.partitionNerve ρ) (Nerve.partitionNerveOn_mono ρ (subset_univ A)) (hdimρ univ) hL
    ψ.realizationMap
  refine HomotopyExtension.exists_extension_of_homotopic L hA hφ
    ⟨F.comp (Nerve.partitionNerveMap ρ), fun a => ?_⟩
  rw [ContinuousMap.comp_apply, ← Nerve.realizationMap_partitionNerveMapOn_univ, ← hF]
  rfl

/-- **Maps into spaces homeomorphic to `(n - 1)`-connected compact polyhedra extend over spaces of
dimension at most `n`.** The form of `TopComb.exists_extension_of_hasCoveringDimLE` for a space
`Y` homeomorphic to the realization of a simplicial complex on a finite vertex type. -/
theorem exists_extension_of_hasCoveringDimLE_of_homeomorph [ParacompactSpace X] [T2Space X]
    (hdim : HasCoveringDimLE X n) {V : Type*} [Finite V] (L : AbstractSimplicialComplex V)
    {Y : Type*} [TopologicalSpace Y] (e : L.Realization ≃ₜ Y)
    (hY : TopologicalSpace.IsConnBelow n Y) {A : Set X} (hA : IsClosed A) (φ : C(A, Y)) :
    ∃ F : C(X, Y), ∀ a : A, F a = φ a := by
  have hL : TopologicalSpace.IsConnBelow n L.Realization :=
    (TopologicalSpace.IsConnBelow.homeomorph_iff e n).2 hY
  obtain ⟨F, hF⟩ := exists_extension_of_hasCoveringDimLE hdim L hL hA
    ((e.symm : C(Y, L.Realization)).comp φ)
  refine ⟨(e : C(L.Realization, Y)).comp F, fun a => ?_⟩
  simp [hF]

end TopComb
