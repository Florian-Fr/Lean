module

public import TopComb.EquivariantDiagonal.ManifoldClasses
public import TopComb.TopologicalPach.NoncompactDiagonal

/-!
# The class of the diagonal of a connected manifold modulo two

Let `M` be a connected topological manifold of dimension `m ≥ 1`, not necessarily compact. The
cohomology of the pair `(M × M, (M × M) ∖ Δ)` with coefficients in `ℤ/2` is zero in degrees below
`m` (`TopComb.EquivariantDiagonal.acyclic_offDiag_of_connected`), it contains a class of degree `m`
whose restriction to the pair `(M, M ∖ x)` under `y ↦ (x, y)` is not zero for every point `x`
(`exists_isDiagonalCocycle_of_connected`), and there is only one nonzero class of degree `m`
(`eq_of_ne_zero_of_connected`).

These statements follow from the Thom isomorphism modulo two for local products, applied to the
first projection of `M × M`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Set TauCeti TopComb TopComb.InvolutionDegree
open Module AlgebraicTopology TopComb.HyperplaneCut

namespace TopComb.EquivariantDiagonal

set_option backward.isDefEq.respectTransparency false

local notation "kk" => ModuleCat.of (ZMod 2) (ZMod 2)

variable {M E : Type} [TopologicalSpace M] [T2Space M] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [ChartedSpace E M] [ConnectedSpace M] {m : ℕ}

include E in
/-- The first projection of `M × M` is a local product, and the fibre has a generator. -/
theorem connected_setup (hE : finrank ℝ E = m) :
    ∃ (x₀ : M) (V : M → Set M) (g : (TopPair.ofSubset
      ({x₀}ᶜ : Set (TopCat.of M))).singularCohomology kk (ZMod 2) kk m),
      IsLocalProduct (F := TopCat.of M) ({x₀}ᶜ : Set (TopCat.of M))
        (CartesianMonoidalCategory.fst (TopCat.of M) (TopCat.of M))
        (TopologicalPach.diagonalComplement (TopCat.of M)) V ∧
      BorelDimension.IsGenerator (k := ZMod 2) g := by
  obtain ⟨x₀⟩ : Nonempty M := inferInstance
  obtain ⟨V, hV⟩ := TopologicalPach.diagonal_isLocalProduct_noncompact (E := E) x₀
  obtain ⟨g, hg⟩ := TopologicalPach.exists_pointed_pair_generator x₀ hE
  exact ⟨x₀, V, g, hV, hg⟩

include E in
/-- Below the dimension the cohomology of the pair vanishes. -/
theorem acyclic_offDiag_of_connected (hE : finrank ℝ E = m) (hm : 0 < m) {j : ℕ} (hj : j < m) :
    Acyclic (offDiag M) j := by
  obtain ⟨x₀, V, g, hV, hg⟩ := connected_setup (M := M) hE
  exact acyclic_iff.2 (subsingleton_of_isLocalProduct hg hV hm hj)

include E in
/-- There is a diagonal cocycle. -/
theorem exists_isDiagonalCocycle_of_connected (hE : finrank ℝ E = m) (hm : 0 < m) :
    ∃ φ : Cochain (M × M) m, IsDiagonalCocycle φ := by
  obtain ⟨D, hD⟩ := TopologicalPach.exists_noncompact_manifold_diagonal_class (B := M) hE hm
  obtain ⟨φ, h, hφ⟩ := exists_cls_eq (X := M × M) (A := offDiag M) (n := m) D
  refine ⟨φ, h.1, h.2, fun x hx => ?_⟩
  refine TopologicalPach.pointedSlice_class_ne_zero hD x ?_
  have h1 := map_cls (slice x) (mapsTo_slice x) φ h (pull_cocycle (mapsTo_slice x) h)
  rw [(cls_eq_zero_iff _).2 hx, hφ] at h1
  exact h1

include E in
/-- There is only one nonzero class of degree `m`. -/
theorem eq_of_ne_zero_of_connected (hE : finrank ℝ E = m) (hm : 0 < m)
    {a b : RelCoh (offDiag M) m} (ha : a ≠ 0) (hb : b ≠ 0) : a = b := by
  obtain ⟨x₀, V, g, hV, hg⟩ := connected_setup (M := M) hE
  obtain ⟨D, hD⟩ := TopologicalPach.exists_noncompact_manifold_diagonal_class (B := M) hE hm
  have hbij := hD.bijective_pullbackCup hg hV (zero_add m)
  have : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace E M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : PathConnectedSpace (TopCat.of M) := this
  have key : ∀ c : RelCoh (offDiag M) m, c ≠ 0 → c = (TopPair.ofSubset
      (TopologicalPach.diagonalComplement (TopCat.of M))).pullbackCup kk
        (CartesianMonoidalCategory.fst (TopCat.of M) (TopCat.of M)) m 0 m (zero_add m) D
          (TopCat.singularCohomologyZeroOne (TopCat.of M)) := by
    intro c hc
    obtain ⟨u, rfl⟩ := hbij.2 c
    have h1 := eq_singularCohomologyZeroEval_smul_singularCohomologyZeroOne
      (X := TopCat.of M) x₀ u
    have h2 : ∀ s : ZMod 2, s ≠ 0 → s = 1 := by decide
    have h3 : singularCohomologyZeroEval (X := TopCat.of M) x₀ u ≠ 0 := fun h => hc (by
      rw [h1, h, zero_smul, map_zero])
    rw [h2 _ h3, one_smul] at h1
    exact congrArg _ h1
  rw [key a ha, key b hb]

end TopComb.EquivariantDiagonal
