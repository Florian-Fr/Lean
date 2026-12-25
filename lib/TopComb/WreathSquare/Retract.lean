module

public import TopComb.WreathSquare.DiagonalInjective
public import TopComb.WreathSquare.Tower
public import TopComb.EquivariantRetracts.Basic
import TopComb.EquivariantRetracts.Products
import TopComb.Dimension.Sphere

@[expose] public section

/-!
# `(X × X × S^k)/±` is a Euclidean neighbourhood retract

* `WreathSquare.isENR`: if `X` is a Euclidean neighbourhood retract, then so is `WreathSquare X k`,
  the orbit space of `X × X × S^k` under the free involution `(x, y, s) ↦ (y, x, -s)`.
* `WreathTower.isEuclideanNeighborhoodRetract`: the iterated spaces `WreathTower k m` are Euclidean
  neighbourhood retracts.
* `WreathTower.exists_pull_diagonal_injective`, `WreathTower.eq_zero_of_pull_diagonal_eq_zero`: the
  results of `TopComb.WreathSquare.DiagonalInjective` for the spaces `X = WreathTower l m`.
-/

noncomputable section

namespace TopComb

open Height Topology Examples MulAction
open scoped Manifold ContDiff
open TopComb.Postnikov (pull)

namespace WreathSquare

variable {X : Type} [TopologicalSpace X] {k n : ℕ}

theorem Cover.isENR (hX : IsENR X) : IsENR (Cover X k) := by
  have hS : IsENR (Sphere k) :=
    Or.inr (isEuclideanNeighborhoodRetract_sphere (EuclideanSpace ℝ (Fin (k + 1))) (by simp))
  exact hX.prod (hX.prod hS)

omit [TopologicalSpace X] in
/-- The stabilizers of the action on `X × X × S^k` are trivial. -/
theorem Cover.stabilizer_eq_bot (p : Cover X k) : stabilizer ℤˣ p = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).mpr fun g hg ↦ ?_
  rcases Int.units_eq_one_or g with rfl | rfl
  · rfl
  · exact absurd (congrArg (fun q : X × X × Sphere k ↦ q.2.2) hg).symm (ne_neg p.2.2)

/-- **`(X × X × S^k)/±` is a Euclidean neighbourhood retract** if `X` is one (the empty space is
allowed). -/
theorem isENR (hX : IsENR X) : IsENR (WreathSquare X k) := by
  have h : IsENR (Cover X k) := Cover.isENR hX
  have hG : TopologicalGroup.IsFiniteDimRealLieGroup ℤˣ := by
    let _ : ChartedSpace (EuclideanSpace ℝ (Fin 0)) ℤˣ := ChartedSpace.ofDiscreteTopology
    have : IsManifold (𝓡 0) ∞ ℤˣ := IsManifold.of_discreteTopology _
    have : LieGroup (𝓡 0) ∞ ℤˣ :=
      { contMDiff_mul := contMDiff_of_discreteTopology
        contMDiff_inv := contMDiff_of_discreteTopology }
    exact isFiniteDimRealLieGroup_of_lieGroup (𝓡 0) ℤˣ
  refine IsGENR.isENR_orbitSpace hG ((isGENR_iff hG).mpr ⟨h.metrizableSpace, h.separableSpace,
    h.exists_hasCoveringDimLE, h.locallyCompactSpace, ?_, fun p ↦ ?_⟩)
  · refine (Set.finite_singleton (OrbitType.mk (⊥ : Subgroup ℤˣ))).subset ?_
    rintro _ ⟨p, rfl⟩
    exact congrArg OrbitType.mk (Cover.stabilizer_eq_bot p)
  · rw [Cover.stabilizer_eq_bot]
    refine h.of_retract (i := Subtype.val) (p := fun p ↦ ⟨p, fun g hg ↦ ?_⟩)
      continuous_subtype_val (continuous_id.subtype_mk _) fun _ ↦ rfl
    exact (congrArg (· • p) (Subgroup.mem_bot.mp hg)).trans (one_smul _ p)

theorem isEuclideanNeighborhoodRetract (hX : IsEuclideanNeighborhoodRetract X) :
    IsEuclideanNeighborhoodRetract (WreathSquare X k) := by
  have : Nonempty X := (isEuclideanNeighborhoodRetract_iff.mp hX).1
  exact (isENR (Or.inr hX)).resolve_left (not_isEmpty_iff.mpr inferInstance)

end WreathSquare

namespace WreathTower

/-- **The spaces `WreathTower k m` are Euclidean neighbourhood retracts.** -/
theorem isEuclideanNeighborhoodRetract (k m : ℕ) :
    IsEuclideanNeighborhoodRetract (WreathTower k m) := by
  induction m with
  | zero =>
    exact ⟨0, fun _ ↦ 0, Set.univ, fun _ ↦ default, .of_subsingleton _, isOpen_univ,
      Set.subset_univ _, continuousOn_const, fun _ ↦ Subsingleton.elim _ _⟩
  | succ m ih => exact WreathSquare.isEuclideanNeighborhoodRetract ih

/-- Restriction to the diagonal for `X = WreathTower l m`: for some `M` it is injective on
`Hʲ(WreathSquare X k; 𝔽₂)` if `2 l (2^m - 1) < j` and `j + M ≤ k`. -/
theorem exists_pull_diagonal_injective (l m : ℕ) :
    ∃ M, ∀ k j, 2 * topDegree l m < j → j + M ≤ k →
      Function.Injective (pull (WreathSquare.diagonal (WreathTower l m) k) R j) :=
  WreathSquare.exists_pull_diagonal_injective (isEuclideanNeighborhoodRetract l m)
    (subsingleton_cohomology l m)

/-- A family of classes `y_k ∈ Hʲ(WreathSquare X k; 𝔽₂)`, `X = WreathTower l m`,
`j > 2 l (2^m - 1)`, compatible with the inclusions and with zero restriction to the diagonal for
all large `k`, is zero. -/
theorem eq_zero_of_pull_diagonal_eq_zero {l m j : ℕ} (hj : 2 * topDegree l m < j)
    (y : ∀ k, H (WreathSquare (WreathTower l m) k) j)
    (hy : ∀ k, pull (WreathSquare.inclusion (WreathTower l m) k) R j (y (k + 1)) = y k)
    (hδ : ∃ K, ∀ k, K ≤ k → pull (WreathSquare.diagonal (WreathTower l m) k) R j (y k) = 0)
    (k : ℕ) : y k = 0 :=
  WreathSquare.eq_zero_of_pull_diagonal_eq_zero (isEuclideanNeighborhoodRetract l m)
    (subsingleton_cohomology l m) hj y hy hδ k

end WreathTower

end TopComb
