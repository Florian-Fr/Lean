module

public import TopComb.KTheory.BundleClass

/-!
# Whitney sums and bundle classes

The projection class of a Whitney sum is the sum of the two projection classes. Consequently
the map from finite-rank complex bundle cores to `K X` preserves direct sums (Atiyah,
*K-Theory*, §2.1). The trivial bundle of rank `n` has class `n`.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Matrix TauCeti
open TauCeti.FiniteRankBundleCore

namespace TopComb.KTheory

variable {X : Type} [TopologicalSpace X]

namespace BundleBridge

/-- Concatenation identifies the Whitney sum of two trivial cores with the trivial core of
the sum of their ranks. -/
def trivialSumIso (N M : ℕ) :
    whitneySum (trivial ℂ X N) (trivial ℂ X M) ≅ trivial ℂ X (N + M) :=
  constIso (fun _ => by
      change Set.univ ∩ Set.univ = (Set.univ : Set X)
      exact Set.inter_self _)
    (ContinuousLinearEquiv.refl ℂ (Fin (N + M) → ℂ)) (by
      intro i j x hi hj
      ext v : 1
      change (splitCoords (𝕜 := ℂ) N M).symm (splitCoords (𝕜 := ℂ) N M v) = v
      exact (splitCoords (𝕜 := ℂ) N M).symm_apply_apply v)

@[simp]
theorem fiberMap_trivialSumIso_hom (N M : ℕ) (x : X) :
    (trivialSumIso (X := X) N M).hom.fiberMap x =
      ContinuousLinearMap.id ℂ (Fin (N + M) → ℂ) := by
  unfold trivialSumIso
  erw [fiberMap_constIso_hom]
  rfl

@[simp]
theorem fiberMap_trivialSumIso_inv (N M : ℕ) (x : X) :
    (trivialSumIso (X := X) N M).inv.fiberMap x =
      ContinuousLinearMap.id ℂ (Fin (N + M) → ℂ) := by
  unfold trivialSumIso
  erw [fiberMap_constIso_inv]
  rfl

private theorem castAdd_ne_natAdd {N M : ℕ} (i : Fin N) (j : Fin M) :
    Fin.castAdd M i ≠ Fin.natAdd N j := by
  intro h
  have h' := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at h'
  omega

private theorem splitCoords_single_left {N M : ℕ} (j : Fin N) :
    splitCoords (𝕜 := ℂ) N M (Pi.single (Fin.castAdd M j) (1 : ℂ)) =
      (Pi.single j 1, 0) := by
  apply Prod.ext <;> funext i
  · simp [splitCoords_apply, Pi.single_apply]
  · simp [splitCoords_apply, Pi.single_apply, Ne.symm (castAdd_ne_natAdd j i)]

private theorem splitCoords_single_right {N M : ℕ} (j : Fin M) :
    splitCoords (𝕜 := ℂ) N M (Pi.single (Fin.natAdd N j) (1 : ℂ)) =
      (0, Pi.single j 1) := by
  apply Prod.ext <;> funext i
  · simp [splitCoords_apply, Pi.single_apply, castAdd_ne_natAdd i j]
  · simp [splitCoords_apply, Pi.single_apply]

/-- In concatenated coordinates the Whitney sum of two trivial-bundle endomorphisms is the
block diagonal of their matrices. -/
theorem homMatrix_whitneyMap {N M : ℕ} (f : trivial ℂ X N ⟶ trivial ℂ X N)
    (g : trivial ℂ X M ⟶ trivial ℂ X M) (x : X) :
    homMatrix ((trivialSumIso N M).inv ≫ whitneyMap f g ≫ (trivialSumIso N M).hom) x =
      reindex finSumFinEquiv finSumFinEquiv (fromBlocks (homMatrix f x) 0 0 (homMatrix g x)) := by
  ext i j
  simp only [homMatrix_apply, fiberMap_comp, fiberMap_trivialSumIso_hom,
    fiberMap_trivialSumIso_inv, fiberMap_whitneyMap]
  erw [LinearMap.toMatrix'_apply]
  change ((splitCoords (𝕜 := ℂ) N M).symm
    (f.fiberMap x ((splitCoords (𝕜 := ℂ) N M (Pi.single j 1)).1),
      g.fiberMap x ((splitCoords (𝕜 := ℂ) N M (Pi.single j 1)).2))) i = _
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · rw [splitCoords_single_left, splitCoords_symm_apply]
      erw [Fin.append_left]
      simp only [reindex_apply, submatrix_apply, finSumFinEquiv_symm_apply_castAdd]
      exact (LinearMap.toMatrix'_apply (f.fiberMap x).toLinearMap i j).symm
    · rw [splitCoords_single_right, splitCoords_symm_apply]
      erw [Fin.append_left]
      simp only [reindex_apply, submatrix_apply, finSumFinEquiv_symm_apply_castAdd,
        finSumFinEquiv_symm_apply_natAdd]
      change f.fiberMap x 0 i = 0
      rw [map_zero]
      rfl
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · rw [splitCoords_single_left, splitCoords_symm_apply]
      erw [Fin.append_right]
      simp only [reindex_apply, submatrix_apply, finSumFinEquiv_symm_apply_castAdd,
        finSumFinEquiv_symm_apply_natAdd]
      change g.fiberMap x 0 i = 0
      rw [map_zero]
      rfl
    · rw [splitCoords_single_right, splitCoords_symm_apply]
      erw [Fin.append_right]
      simp only [reindex_apply, submatrix_apply, finSumFinEquiv_symm_apply_natAdd]
      exact (LinearMap.toMatrix'_apply (g.fiberMap x).toLinearMap i j).symm

namespace ProjectionPresentation

variable {A D : FiniteRankBundleCore ℂ X} {N M : ℕ} {P : Proj X N} {Q : Proj X M}

/-- The block sum of projection families presents the Whitney sum of the represented bundles
(Atiyah, *K-Theory*, §2.1). -/
def whitneySum (s : ProjectionPresentation A P) (t : ProjectionPresentation D Q) :
    ProjectionPresentation (FiniteRankBundleCore.whitneySum A D) (P.blockSum Q) where
  inclusion := whitneyMap s.inclusion t.inclusion ≫ (trivialSumIso N M).hom
  retraction := (trivialSumIso N M).inv ≫ whitneyMap s.retraction t.retraction
  inclusion_retraction := by
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← whitneyMap_comp, s.inclusion_retraction, t.inclusion_retraction, whitneyMap_id]
  retraction_inclusion := by
    simp only [Category.assoc]
    rw [← Category.assoc (whitneyMap s.retraction t.retraction), ← whitneyMap_comp,
      s.retraction_inclusion, t.retraction_inclusion]
    apply homMatrix_injective
    ext x i j
    rw [homMatrix_whitneyMap]
    simp only [homMatrix_matrixHom]
    change (reindex finSumFinEquiv finSumFinEquiv
      (fromBlocks (P x) 0 0 (Q x))) i j = (P.blockSum Q x) i j
    rfl

/-- The identity projection presents the trivial bundle. -/
def trivial (N : ℕ) :
    ProjectionPresentation (FiniteRankBundleCore.trivial ℂ X N) (Proj.one X N) where
  inclusion := 𝟙 _
  retraction := 𝟙 _
  inclusion_retraction := Category.id_comp _
  retraction_inclusion := by
    apply homMatrix_injective
    apply ContinuousMap.ext
    intro x
    rw [homMatrix_comp, homMatrix_id, homMatrix_matrixHom]
    change (1 : Mat N) * 1 = 1
    exact mul_one _

end ProjectionPresentation

end BundleBridge

variable [CompactSpace X] [T2Space X]

/-- The Whitney sum of complex bundle cores represents addition of bundle classes
(Atiyah, *K-Theory*, §2.1). -/
theorem bundleToVect_whitneySum (A D : FiniteRankBundleCore ℂ X) :
    bundleToVect (whitneySum A D) = bundleToVect A + bundleToVect D := by
  rw [bundleToVect_eq ((BundleBridge.presentation A).2.2.whitneySum
    (BundleBridge.presentation D).2.2), Proj.toVect_blockSum]
  rfl

/-- Direct sum of complex bundle cores is addition in K-theory
(Atiyah, *K-Theory*, §2.1). -/
theorem bundleToK_whitneySum (A D : FiniteRankBundleCore ℂ X) :
    bundleToK (whitneySum A D) = bundleToK A + bundleToK D := by
  simp only [bundleToK, bundleToVect_whitneySum, map_add]

/-- The trivial bundle of rank `N` represents `N` in the bundle semiring
(Atiyah, *K-Theory*, §2.1). -/
theorem bundleToVect_trivial (N : ℕ) : bundleToVect (trivial ℂ X N) = (N : Vect X) := by
  rw [bundleToVect_eq (BundleBridge.ProjectionPresentation.trivial N),
    Proj.toVect_one_eq_natCast]

/-- The trivial bundle of rank `N` represents `N` in K-theory (Atiyah, *K-Theory*, §2.1). -/
theorem bundleToK_trivial (N : ℕ) : bundleToK (trivial ℂ X N) = (N : K X) := by
  simp only [bundleToK, bundleToVect_trivial, map_natCast]

end TopComb.KTheory
