module

public import TopComb.AlgebraicHelly.ShatterSingularChains

/-!
# Witnesses contribute independent rank

The ordinary singular augmentation kills every boundary in degree zero.
A retained witness therefore gives a nonzero component of the dual homology
map from a larger chain diagram to a finite smaller diagram.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicTopology Convexity

universe u

namespace TopComb.AlgebraicHelly

variable (X : TopCat.{u}) (K : Type u) [Field K]

/-- The augmentation: the sum of the coefficients of a chain of degree zero. -/
def shatterSingularAugmentation : SingularChainSpace X K 0 →ₗ[K] K :=
  Finsupp.lsum K (fun _ => LinearMap.id)

@[simp]
theorem shatterSingularAugmentation_single
    (σ : C(StdSimplex ℝ (Fin 1), X)) (a : K) :
    shatterSingularAugmentation X K (Finsupp.single σ a) = a := by
  simp [shatterSingularAugmentation, Finsupp.lsum_single]

theorem shatterSingularAugmentation_boundary :
    (shatterSingularAugmentation X K).comp (singularBoundary X K 0) = 0 := by
  apply Finsupp.lhom_ext'
  intro σ
  apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, singularBoundary_single, map_sum,
    map_zsmul, shatterSingularAugmentation_single, LinearMap.zero_apply]
  simp

section Generic

variable {F I : Type*} [Field F] [Preorder I]
variable {V : ℕ → Type*} [∀ q, AddCommGroup (V q)] [∀ q, Module F (V q)]
variable {bd : ∀ q, V (q+1) →ₗ[F] V q}
variable (D : SubchainDiagram (ι := I) bd) (i : I)
variable (a : V 0 →ₗ[F] F) (ha : a.comp (bd 0) = 0)

/-- An augmentation vanishing on boundaries descends to zero-dimensional homology. -/
def homologyAugmentationOfMap :
    SubchainDiagram.homologySpace D i 0 →ₗ[F] F :=
  (SubchainDiagram.cycleBoundaries D i 0).liftQ
    (a.comp (SubchainDiagram.cycleSpace D i 0).subtype)
    (by
      intro z hz
      change a z.val = 0
      have hz' : z.val ∈ Submodule.map (bd 0) (D.V i 1) := hz
      obtain ⟨y,_,hy⟩ := Submodule.mem_map.mp hz'
      rw [← hy]
      exact DFunLike.congr_fun ha y)

@[simp]
theorem homologyAugmentationOfMap_mk (z : SubchainDiagram.cycleSpace D i 0) :
    homologyAugmentationOfMap D i a ha (Submodule.Quotient.mk z) = a z.val := rfl

variable {D E : SubchainDiagram (ι := I) bd}

/-- A nonzero augmentation on the old chain guarantees positive rank
of the dual homology map to that chain diagram. -/
theorem homologyDual_rank_pos_of_augmentation (ha : a.comp (bd 0) = 0) (hDE : ∀ i q, D.V i q ≤ E.V i q)
    (i : I) (hD : (D.V i 0).FG) (z0 : V 0) (hz0 : z0 ∈ D.V i 0)
    (hval : a z0 = 1) :
    1 ≤ Module.finrank F (LinearMap.range (SubchainDiagram.homologyMap hDE i 0).dualMap) := by
  let _ : Module.Finite F (D.V i 0) := Module.Finite.iff_fg.mpr hD
  let _ : Module.Finite F (SubchainDiagram.cycleSpace D i 0) :=
    Module.Finite.of_injective (Submodule.inclusion inf_le_left)
      (Submodule.inclusion_injective inf_le_left)
  let _ : Module.Finite F (SubchainDiagram.homologySpace D i 0) := Module.Finite.quotient F _
  let z : SubchainDiagram.cycleSpace D i 0 := ⟨z0, ⟨hz0, Submodule.mem_top⟩⟩
  let g := (SubchainDiagram.homologyMap hDE i 0).dualMap
  let y := g (homologyAugmentationOfMap E i a ha)
  have hy : y (Submodule.Quotient.mk z) = 1 := by
    change homologyAugmentationOfMap E i a ha
      (SubchainDiagram.homologyMap hDE i 0 (Submodule.Quotient.mk z)) = 1
    rw [SubchainDiagram.homologyMap, Submodule.mapQ_apply, homologyAugmentationOfMap_mk]
    exact hval
  have hn : y ≠ 0 := by
    intro h0
    rw [h0, LinearMap.zero_apply] at hy
    exact zero_ne_one hy
  have hntr : Nontrivial (LinearMap.range g) := ⟨⟨⟨y,⟨_,rfl⟩⟩,0,fun h => hn (congrArg Subtype.val h)⟩⟩
  exact Nat.one_le_iff_ne_zero.mpr (ne_of_gt (Module.finrank_pos_iff.mpr hntr))

end Generic

variable {ι : Type u} [Preorder ι]
variable {D E : SubchainDiagram (K := K) (C := SingularChainSpace X K)
    (ι := ι) (singularBoundary X K)}

/-- A witness singular 0-simplex in the smaller finite diagram gives a
positive-rank dual homology map from any larger diagram. -/
theorem shatter_witness_dual_rank_pos (hDE : ∀ i q, D.V i q ≤ E.V i q)
    (i : ι) (hD : (D.V i 0).FG)
    (σ : C(StdSimplex ℝ (Fin 1), X)) (hσ : Finsupp.single σ (1:K) ∈ D.V i 0) :
    1 ≤ Module.finrank K
      (LinearMap.range (SubchainDiagram.homologyMap hDE i 0).dualMap) :=
  homologyDual_rank_pos_of_augmentation (shatterSingularAugmentation X K)
    (shatterSingularAugmentation_boundary X K) hDE i hD _ hσ
    (shatterSingularAugmentation_single X K σ 1)

end TopComb.AlgebraicHelly
