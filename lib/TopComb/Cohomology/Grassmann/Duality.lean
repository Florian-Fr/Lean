module

public import TauCeti.Topology.Grassmannian.Tautological

@[expose] public section

/-!
# Duality of Grassmannians

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/GrassmannDuality.lean`.
-/

noncomputable section

namespace TopComb.Geometry

open TauCeti TauCeti.finiteGrassmannian
open scoped InnerProductSpace

variable {𝕜 : Type*} [RCLike 𝕜] {k l n : ℕ}

/-- Real or complex orthogonal complement, with the target rank specified by `k + l = n`. -/
def orthogonalPlane (h : k + l = n) (V : finiteGrassmannian 𝕜 k n) :
    finiteGrassmannian 𝕜 l n :=
  let e := WithLp.linearEquiv 2 𝕜 (Fin n → 𝕜)
  ⟨V.toEuclideanᗮ.map e.toLinearMap, (e.finrank_map_eq _).trans (by simp; omega)⟩

@[simp] theorem toEuclidean_orthogonalPlane (h : k + l = n) (V : finiteGrassmannian 𝕜 k n) :
    (orthogonalPlane h V).toEuclidean = V.toEuclideanᗮ := by
  ext x
  rw [mem_toEuclidean]
  exact Submodule.mem_map_equiv (e := WithLp.linearEquiv 2 𝕜 (Fin n → 𝕜)) _

theorem continuous_orthogonalPlane (h : k + l = n) :
    Continuous (orthogonalPlane (𝕜 := 𝕜) h) := by
  have emb := (continuous_starProjection_toEuclidean (𝕜 := 𝕜) (r := l) (N := n)).isClosedEmbedding
    (fun V W he ↦ toEuclidean_injective (by
      simpa only [Submodule.range_starProjection] using
        congrArg (fun f : EuclideanSpace 𝕜 (Fin n) →L[𝕜] EuclideanSpace 𝕜 (Fin n) ↦ f.range) he))
  apply emb.isEmbedding.isInducing.continuous_iff.2
  simpa only [Function.comp_def, toEuclidean_orthogonalPlane, Submodule.starProjection_orthogonal']
    using (continuous_one_sub_starProjection_toEuclidean (𝕜 := 𝕜) (r := k) (N := n))

/-- Orthogonal complementation is a homeomorphism of complementary Grassmannians. -/
def grassmannDuality (𝕜 : Type*) [RCLike 𝕜] (h : k + l = n) :
    finiteGrassmannian 𝕜 k n ≃ₜ finiteGrassmannian 𝕜 l n where
  toFun := orthogonalPlane h
  invFun := orthogonalPlane (k := l) (by omega)
  left_inv V := toEuclidean_injective (by simp)
  right_inv W := toEuclidean_injective (by simp)
  continuous_toFun := continuous_orthogonalPlane h
  continuous_invFun := continuous_orthogonalPlane _

end TopComb.Geometry
