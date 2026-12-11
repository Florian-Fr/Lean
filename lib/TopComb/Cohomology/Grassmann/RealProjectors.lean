module

public import TopComb.Cohomology.Grassmann.Defs
public import TopComb.Cohomology.LieGroups.LineRotation
public import TauCeti.LinearAlgebra.Matrix.Rank
import all TopComb.Cohomology.LieGroups.LineRotation

public section

/-!
# Grassmannians in projector coordinates

Real and complex Grassmannians in orthogonal projection coordinates.
A continuous family of real-valued complex projectors descends to an
actual family of real planes of the same rank.

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/RealGrassmannProjectors.lean`.
-/

noncomputable section
namespace TopComb.Geometry.PlaneMatrix
open Matrix TauCeti TauCeti.finiteGrassmannian ContinuousMap
open scoped InnerProductSpace
variable {𝕜 : Type} [RCLike 𝕜] {n k : ℕ} {X : Type} [TopologicalSpace X]

abbrev Mat (𝕜 : Type) (n : ℕ) := Matrix (Fin n) (Fin n) 𝕜
private abbrev T (𝕜 : Type) [RCLike 𝕜] (n : ℕ) := Matrix.toEuclideanCLM (𝕜 := 𝕜) (n := Fin n)

def proj (V : finiteGrassmannian 𝕜 k n) : Mat 𝕜 n := (T 𝕜 n).symm V.toEuclidean.starProjection

theorem proj_star (V : finiteGrassmannian 𝕜 k n) : star (proj V)=proj V := by
  unfold proj; rw [←map_star,(isSelfAdjoint_starProjection _).star_eq]

theorem proj_idem (V : finiteGrassmannian 𝕜 k n) : proj V * proj V = proj V := by
  unfold proj; rw [←map_mul,V.toEuclidean.isIdempotentElem_starProjection.eq]

private def plane (A : Mat 𝕜 n) (h : A.rank=k) : finiteGrassmannian 𝕜 k n :=
  ⟨A.mulVecLin.range,h⟩

private theorem range_eq (A : Mat 𝕜 n) (h : A.rank=k) :
    (plane A h).toEuclidean = (T 𝕜 n A).range := by
  ext v
  rw [mem_toEuclidean]
  constructor
  · rintro ⟨w,hw⟩
    exact ⟨WithLp.toLp 2 w,(WithLp.equiv 2 _).injective hw⟩
  · rintro ⟨w,rfl⟩
    exact ⟨WithLp.ofLp w,rfl⟩

private theorem proj_plane (A : Mat 𝕜 n) (h : A.rank=k) (hs : star A=A) (hi : A*A=A) :
    proj (plane A h) = A := by
  have hp : IsStarProjection (T 𝕜 n A) := ⟨by rw [IsIdempotentElem,←map_mul,hi],by rw [IsSelfAdjoint,←map_star,hs]⟩
  obtain ⟨_,eq⟩ := isStarProjection_iff_eq_starProjection_range.mp hp
  apply (T 𝕜 n).injective
  change (T 𝕜 n) ((T 𝕜 n).symm _) = (T 𝕜 n) A
  rw [StarAlgEquiv.apply_symm_apply]
  exact (congrArg (fun S : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n)) => S.starProjection) (range_eq A h)).trans eq.symm

theorem proj_rank (V : finiteGrassmannian 𝕜 k n) : (proj V).rank=k := by
  have h := range_eq (proj V) rfl
  rw [proj,StarAlgEquiv.apply_symm_apply,Submodule.range_starProjection] at h
  have rank := finrank_toEuclidean (plane (proj V) rfl)
  change (plane (proj V) rfl).toEuclidean = V.toEuclidean at h
  rw [h,finrank_toEuclidean] at rank
  exact rank.symm

theorem continuous_proj : Continuous (proj (𝕜 := 𝕜) (k := k) (n := n)) := by
  exact (T 𝕜 n).symm.toAlgEquiv.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional.comp
    continuous_starProjection_toEuclidean

theorem continuous_iff_proj (f : X → finiteGrassmannian 𝕜 k n) : Continuous f ↔ Continuous (proj ∘ f) := by
  constructor
  · exact continuous_proj.comp
  · intro h
    have embed := (continuous_starProjection_toEuclidean (𝕜 := 𝕜) (r := k) (N := n)).isClosedEmbedding
      (fun V W eq => toEuclidean_injective (by
        simpa only [Submodule.range_starProjection] using congrArg (fun P : EuclideanSpace 𝕜 (Fin n) →L[𝕜] _ => P.range) eq))
    apply embed.isEmbedding.isInducing.continuous_iff.2
    exact ((T 𝕜 n).toAlgEquiv.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional.comp h).congr
      (fun x => (T 𝕜 n).apply_symm_apply _)

abbrev complexify (n : ℕ) : Mat ℝ n →+* Mat ℂ n := Complex.ofRealHom.mapMatrix

theorem complexify_inj : Function.Injective (complexify n) := fun _ _ h =>
  Matrix.ext fun i j => Complex.ofReal_injective (congrFun (congrFun h i) j)

theorem complexify_star (A : Mat ℝ n) : complexify n (star A) = star (complexify n A) := by
  ext i j
  change ((star (A j i):ℝ):ℂ) = star ((A j i : ℝ):ℂ)
  simp

/-- Descend complex planes whose orthogonal projection matrices are real. -/
theorem descend (f : C(X,CGr k n)) (hr : ∀ x i j, ((proj (f x) i j).re : ℂ) = proj (f x) i j) :
    ∃ g : C(X,RGr k n), ∀ x, complexify n (proj (g x)) = proj (f x) := by
  let A (x : X) : Mat ℝ n := (proj (f x)).map Complex.re
  have eq (x) : complexify n (A x) = proj (f x) := Matrix.ext (hr x)
  have rk (x) : (A x).rank=k := ((A x).rank_map Complex.ofRealHom).symm.trans ((congrArg Matrix.rank (eq x)).trans (proj_rank (f x)))
  let g (x : X) := plane (A x) (rk x)
  have pg (x) : proj (g x)=A x := by
    apply proj_plane
    · apply complexify_inj
      rw [complexify_star,eq,proj_star]
    · apply complexify_inj
      rw [map_mul,eq,proj_idem]
  have hA : Continuous A := continuous_matrix fun i j =>
    Complex.continuous_re.comp ((continuous_apply_apply i j).comp (continuous_proj.comp f.continuous))
  exact ⟨⟨g,(continuous_iff_proj g).mpr (hA.congr fun x => (pg x).symm)⟩,fun x => (congrArg (complexify n) (pg x)).trans (eq x)⟩

end TopComb.Geometry.PlaneMatrix
