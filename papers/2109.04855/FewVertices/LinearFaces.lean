module

public import FewVertices.Defs
public import TopComb.PLTop.PolyBasic

@[expose] public section

/-! # Linear realizations take faces to the hulls of their vertices -/

noncomputable section
namespace FewVertices

open TopComb Finset

theorem affineImage_face {N d : ℕ} (p : Fin (N+1) → Point d) (s : Finset (Fin (N+1))) :
    (fun x : Fin (N+1) → ℝ => ∑ v, x v • p v) '' face s = convexHull ℝ (p '' (s : Set _)) := by
  classical
  let L : (Fin (N+1) → ℝ) →ₗ[ℝ] Point d :=
    ∑ v, (LinearMap.proj v : (Fin (N+1) → ℝ) →ₗ[ℝ] ℝ).smulRight (p v)
  have hL (x : Fin (N+1) → ℝ) : L x = ∑ v, x v • p v := by simp [L, LinearMap.sum_apply]
  change (fun x => ∑ v, x v • p v) '' face s = _
  simp_rw [← hL]
  change L '' face s = _
  rw [face_eq_convexHull, L.image_convexHull, Set.image_image]
  congr 1
  apply Set.image_congr
  intro v _
  simp [hL, Pi.single_apply, ite_smul]

end FewVertices
