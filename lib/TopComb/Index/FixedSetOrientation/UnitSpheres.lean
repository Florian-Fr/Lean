module

public import TopComb.Index.EquivHopf.ConeIndex
public import TopComb.Index.OrbitDegree.LocallyLinear
public import TopComb.Index.OrbitDegreeCorollaries.SphereCongruence
public import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Unit spheres of representations as locally linear manifolds

Let a finite group `Γ` act orthogonally on `W` and `V`. The action on the unit sphere of `W` is
locally linear, and for a subgroup `K` with `dim W^K = dim V^K ≥ 2` the fixed set of `K` in the unit
sphere of `W` and the unit sphere of `V^K` are connected oriented manifolds of the same dimension.

* `TopComb.OrbitDegree.isLocallyLinear_sphereAction`: the action is locally linear;
* `TopComb.OrbitDegree.nonempty_fixedRow_sphere`: the data for the degrees on the fixed sets.
-/

@[expose] public section

noncomputable section

open Set Topology Metric Module TauCeti MulAction
open scoped Manifold ContDiff

namespace TopComb.OrbitDegree

variable {Γ : Type*} [Group Γ] {W V : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The action on the unit sphere of an orthogonal representation is locally linear.** -/
theorem isLocallyLinear_sphereAction [Finite Γ] (σ : Γ →* (W ≃ₗᵢ[ℝ] W)) :
    letI := sphereAction σ
    IsLocallyLinear Γ (sphere (0 : W) 1) := by
  let _ := sphereAction σ
  rcases Nat.eq_zero_or_pos (finrank ℝ W) with h | h
  · intro a
    have : Subsingleton W := finrank_zero_iff.mp h
    have h₁ := mem_sphere_zero_iff_norm.mp a.2
    rw [Subsingleton.elim (a : W) 0, norm_zero] at h₁
    exact (zero_ne_one h₁).elim
  · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
    have : Fact (finrank ℝ W = n + 1) := ⟨hn⟩
    have : ContMDiffConstSMul (𝓡 n) ∞ Γ (sphere (0 : W) 1) := ⟨fun g =>
      ContMDiff.codRestrict_sphere (f := fun x : sphere (0 : W) 1 => σ g (x : W))
        ((σ g).toContinuousLinearEquiv.contDiff.contMDiff.comp contMDiff_coe_sphere) _⟩
    exact isLocallyLinear_of_contMDiff (𝓡 n)

/-- **The data for the degrees on the fixed sets of unit spheres**, for `dim W^K = dim V^K ≥ 2`. -/
theorem nonempty_fixedRow_sphere (σ : Γ →* (W ≃ₗᵢ[ℝ] W)) (ρ : Γ →* (V ≃ₗᵢ[ℝ] V)) (K : Subgroup Γ)
    {m : ℕ} (hW : finrank ℝ (fixedVec σ K) = m + 1 + 1)
    (hV : finrank ℝ (fixedVec ρ K) = m + 1 + 1) :
    letI := sphereAction σ
    Nonempty (FixedRow ρ (sphere (0 : W) 1) K) := by
  let _ := sphereAction σ
  have : Fact (finrank ℝ (fixedVec σ K) = m + 1 + 1) := ⟨hW⟩
  have : Fact (finrank ℝ (fixedVec ρ K) = m + 1 + 1) := ⟨hV⟩
  obtain ⟨oW⟩ := HomologicalOrientation.nonempty_of_simplyConnectedSpace (M := fixedVec σ K) hW
  obtain ⟨oV⟩ := HomologicalOrientation.nonempty_of_simplyConnectedSpace (M := fixedVec ρ K) hV
  let e := fixedSphereEquiv (ρ := σ) (fun _ _ => rfl) K
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin (m + 1)))
    (fixedSubMulAction K (sphere (0 : W) 1)) := e.symm.chartedSpace
  have : ConnectedSpace (sphere (0 : fixedVec σ K) 1) :=
    BoundaryDegree.connectedSpace_sphere (m := m)
  exact ⟨{
    E := EuclideanSpace ℝ (Fin (m + 1))
    connectedSpace := e.symm.surjective.connectedSpace e.symm.continuous
    m := m
    finrank_eq := finrank_euclideanSpace_fin
    o := (EquivHopf.sphereBoundaryOrientation (m := m) oW).comap e.isOpenEmbedding
    oS := EquivHopf.sphereBoundaryOrientation (m := m) oV }⟩

end TopComb.OrbitDegree
