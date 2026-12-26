module

public import TopComb.GCW.Lefschetz.FiniteOrderDeterminant
public import TopComb.Index.OrientationCalculus
public import TopComb.NormalFieldCuts.FixedSetBundles
public import TopComb.NormalFieldCuts.InteriorCut

/-!
# The rank of the normal space at the zeros of a transverse normal field

Let `T` be a smooth involution of a manifold `X`, `x` a fixed point and `ν_x` the normal space of
the fixed set.

* `TopComb.NormalFieldCuts.even_finrank_normalSpace`: if `T` preserves an orientation of `X`, the
  dimension of `ν_x` is even;
* `TopComb.NormalFieldCuts.IsTransverseField.two_mul_finrank_le`: at a zero of a transverse normal
  field `2 dim ν_x ≤ dim X`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Manifold Module TauCeti TauCeti.HomologicalOrientation

open scoped ContDiff

namespace TopComb.NormalFieldCuts

section Rank

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H₀ : Type*} [TopologicalSpace H₀]
  {I : ModelWithCorners ℝ E H₀} {X : Type*} [TopologicalSpace X] [ChartedSpace H₀ X] {T : X → X}

/-- **The rank at a zero.** At a zero `y` of a transverse normal field `dim ν_y` is at most the
dimension of the fixed set, so `2 dim ν_y ≤ dim X`. -/
theorem IsTransverseField.two_mul_finrank_le [FiniteDimensional ℝ E] [IsManifold I ∞ X]
    {ξ : ∀ x : X, TangentSpace I x} (ht : IsTransverseField I T ξ) {y : X}
    (hy : y ∈ zeroSet I T ξ) : 2 * finrank ℝ (normalSpace I T y) ≤ finrank ℝ E := by
  let A' : E →L[ℝ] E := mfderiv I I T y
  let L' : E →L[ℝ] E := fieldDeriv I ξ y
  let A : E →ₗ[ℝ] E := A'
  let L : E →ₗ[ℝ] E := L'
  let N : Submodule ℝ E := normalSpace I T y
  let F : Submodule ℝ E := LinearMap.eqLocus A .id
  have h1 : N ≤ F.map L := fun w hw => by
    obtain ⟨v, hv, hvw⟩ := ht y hy w hw
    exact ⟨v, hv, hvw⟩
  have h2 : finrank ℝ N ≤ finrank ℝ F :=
    (Submodule.finrank_mono h1).trans (Submodule.finrank_map_le L F)
  have h3 : Disjoint F N := by
    refine Submodule.disjoint_def.2 fun v hv hv' => ?_
    have h4 : A v = v := hv
    have h5 : A v = -v := hv'
    have h6 : (2 : ℝ) • v = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.1 (h4.symm.trans h5)
    exact (smul_eq_zero.1 h6).resolve_left two_ne_zero
  have h4 := Submodule.finrank_add_finrank_le_of_disjoint h3
  have h5 : finrank ℝ N = finrank ℝ (normalSpace I T y) := rfl
  omega

end Rank

section Parity

variable {N : ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanSpace ℝ (Fin N)) X] [IsManifold (𝓡 N) ∞ X] {S : X → X}

/-- **Involutions that preserve an orientation** have a fixed set of even codimension. -/
theorem even_finrank_normalSpace (hS : Function.Involutive S)
    (hsm : ContMDiff (𝓡 N) (𝓡 N) ∞ S)
    {o : HomologicalOrientation X (EuclideanSpace ℝ (Fin N)) N} (hSe : IsOpenEmbedding S)
    (ho : o.comap hSe = o) {y : X} (hy : S y = y) : Even (finrank ℝ (normalSpace (𝓡 N) S y)) := by
  let E := EuclideanSpace ℝ (Fin N)
  have hE : finrank ℝ E = N := finrank_euclideanSpace_fin
  obtain ⟨φ, hyφ, hφ0, -, -, hφS, -⟩ := exists_linearizing_chart hS hsm hy
  let A : E →L[ℝ] E := mfderiv (𝓡 N) (𝓡 N) S y
  have hAA : ∀ v, A (A v) = v := mfderiv_mfderiv_invol hS hsm hy
  have h0 : (0 : E) ∈ φ.target := hφ0 ▸ φ.map_source hyφ
  -- a convex invariant neighbourhood of `0`
  obtain ⟨ρ, hρ, hρt⟩ := Metric.isOpen_iff.1 φ.open_target 0 h0
  let B : Set E := Metric.ball 0 ρ ∩ A ⁻¹' Metric.ball 0 ρ
  have hB : IsOpen B := Metric.isOpen_ball.inter (Metric.isOpen_ball.preimage A.continuous)
  have hBc : Convex ℝ B := (convex_ball 0 ρ).inter
    ((convex_ball 0 ρ).linear_preimage (A : E →ₗ[ℝ] E))
  have hB0 : (0 : E) ∈ B := ⟨Metric.mem_ball_self hρ, by
    rw [mem_preimage, map_zero]
    exact Metric.mem_ball_self hρ⟩
  have hBA : ∀ v ∈ B, A v ∈ B := fun v hv => ⟨hv.2, by
    rw [mem_preimage, hAA]
    exact hv.1⟩
  let U : TopologicalSpace.Opens E := ⟨B, hB⟩
  have : ConnectedSpace U := isConnected_iff_connectedSpace.1 ⟨⟨0, hB0⟩, hBc.isPreconnected⟩
  have hUt : ∀ v : U, (v : E) ∈ φ.target := fun v => hρt v.2.1
  let j : U → X := fun v => φ.symm v
  have hj : IsOpenEmbedding j := φ.symm.isOpenEmbedding_restrict.comp
    (IsOpenEmbedding.inclusion (fun v hv => hUt ⟨v, hv⟩) (hB.preimage continuous_subtype_val))
  let a : C(U, U) := ⟨fun v => ⟨A v, hBA v v.2⟩,
    (A.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let z : U := ⟨0, hB0⟩
  have hja : ∀ v, S (j v) = j (a v) := fun v => by
    obtain ⟨h1, h2⟩ := hφS (j v) (φ.map_target (hUt v))
    have h3 : φ (S (j v)) = A v := h2.trans (congrArg A (φ.right_inv (hUt v)))
    exact (φ.left_inv h1).symm.trans (congrArg φ.symm h3)
  let Ω : HomologicalOrientation E E N := Classical.choice
    (HomologicalOrientation.nonempty_of_simplyConnectedSpace (M := E) hE)
  -- the local index of `a` for both orientations
  have h1 : (o.comap hj).localIndex (o.comap hj) a z = 1 := by
    rw [localIndex_comap hE o o hj hj (g := ⟨S, hSe.continuous⟩) (.of_forall hja),
      ← OrientationCalculus.localIndex_id_comap o hE hSe, ho, localIndex_id o hE]
  have hA0 : (A : E →L[ℝ] E).det ≠ 0 := by
    have h2 : (A : E →ₗ[ℝ] E) * (A : E →ₗ[ℝ] E) = 1 := LinearMap.ext hAA
    have h3 := congrArg LinearMap.det h2
    rw [map_mul, map_one] at h3
    exact left_ne_zero_of_mul_eq_one h3
  have h2 : (Ω.comap U.isOpenEmbedding').localIndex (Ω.comap U.isOpenEmbedding') a z =
      SignType.sign A.det := by
    rw [localIndex_comap hE Ω Ω U.isOpenEmbedding' U.isOpenEmbedding' (g := ⟨A, A.continuous⟩)
      (.of_forall fun _ => rfl)]
    exact Ω.localIndex_eq_sign_det hE (f := ⟨A, A.continuous⟩) A.hasFDerivAt hA0
  have h3 : (SignType.sign A.det : ℤ) = 1 := by
    rw [← h2, ← h1]
    rcases eq_or_eq_neg hE (o.comap hj) (Ω.comap U.isOpenEmbedding') with h | h
    · rw [h]
    · rw [h, localIndex_neg_left _ _ hE, localIndex_neg_right _ _ hE, neg_neg]
  have h4 : 0 < A.det := by
    rcases lt_trichotomy A.det 0 with h | h | h
    · rw [sign_neg h] at h3
      norm_num at h3
    · exact absurd h hA0
    · exact h
  -- the dimension of the `(-1)`-eigenspace
  have h5 := neg_one_pow_finrank_fixed (f := -(A : E →ₗ[ℝ] E)) (m := 2) two_ne_zero
    (LinearMap.ext fun v => by
      rw [pow_two]
      change -A (-A v) = v
      rw [map_neg, neg_neg, hAA])
    (normalSpace (𝓡 N) S y : Submodule ℝ E) fun v => neg_eq_iff_eq_neg.symm
  have h6 : LinearMap.det (-(A : E →ₗ[ℝ] E)) = (-1) ^ N * A.det := by
    rw [← neg_one_smul ℝ (A : E →ₗ[ℝ] E), LinearMap.det_smul, hE]
  rw [h6, hE, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul] at h5
  rcases Nat.even_or_odd (finrank ℝ (normalSpace (𝓡 N) S y)) with h7 | h7
  · exact h7
  · have h8 : (-1 : ℝ) ^ finrank ℝ (normalSpace (𝓡 N) S y) = A.det := h5
    rw [h7.neg_one_pow] at h8
    linarith

end Parity

end TopComb.NormalFieldCuts
