module

public import TopComb.CechBorel.InvolutionExamples.TwoSpheres
public import TopComb.Index.Sphere
public import TopComb.MetricThickening.CriticalSphere.SimplexModuli
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.GroupTheory.Perm.Cycle.PossibleTypes
public import Mathlib.LinearAlgebra.Trace

/-!
# Families of rotations from Hurwitz–Radon matrices

Let `V` be a subspace of dimension `k` of a Euclidean space `E`, and let `n < ρ(k)` with the
Hurwitz–Radon number `ρ(k)`. A Hurwitz–Radon family `J₁, …, J_n` on `V` gives the linear isometries
`x₀ + ∑ x_i J_i` of `V`, for `x ∈ Sⁿ`. With the identity on `Vᗮ` they give a continuous family of
linear isometries `G(x)` of `E` with `G(-x) = -G(x) ρ_V`, where `ρ_V` is the reflection in `V`
(`exists_isometryFamily`).

A permutation `π` of the `m + 2` vertices of the reference simplex in `ℝ^{m+1}` with `π² = 1` acts
on `ℝ^{m+1}` as the reflection in the subspace of its fixed vectors, whose dimension is
`m + 1 - t` if `π` is the product of `t` disjoint transpositions (`exists_frameMap_eq_reflection`).
This gives continuous maps `g : Sⁿ → SO(m+1)` for `1 ≤ n < ρ(m + 1 - t)`, `2t ≤ m + 2`, with
`g(-x) = -g(x) π` (`exists_rotationFamily`).

This is the construction in the proof of Theorem 3.1 of S. Lim, F. Mémoli, Q. Wang, *The First
Plateau for the Vietoris–Rips Coindex of Spheres*, arXiv:2612.10355.
-/

@[expose] public section

noncomputable section

open Module Metric
open TauCeti (IsHurwitzRadonFamily radonHurwitz)
open scoped RealInnerProductSpace

namespace TopComb.Rips.Plateau

open Examples CriticalSphere CriticalSphere.RegularFrame

section Isometries

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The identity on `Vᗮ` together with the maps `x₀ + ∑ x_i J_i` on `V`. -/
def blockMap (V : Submodule ℝ E) {k n : ℕ} (e : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k))
    (J : Fin n → EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin (n + 1))) (v : E) : E :=
  (e.symm (cliffordMap J x (e (V.orthogonalProjectionOnto v))) : E) + Vᗮ.orthogonalProjectionOnto v

theorem norm_blockMap (V : Submodule ℝ E) {k n : ℕ} (e : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k))
    {J : Fin n → EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin k)}
    (hJ : IsHurwitzRadonFamily n J) {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : ‖x‖ = 1) (v : E) :
    ‖blockMap V e J x v‖ = ‖v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  have h (w : Vᗮ) (u : V) : ‖(u : E) + w‖ * ‖(u : E) + w‖ = ‖u‖ * ‖u‖ + ‖w‖ * ‖w‖ := by
    rw [norm_add_mul_self_real, V.inner_right_of_mem_orthogonal u.2 w.2, mul_zero, add_zero]
    rfl
  rw [V.norm_sq_eq_add_norm_sq_projection v, blockMap, sq, h, LinearIsometryEquiv.norm_map,
    norm_cliffordMap hJ, hx, one_mul, LinearIsometryEquiv.norm_map, sq, sq]

theorem isLinearMap_blockMap (V : Submodule ℝ E) {k n : ℕ}
    (e : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k))
    (J : Fin n → EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin (n + 1))) : IsLinearMap ℝ (blockMap V e J x) where
  map_add v w := by
    simp only [blockMap, map_add, (isLinearMap_cliffordMap (J := J) x).map_add,
      Submodule.coe_add]
    abel
  map_smul c v := by
    simp only [blockMap, map_smul, (isLinearMap_cliffordMap (J := J) x).map_smul,
      Submodule.coe_smul, smul_add]

theorem continuous_blockMap (V : Submodule ℝ E) {k n : ℕ}
    (e : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k))
    (J : Fin n → EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin k)) (v : E) :
    Continuous fun x => blockMap V e J x v := by
  unfold blockMap cliffordMap
  exact (continuous_subtype_val.comp (e.symm.continuous.comp (by fun_prop))).add continuous_const

theorem blockMap_neg (V : Submodule ℝ E) {k n : ℕ} (e : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k))
    (J : Fin n → EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin (n + 1))) (v : E) :
    blockMap V e J (-x) v = -blockMap V e J x (V.reflection v) := by
  have h1 : V.orthogonalProjectionOnto (V.reflection v) = V.orthogonalProjectionOnto v := by
    refine Subtype.ext ?_
    rw [Submodule.reflection_apply, map_sub, map_nsmul, two_nsmul]
    have h : V.orthogonalProjectionOnto (V.starProjection v) = V.orthogonalProjectionOnto v :=
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (V.orthogonalProjectionOnto v)
    rw [h, add_sub_cancel_right]
  have h2 : Vᗮ.orthogonalProjectionOnto (V.reflection v) = -Vᗮ.orthogonalProjectionOnto v := by
    have h : Vᗮ.orthogonalProjectionOnto (V.starProjection v) = 0 :=
      Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero
        (V.orthogonalProjectionOnto v).2
    rw [Submodule.reflection_apply, map_sub, map_nsmul, h, smul_zero, zero_sub]
  have h3 : ∀ w, cliffordMap J (-x) w = -cliffordMap J x w := fun w => by
    simp only [cliffordMap, PiLp.neg_apply, neg_smul, Finset.sum_neg_distrib]
    abel
  rw [blockMap, blockMap, h1, h2, h3, map_neg, Submodule.coe_neg, Submodule.coe_neg]
  abel

theorem blockMap_single (V : Submodule ℝ E) {k n : ℕ} (e : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k))
    (J : Fin n → EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin k)) (v : E) :
    blockMap V e J (EuclideanSpace.single 0 1) v = v := by
  have h : ∀ w, cliffordMap J (EuclideanSpace.single 0 1) w = w := fun w => by
    simp [cliffordMap]
  rw [blockMap, h, LinearIsometryEquiv.symm_apply_apply]
  exact V.starProjection_add_starProjection_orthogonal v

end Isometries

/-! ### Rotations -/

/-- Let `V` be a subspace of `ℝ^{m+1}` and `1 ≤ n < ρ(dim V)`. There is a continuous map
`g : Sⁿ → SO(m+1)` with `g(-x) v = -g(x) (ρ_V v)` for the reflection `ρ_V` in `V`. -/
theorem exists_rotationFamily_of_reflection {m n : ℕ} (hn : 1 ≤ n)
    (V : Submodule ℝ (SphereAmbient m)) (h : n < radonHurwitz (finrank ℝ V)) :
    ∃ g : C(Sphere n, Rotation m), ∀ x v,
      Matrix.toEuclideanLin (g (-x)).1 v = -Matrix.toEuclideanLin (g x).1 (V.reflection v) := by
  have hV : 0 < finrank ℝ V := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    rw [h0, TauCeti.radonHurwitz_zero] at h
    omega
  obtain ⟨J, hJ⟩ := HurwitzRadon.exists_isHurwitzRadonFamily_of_lt_radonHurwitz hV h
  let e : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ V)) := (stdOrthonormalBasis ℝ V).repr
  let L (x : Sphere n) : SphereAmbient m →ₗ[ℝ] SphereAmbient m :=
    (isLinearMap_blockMap V e J x.1).mk' _
  let M (x : Sphere n) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.toEuclideanLin.symm (L x)
  have hM : ∀ x v, Matrix.toEuclideanLin (M x) v = blockMap V e J x.1 v := fun x v => by
    rw [LinearEquiv.apply_symm_apply]
    rfl
  have hx : ∀ x : Sphere n, ‖x.1‖ = 1 := fun x => mem_sphere_zero_iff_norm.1 x.2
  have hc : Continuous M := by
    refine continuous_matrix fun i j => ?_
    have h1 : ∀ x, M x i j = blockMap V e J x.1 (EuclideanSpace.single j 1) i := fun x => by
      rw [← hM]
      change M x i j = (M x).mulVec (Pi.single j 1) i
      rw [Matrix.mulVec_single_one]
      rfl
    simp only [h1]
    exact (PiLp.continuous_apply 2 _ i).comp
      ((continuous_blockMap V e J _).comp continuous_subtype_val)
  have ho : ∀ x, M x ∈ Matrix.orthogonalGroup (Fin (m + 1)) ℝ := fun x => by
    let Li : SphereAmbient m ≃ₗᵢ[ℝ] SphereAmbient m := LinearIsometry.toLinearIsometryEquiv
      ⟨L x, norm_blockMap V e hJ (hx x)⟩ rfl
    have h := Li.toMatrix_mem_unitaryGroup
      (EuclideanSpace.basisFun (Fin (m+1)) ℝ) (EuclideanSpace.basisFun (Fin (m+1)) ℝ)
    change Matrix.toEuclideanLin.symm (L x) ∈ _
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    exact h
  have hsq : ∀ x, (M x).det * (M x).det = 1 := fun x => by
    have h := (Matrix.det_of_mem_unitary (ho x)).1
    simpa only [star_trivial] using h
  let u : Sphere n := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hu : M u = 1 := Matrix.toEuclideanLin.injective (LinearMap.ext fun v => by
    rw [hM]
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_one]
    exact blockMap_single V e J v)
  have hd : ∀ x, (M x).det = 1 := by
    have : PreconnectedSpace (Sphere n) := by
      have hr : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by
        rw [← finrank_eq_rank, finrank_euclideanSpace_fin]
        exact_mod_cast (by omega : 1 < n + 1)
      exact isPreconnected_iff_preconnectedSpace.1 (isPreconnected_sphere hr 0 1)
    intro x
    by_contra hne
    have h1 : (M x).det = -1 := ((mul_self_eq_one_iff.1 (hsq x)).resolve_left hne)
    have h2 := mem_range_of_exists_le_of_exists_ge (c := (0 : ℝ))
      (hc.matrix_det) ⟨x, by rw [h1]; norm_num⟩ ⟨u, by rw [hu, Matrix.det_one]; norm_num⟩
    obtain ⟨y, hy⟩ := h2
    have h3 := hsq y
    rw [show (M y).det = 0 from hy] at h3
    norm_num at h3
  refine ⟨⟨fun x => ⟨M x, Matrix.mem_specialOrthogonalGroup_iff.2 ⟨ho x, hd x⟩⟩,
    hc.subtype_mk _⟩, fun x v => ?_⟩
  change Matrix.toEuclideanLin (M (-x)) v = -Matrix.toEuclideanLin (M x) _
  rw [hM, hM]
  exact blockMap_neg V e J x.1 v

/-! ### Involutions of the reference simplex -/

/-- The trace of the action of a permutation of the vertices of a regular simplex is the number of
its fixed points minus one. -/
theorem trace_frameMap_perm {m : ℕ} (b : RegularFrame m) (σ : Equiv.Perm (Vertices m)) :
    LinearMap.trace ℝ _ (frameMap b b σ) = (Function.fixedPoints σ).ncard - 1 := by
  have h1 : LinearMap.trace ℝ _ (augmentedChange b b σ).toLinearMap =
      (Function.fixedPoints σ).ncard := by
    rw [LinearMap.trace_eq_matrix_trace ℝ b.augmentedBasis]
    have h : LinearMap.toMatrix b.augmentedBasis b.augmentedBasis
        (augmentedChange b b σ).toLinearMap = (Equiv.Perm.permMatrix ℝ σ⁻¹) := by
      ext i j
      rw [LinearMap.toMatrix_apply]
      change b.augmentedBasis.repr
        (b.augmentedBasis.equiv b.augmentedBasis σ (b.augmentedBasis j)) i = _
      rw [Basis.equiv_apply, Basis.repr_self]
      simp [Equiv.Perm.permMatrix, Equiv.toPEquiv_apply, Equiv.eq_symm_apply,
        Finsupp.single_apply, eq_comm]
    rw [h, Matrix.trace_permutation]
    congr 2
    ext i
    simp only [Function.mem_fixedPoints, Function.IsFixedPt]
    exact ⟨fun h => (Equiv.Perm.inv_eq_iff_eq.1 h).symm, fun h => Equiv.Perm.inv_eq_iff_eq.2 h.symm⟩
  rw [augmentedChange_eq_prodMap, LinearMap.trace_prodMap', LinearMap.trace_id,
    Module.finrank_self, Nat.cast_one] at h1
  linarith

/-- For `2t ≤ m + 2` there is a permutation of the vertices of the reference simplex whose action on
`ℝ^{m+1}` is the reflection in a subspace of dimension `m + 1 - t`. -/
theorem exists_frameMap_eq_reflection {m t : ℕ} (ht : 2 * t ≤ m + 2) :
    ∃ (σ : Equiv.Perm (Vertices m)) (V : Submodule ℝ (SphereAmbient m)),
      finrank ℝ V + t = m + 1 ∧
        ∀ v, frameMap (reference m) (reference m) σ v = V.reflection v := by
  obtain ⟨σ, hσ⟩ := (Equiv.Perm.exists_with_cycleType_iff (Vertices m)
    (m := Multiset.replicate t 2)).2 ⟨by simpa [mul_comm] using ht, fun a ha => by
      rw [Multiset.eq_of_mem_replicate ha]⟩
  have hσ2 : σ * σ = 1 := by
    rw [← sq, ← orderOf_dvd_iff_pow_eq_one, ← Equiv.Perm.lcm_cycleType, hσ]
    exact Multiset.lcm_dvd.2 fun a ha => by rw [Multiset.eq_of_mem_replicate ha]
  have hfix : (Function.fixedPoints σ).ncard + 2 * t = m + 2 := by
    have h := σ.card_fixedPoints
    rw [hσ, Multiset.sum_replicate, smul_eq_mul, Fintype.card_fin] at h
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    omega
  let F := frameMap (reference m) (reference m) σ
  have hF : ∀ v, F (F v) = v := fun v => by
    have h : F.comp F = LinearMap.id := frameMap_ext (reference m) fun i => by
      rw [LinearMap.comp_apply, frameMap_vertex, frameMap_vertex, ← Equiv.Perm.mul_apply, hσ2]
      rfl
    exact LinearMap.congr_fun h v
  let V : Submodule ℝ (SphereAmbient m) := LinearMap.ker (F - LinearMap.id)
  have hV : ∀ v, v ∈ V ↔ F v = v := fun v => by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
  let p : SphereAmbient m →ₗ[ℝ] SphereAmbient m := (2⁻¹ : ℝ) • (F + LinearMap.id)
  have hpa : ∀ v, p v = (2⁻¹ : ℝ) • (F v + v) := fun _ => rfl
  have hp : LinearMap.IsProj V p := by
    refine ⟨fun v => ?_, fun v hv => ?_⟩
    · rw [hV, hpa, map_smul, map_add, hF]
      module
    · rw [hpa, (hV v).1 hv, ← two_smul ℝ, smul_smul]
      norm_num
  have hproj : ∀ v, V.starProjection v = p v := fun v =>
    Submodule.eq_starProjection_of_mem_orthogonal (hp.map_mem v) (by
      rw [Submodule.mem_orthogonal]
      intro w hw
      have h1 : ⟪w, F v⟫ = ⟪w, v⟫ := by
        conv_lhs => rw [← (hV w).1 hw]
        exact inner_frameMap _ _ _ _ _
      rw [hpa, inner_sub_right, inner_smul_right, inner_add_right, h1]
      ring)
  refine ⟨σ, V, ?_, fun v => ?_⟩
  · have h1 := hp.trace
    have h2 : LinearMap.trace ℝ _ p = 2⁻¹ * (((Function.fixedPoints σ).ncard - 1) + (m + 1)) := by
      change LinearMap.trace ℝ _ ((2⁻¹ : ℝ) • (F + LinearMap.id)) = _
      rw [map_smul, map_add, trace_frameMap_perm, LinearMap.trace_id, finrank_euclideanSpace_fin,
        smul_eq_mul]
      push_cast
      ring
    rw [h2] at h1
    have h3 : ((Function.fixedPoints σ).ncard : ℝ) + 2 * t = m + 2 := by exact_mod_cast hfix
    have h4 : (finrank ℝ V : ℝ) + t = m + 1 := by linarith
    exact_mod_cast h4
  · rw [Submodule.reflection_apply, hproj, hpa]
    change F v = _
    module

/-- For `2t ≤ m + 2` and `1 ≤ n < ρ(m + 1 - t)` there are a continuous map `g : Sⁿ → SO(m+1)` and a
permutation `σ` of the vertices `v_i` of the reference simplex with `g(-x) v_i = -g(x) v_{σ i}`. -/
theorem exists_rotationFamily {m n t : ℕ} (hn : 1 ≤ n) (ht : 2 * t ≤ m + 2)
    (h : n < radonHurwitz (m + 1 - t)) :
    ∃ (g : C(Sphere n, Rotation m)) (σ : Equiv.Perm (Vertices m)), ∀ x i,
      Matrix.toEuclideanLin (g (-x)).1 ((reference m).ambient i) =
        -Matrix.toEuclideanLin (g x).1 ((reference m).ambient (σ i)) := by
  obtain ⟨σ, V, hV, hσ⟩ := exists_frameMap_eq_reflection ht
  obtain ⟨g, hg⟩ := exists_rotationFamily_of_reflection hn V
    (by rwa [show finrank ℝ V = m + 1 - t by omega])
  exact ⟨g, σ, fun x i => by rw [hg, ← hσ, frameMap_vertex]⟩

end TopComb.Rips.Plateau
