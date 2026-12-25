module

public import TopComb.Index.OrbitDegree.NormalModelExists

/-!
# Equivariant maps between invariant subspaces

Let a finite group `Q` act orthogonally on two Euclidean spaces `E` and `V`, and let `W ⊆ E` and
`U ⊆ V` be invariant subspaces. If `dim (W ∩ E^L) ≤ dim (U ∩ V^L)` for the isotropy groups `L` of
the nonzero vectors of `W`, there is an equivariant map `c : E → U` which depends on the component
in `W` only, vanishes only if this component is zero, and is positively homogeneous: the cone over
an equivariant map of the unit spheres. For orthogonal complements of the vectors fixed by subgroups
these are the maps of normal slices of Kushkuley and Balanov, *Geometric Methods in Degree Theory
for Equivariant Maps* (pp. 45–46).

* `TopComb.OrbitDegree.restrictInvariant`: the action on an invariant subspace;
* `TopComb.OrbitDegree.exists_equivariant_map_of_finrank_le`: the existence of the map.
-/

@[expose] public section

noncomputable section

open Set Topology Metric Module TauCeti MulAction

namespace TopComb.OrbitDegree

open EquivHopf

variable {Q : Type*} [Group Q] {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The restriction of an orthogonal representation to an invariant subspace. -/
def restrictInvariant (θ : Q →* (E ≃ₗᵢ[ℝ] E)) (W : Submodule ℝ E) (hW : ∀ g, ∀ v ∈ W, θ g v ∈ W) :
    Q →* (W ≃ₗᵢ[ℝ] W) where
  toFun g :=
    { toFun := fun v => ⟨θ g v, hW g v v.2⟩
      invFun := fun v => ⟨θ g⁻¹ v, hW g⁻¹ v v.2⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _)
      left_inv := fun _ => Subtype.ext (rep_inv_apply_self g _)
      right_inv := fun _ => Subtype.ext (rep_apply_inv_self g _)
      norm_map' := fun v => (θ g).norm_map v }
  map_one' := by
    ext v
    change θ 1 v = v
    rw [map_one]
    rfl
  map_mul' g h := by
    ext v
    exact rep_mul_apply g h _

@[simp] theorem coe_restrictInvariant (θ : Q →* (E ≃ₗᵢ[ℝ] E)) (W : Submodule ℝ E)
    (hW : ∀ g, ∀ v ∈ W, θ g v ∈ W) (g : Q) (v : W) :
    ((restrictInvariant θ W hW g v : W) : E) = θ g v := rfl

/-- The fixed vectors in an invariant subspace. -/
theorem finrank_fixedVec_restrictInvariant (θ : Q →* (E ≃ₗᵢ[ℝ] E)) (W : Submodule ℝ E)
    (hW : ∀ g, ∀ v ∈ W, θ g v ∈ W) (L : Subgroup Q) :
    finrank ℝ (fixedVec (restrictInvariant θ W hW) L) = finrank ℝ ↥(W ⊓ fixedVec θ L) :=
  LinearEquiv.finrank_eq
    { toFun := fun v => ⟨v.1, v.1.2, fun g hg => congrArg Subtype.val (v.2 g hg)⟩
      invFun := fun v => ⟨⟨v.1, v.2.1⟩, fun g hg => Subtype.ext (v.2.2 g hg)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The orthogonal projection to an invariant subspace is equivariant. -/
theorem starProjection_invariant (θ : Q →* (E ≃ₗᵢ[ℝ] E)) (W : Submodule ℝ E)
    [W.HasOrthogonalProjection] (hW : ∀ g, ∀ v ∈ W, θ g v ∈ W) (g : Q) (v : E) :
    W.starProjection (θ g v) = θ g (W.starProjection v) := by
  refine W.eq_starProjection_of_mem_of_inner_eq_zero (hW g _ (W.starProjection_apply_mem v))
    fun w hw => ?_
  have h₁ : w = θ g (θ g⁻¹ w) := (rep_apply_inv_self g w).symm
  rw [← map_sub, h₁, LinearIsometryEquiv.inner_map_map, real_inner_comm]
  exact (Submodule.mem_orthogonal _ _).mp (W.sub_starProjection_mem_orthogonal v) _ (hW g⁻¹ w hw)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [Finite Q]

/-- **Equivariant maps between invariant subspaces.** Let `W ⊆ E` and `U ⊆ V` be invariant subspaces
of two orthogonal representations of a finite group, and let `dim (W ∩ E^L) ≤ dim (U ∩ V^L)` for the
isotropy groups `L` of the nonzero vectors of `W`. There is an equivariant map from `E` to `U` which
depends on the component in `W` only, vanishes only if this component is zero, and is positively
homogeneous. -/
theorem exists_equivariant_map_of_finrank_le (θ : Q →* (E ≃ₗᵢ[ℝ] E)) (η : Q →* (V ≃ₗᵢ[ℝ] V))
    {W : Submodule ℝ E} (hW : ∀ g, ∀ v ∈ W, θ g v ∈ W) {U : Submodule ℝ V}
    (hU : ∀ g, ∀ v ∈ U, η g v ∈ U)
    (h : ∀ t ∈ W, t ≠ 0 → ∀ L : Subgroup Q, (∀ g, g ∈ L ↔ θ g t = t) →
      finrank ℝ ↥(W ⊓ fixedVec θ L) ≤ finrank ℝ ↥(U ⊓ fixedVec η L)) :
    ∃ c : C(E, V), (∀ g t, c (θ g t) = η g (c t)) ∧ (∀ t, c t ∈ U) ∧
      (∀ t u, u ∈ Wᗮ → c (t + u) = c t) ∧ (∀ t, c t = 0 → t ∈ Wᗮ) ∧
      ∀ (r : ℝ) t, 0 ≤ r → c (r • t) = r • c t := by
  let θ' := restrictInvariant θ W hW
  let η' := restrictInvariant η U hU
  obtain ⟨F, hF⟩ := exists_equivariant_sphere_map θ' η' fun t ht L hL => by
    rw [finrank_fixedVec_restrictInvariant, finrank_fixedVec_restrictInvariant]
    exact h t t.2 (fun h => ht (Subtype.ext h)) L fun k => (hL k).trans Subtype.ext_iff
  have hcone (k : Q) (x : W) : normalCone F (θ' k x) = η' k (normalCone F x) := by
    by_cases hx : x = 0
    · rw [hx, map_zero, normalCone_zero, map_zero]
    · let z : sphere (0 : W) 1 := ⟨NormedSpace.normalize x,
        mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize hx)⟩
      let z' : sphere (0 : W) 1 := ⟨θ' k z, by
        rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
        exact mem_sphere_zero_iff_norm.mp z.2⟩
      have hxz : x = ‖x‖ • (z : W) := (NormedSpace.norm_smul_normalize x).symm
      have hxz' : θ' k x = ‖x‖ • (z' : W) := by
        conv_lhs => rw [hxz, map_smul]
      rw [hxz', normalCone_smul_coe F (norm_nonneg _)]
      conv_rhs => rw [hxz, normalCone_smul_coe F (norm_nonneg _), map_smul]
      exact congrArg _ (hF k z z' rfl)
  have hhom (r : ℝ) (x : W) (hr : 0 ≤ r) : normalCone F (r • x) = r • normalCone F x := by
    by_cases hx : x = 0
    · rw [hx, smul_zero, normalCone_zero, smul_zero]
    · let z : sphere (0 : W) 1 := ⟨NormedSpace.normalize x,
        mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize hx)⟩
      have hxz : x = ‖x‖ • (z : W) := (NormedSpace.norm_smul_normalize x).symm
      rw [hxz, smul_smul, normalCone_smul_coe F (mul_nonneg hr (norm_nonneg _)),
        normalCone_smul_coe F (norm_nonneg _), smul_smul]
  let p : E →L[ℝ] W := W.orthogonalProjectionOnto
  have hp (t : E) : p t = 0 ↔ t ∈ Wᗮ := Submodule.orthogonalProjectionOnto_eq_zero_iff
  refine ⟨⟨fun t => (normalCone F (p t) : V), by fun_prop⟩, fun g t => ?_,
    fun t => (normalCone F (p t)).2, fun t u hu => ?_, fun t ht => ?_, fun r t hr => ?_⟩
  · have h₁ : p (θ g t) = θ' g (p t) := Subtype.ext (starProjection_invariant θ W hW g t)
    change (normalCone F (p (θ g t)) : V) = _
    rw [h₁, hcone]
    rfl
  · change (normalCone F (p (t + u)) : V) = normalCone F (p t)
    rw [map_add, (hp u).mpr hu, add_zero]
  · exact (hp t).mp ((normalCone_eq_zero_iff F _).mp (Subtype.ext ht))
  · change (normalCone F (p (r • t)) : V) = r • (normalCone F (p t) : V)
    rw [map_smul, hhom r _ hr]
    rfl

end TopComb.OrbitDegree
