module

public import TopComb.LeraySchauder.IsotropyModel
import TopComb.EquivariantHomotopy.RepresentationSpheresLie.WeylRepresentation
import TopComb.Index.OrbitDegree.NormalModelExists
import TopComb.Index.OrbitDegreeCompact.NormalModelCompact

/-!
# Isotropy models and isotropy groups for compact Lie groups

A compact Lie group `G` acts continuously by linear isometries on Euclidean spaces.

* `TopComb.LeraySchauder.exists_isotropyModel_of_isClosed`: there is an isotropy model for a closed
  subgroup `K` with `dim V^K = dim W^K` if `dim V^L ≤ dim W^L` for the isotropy groups `L` of the
  action of `K` on `V`. For finite groups this is `TopComb.LeraySchauder.exists_isotropyModel`;
* `TopComb.LeraySchauder.finite_isotropyGroups`: the vectors fixed by a closed subgroup `H` with
  finite quotient `N(H) / H` have only finitely many isotropy groups.
-/

@[expose] public section

noncomputable section

open Set Metric Module Topology TauCeti TopComb.OrbitDegree

namespace TopComb.LeraySchauder

/-- An action by isometries that is continuous in the group variable is jointly continuous. -/
theorem continuous_apply_isometry {G X : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] {σ : G →* (X ≃ₗᵢ[ℝ] X)}
    (hσ : ∀ x, Continuous fun g => σ g x) : Continuous fun p : G × X => σ p.1 p.2 :=
  (continuous_prod_of_continuous_lipschitzWith (fun p : X × G => σ p.2 p.1) 1 (fun x => hσ x)
    fun g => (σ g).lipschitzWith).comp continuous_swap

/-- **Existence of isotropy models for compact Lie groups.** Let `K` be a closed subgroup, let `V^K`
and `W^K` have the same dimension, and let `dim V^L ≤ dim W^L` for the isotropy groups `L` of the
action of `K` on `V`. There is an isotropy model for `K`. -/
theorem exists_isotropyModel_of_isClosed {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {V W : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ V]
    [FiniteDimensional ℝ W] {τ : G →* (V ≃ₗᵢ[ℝ] V)} {ρ : G →* (W ≃ₗᵢ[ℝ] W)}
    (hτ : ∀ x, Continuous fun g => τ g x) (hρ : ∀ x, Continuous fun g => ρ g x) {K : Subgroup G}
    (hKc : IsClosed (K : Set G)) (hK : finrank ℝ (fixedVec τ K) = finrank ℝ (fixedVec ρ K))
    (h : ∀ t : V, finrank ℝ (fixedVec τ (K ⊓ isotropyGroup τ t)) ≤
      finrank ℝ (fixedVec ρ (K ⊓ isotropyGroup τ t))) : Nonempty (IsotropyModel τ ρ K) := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hKc.isCompact
  have htop {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] (σ : G →* (X ≃ₗᵢ[ℝ] X)) :
      fixedVec (σ.comp K.subtype) ⊤ = fixedVec σ K :=
    Submodule.ext fun v => ⟨fun hv k hk => hv ⟨k, hk⟩ (Subgroup.mem_top _),
      fun hv k _ => hv k k.2⟩
  let τK := τ.comp K.subtype
  let ρK := ρ.comp K.subtype
  have hsub {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] (σ : G →* (X ≃ₗᵢ[ℝ] X))
      (t : V) (M : Subgroup K) (hM : ∀ k, k ∈ M ↔ τK k t = t) :
      fixedVec (σ.comp K.subtype) M = fixedVec σ (K ⊓ isotropyGroup τ t) :=
    Submodule.ext fun v => ⟨fun hv k hk => hv ⟨k, hk.1⟩ ((hM _).2 hk.2),
      fun hv k hk => hv k ⟨k.2, (hM k).1 hk⟩⟩
  have hj {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] (σ : G →* (X ≃ₗᵢ[ℝ] X))
      (hσ : ∀ x, Continuous fun g => σ g x) :
      Continuous fun p : K × (fixedVec (σ.comp K.subtype) ⊤)ᗮ =>
        restrictOrthogonal (σ.comp K.subtype) p.1 p.2 :=
    Continuous.subtype_mk ((continuous_apply_isometry hσ).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))) _
  obtain ⟨F, hF⟩ := OrbitDegreeCompact.exists_sphere_map_of_isotropy
    (isFiniteDimRealLieGroup_subgroup_of_isClosed hG _ hKc) (restrictOrthogonal τK)
    (restrictOrthogonal ρK) (hj τ hτ) (hj ρ hρ) fun t _ M hM => by
      have hM' (k : K) : k ∈ M ↔ τK k t = t := (hM k).trans Subtype.ext_iff
      have h1 := h t
      rw [← hsub τ t M hM', ← hsub ρ t M hM'] at h1
      have h2 := finrank_fixedVec_restrictOrthogonal τK M
      have h3 := finrank_fixedVec_restrictOrthogonal ρK M
      have h4 : finrank ℝ (fixedVec τK ⊤) = finrank ℝ (fixedVec τ K) := by rw [htop τ]
      have h5 : finrank ℝ (fixedVec ρK ⊤) = finrank ℝ (fixedVec ρ K) := by rw [htop ρ]
      change finrank ℝ (fixedVec τK M) ≤ finrank ℝ (fixedVec ρK M) at h1
      omega
  let S := fixedVec τK ⊤
  have hS : S = fixedVec τ K := htop τ
  let P := (fixedVec τ K).orthogonalProjectionOnto
  have hPu (u : fixedVec τ K) : P u = u :=
    (fixedVec τ K).orthogonalProjectionOnto_mem_subspace_eq_self u
  have hPk (k : G) (hk : k ∈ K) (v : V) : P (τ k v) = P v :=
    Subtype.ext (starProjection_rep (ρ := τ) hk v)
  let N (t : V) : Sᗮ := ⟨t - P t, by
    rw [hS]
    exact (fixedVec τ K).sub_starProjection_mem_orthogonal t⟩
  have hNk (k : K) (t : V) : N (τ k t) = restrictOrthogonal τK k (N t) := Subtype.ext (by
    change τ k t - (P (τ k t) : V) = τ k (t - P t)
    rw [hPk k k.2, map_sub, (P t).2 k k.2])
  have hNc : Continuous N := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_id.sub (continuous_subtype_val.comp P.continuous)
  have hcone (k : K) (x : Sᗮ) : EquivHopf.normalCone F (restrictOrthogonal τK k x) =
      restrictOrthogonal ρK k (EquivHopf.normalCone F x) := by
    by_cases hx : x = 0
    · rw [hx, map_zero, EquivHopf.normalCone_zero, map_zero]
    · let z : sphere (0 : Sᗮ) 1 := ⟨NormedSpace.normalize x,
        mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize hx)⟩
      let z' : sphere (0 : Sᗮ) 1 := ⟨restrictOrthogonal τK k z, by
        rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
        exact mem_sphere_zero_iff_norm.mp z.2⟩
      have hxz : x = ‖x‖ • (z : Sᗮ) := (NormedSpace.norm_smul_normalize x).symm
      have hxz' : restrictOrthogonal τK k x = ‖x‖ • (z' : Sᗮ) := by
        conv_lhs => rw [hxz, map_smul]
      rw [hxz', EquivHopf.normalCone_smul_coe F (norm_nonneg _)]
      conv_rhs => rw [hxz, EquivHopf.normalCone_smul_coe F (norm_nonneg _), map_smul]
      exact congrArg _ (hF k z z' rfl)
  let A : fixedVec τ K ≃L[ℝ] fixedVec ρ K := ContinuousLinearEquiv.ofFinrankEq hK
  have hdisj (a : fixedVec ρ K) (b : (fixedVec ρK ⊤)ᗮ) (hab : (a : W) + b = 0) :
      a = 0 ∧ b = 0 := by
    have hb : (b : W) ∈ (fixedVec ρ K)ᗮ := Submodule.orthogonal_le (htop ρ).ge b.2
    have h1 : (a : W) = -b := eq_neg_of_add_eq_zero_left hab
    have h2 : (a : W) = 0 := Submodule.disjoint_def.1 (Submodule.orthogonal_disjoint _) _ a.2
      (h1 ▸ Submodule.neg_mem _ hb)
    refine ⟨Subtype.ext h2, Subtype.ext ?_⟩
    rw [h2, zero_add] at hab
    exact hab
  exact ⟨{
    A := A
    c := ⟨fun t => (A (P t) : W) + (EquivHopf.normalCone F (N t) : W), by fun_prop⟩
    c_zero := by
      have h1 : N 0 = 0 := Subtype.ext (by
        change (0 : V) - (P 0 : V) = 0
        rw [map_zero, Submodule.coe_zero, sub_zero])
      simp [h1]
    c_smul := fun k hk v => by
      change (A (P (τ k v)) : W) + (EquivHopf.normalCone F (N (τ k v)) : W) =
        ρ k ((A (P v) : W) + (EquivHopf.normalCone F (N v) : W))
      rw [hPk k hk, map_add, (A (P v)).2 k hk, hNk ⟨k, hk⟩ v, hcone]
      rfl
    c_add := fun u v => by
      have h1 : N (u + v) = N v := Subtype.ext (by
        change (u : V) + v - (P (u + v) : V) = v - P v
        rw [map_add, hPu, Submodule.coe_add]
        abel)
      change (A (P (u + v)) : W) + (EquivHopf.normalCone F (N (u + v)) : W) =
        A u + ((A (P v) : W) + (EquivHopf.normalCone F (N v) : W))
      rw [h1, map_add, hPu, map_add, Submodule.coe_add, add_assoc]
    eq_zero_of_c_eq_zero := fun v hv => by
      obtain ⟨h1, h2⟩ := hdisj _ _ hv
      rw [map_eq_zero_iff _ A.injective] at h1
      have h3 : v - (P v : V) = 0 :=
        congrArg Subtype.val ((EquivHopf.normalCone_eq_zero_iff F _).1 h2)
      rwa [h1, Submodule.coe_zero, sub_zero] at h3 }⟩

/-- **Finitely many isotropy groups.** Let `H` be a closed subgroup of a compact Lie group with
finite quotient `N(H) / H`. Only finitely many subgroups are isotropy groups of vectors of `V` fixed
by `H`. -/
theorem finite_isotropyGroups {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {τ : G →* (V ≃ₗᵢ[ℝ] V)}
    (hτ : ∀ x, Continuous fun g => τ g x) {H : Subgroup G} (hHc : IsClosed (H : Set G))
    (hH : H.relIndex (Subgroup.normalizer (H : Set G)) ≠ 0) :
    {K | ∃ v ∈ fixedVec τ H, isotropyGroup τ v = K}.Finite := by
  let _ : MulAction G V :=
    { smul := fun g v => τ g v
      one_smul := fun v => by
        change τ 1 v = v
        rw [map_one]
        rfl
      mul_smul := fun g g' v => by
        change τ (g * g') v = τ g (τ g' v)
        rw [map_mul]
        rfl }
  have : ContinuousSMul G V := ⟨continuous_apply_isometry hτ⟩
  have := FiniteFixedOrbits.of_isFiniteDimRealLieGroup hG
  have hW : Finite (NormalizerQuotient H) := Nat.finite_of_card_ne_zero hH
  have h1 := finite_image_orbitTypeOf_of_submodule (F := V) _ G hG
    ⟨fun g r v => map_smul (τ g) r v, fun g v => (τ g).norm_map v⟩
    (fun g u v => map_add (τ g) u v) ⊤ le_rfl fun _ _ _ => Submodule.mem_top
  rw [Submodule.top_coe, image_univ] at h1
  refine (finite_isotropyGroups_fixedPoints hHc hW (X := V)
    (fun x => isClosed_eq (hτ x) continuous_const) h1).subset ?_
  rintro K ⟨v, hv, rfl⟩
  exact ⟨v, fun g => hv g g.2, rfl⟩

end TopComb.LeraySchauder
