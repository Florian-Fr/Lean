module

public import TopComb.TransformationGroups.TwoOrbitExamples.UnitaryManifold
public import TopComb.TransformationGroups.TwoOrbitExamples.QuaternionicSphere
public import TopComb.TransformationGroups.StructureReductionCosetMaps

/-!
# The pairs `U(n - 2) ⊆ U(n - 1)` and `Sp(n - 2) ⊆ Sp(n - 1)`

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), Example V.5.2
(pp. 251–252), `n = m + 2`.

* `TopComb.nonempty_normalizerQuotient_equiv`: if a compact group `L ⊆ N(K)` acts simply
  transitively on the cosets `g K`, `g ∈ N(K)`, then `L ≅ N(K)/K`.
* `TopComb.nonempty_normalizerQuotient_unitary`: `N(U(n - 1))/U(n - 1) ≅ U(1)`.
* `TopComb.nonempty_normalizerQuotient_quaternionic`: `N(Sp(n - 1))/Sp(n - 1) ≅ S³`.
* `TopComb.areEquivalentMaps_unitary`, `TopComb.areEquivalentMaps_quaternionic`: up to equivalence
  there is exactly one equivariant map `U(n)/U(n - 2) → U(n)/U(n - 1)`, and exactly one equivariant
  map `Sp(n)/Sp(n - 2) → Sp(n)/Sp(n - 1)`.
-/

@[expose] public section

noncomputable section

open Set MulAction Topology Matrix Quaternion Metric

open scoped Manifold ContDiff

namespace TopComb

/-- **A compact group `L ⊆ N(K)` that is simply transitive on `N(K)/K`** is isomorphic to `N(K)/K`
as a topological group. The hypothesis is given in terms of isotropy groups: for every `l ∈ L` the
coset `l K` has isotropy group `K`, and every coset with isotropy group `K` is `l K` for exactly one
`l ∈ L`. -/
theorem nonempty_normalizerQuotient_equiv {L G : Type*} [Group L] [TopologicalSpace L]
    [CompactSpace L] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {K : Subgroup G}
    (hK : IsClosed (K : Set G)) (φ : L →* G) (hφ : Continuous φ)
    (hst : ∀ l, stabilizer G (φ l • ((1 : G) : G ⧸ K)) = K)
    (h : ∀ y : G ⧸ K, stabilizer G y = K → ∃! l, φ l • ((1 : G) : G ⧸ K) = y) :
    Nonempty (L ≃ₜ* NormalizerQuotient K) := by
  have key (g : G) : stabilizer G ((g : G) : G ⧸ K) = K ↔
      g ∈ Subgroup.normalizer (K : Set G) := by
    have h1 : stabilizer G ((g : G) : G ⧸ K) = K.map (MulAut.conj g).toMonoidHom := by
      have h2 : ((g : G) : G ⧸ K) = g • ((1 : G) : G ⧸ K) := by
        rw [Quotient.smul_mk, smul_eq_mul, mul_one]
      rw [h2, stabilizer_smul_eq_stabilizer_map_conj, stabilizer_quotient]
    rw [h1, Subgroup.mem_normalizer_iff, SetLike.ext_iff]
    simp only [mem_map_conj_iff]
    constructor
    · intro h x
      have h3 := (h (g * x * g⁻¹)).symm
      rw [show g⁻¹ * (g * x * g⁻¹) * g = x by group] at h3
      exact h3.symm
    · intro h x
      have h3 := h (g⁻¹ * x * g)
      rw [show g * (g⁻¹ * x * g) * g⁻¹ = x by group] at h3
      exact h3
  have hsm (g : G) : g • ((1 : G) : G ⧸ K) = (g : G ⧸ K) := by
    rw [Quotient.smul_mk, smul_eq_mul, mul_one]
  let ψ : L →* Subgroup.normalizer (K : Set G) := φ.codRestrict _ fun l => by
    rw [← key, ← hsm]
    exact hst l
  let θ : L →* NormalizerQuotient K := (QuotientGroup.mk' _).comp ψ
  have hθ : Continuous θ := QuotientGroup.continuous_mk.comp (hφ.subtype_mk _)
  have hbij : Function.Bijective θ := by
    constructor
    · refine (injective_iff_map_eq_one θ).2 fun l hl => ?_
      have h1 : φ l ∈ K := (QuotientGroup.eq_one_iff (ψ l)).1 hl
      refine (h ((1 : G) : G ⧸ K) (stabilizer_quotient K)).unique ?_ ?_
      · rw [hsm]
        exact QuotientGroup.eq.2 (by simpa using K.inv_mem h1)
      · rw [map_one, one_smul]
    · intro y
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
      obtain ⟨l, hl, -⟩ := h ((g : G) : G ⧸ K) ((key g).2 g.2)
      refine ⟨l, QuotientGroup.eq.2 ?_⟩
      rw [hsm] at hl
      have h2 : (φ l)⁻¹ * (g : G) ∈ K := QuotientGroup.eq.1 hl
      exact h2
  have : IsClosed ((K.subgroupOf (Subgroup.normalizer (K : Set G)) :
      Subgroup (Subgroup.normalizer (K : Set G))) : Set (Subgroup.normalizer (K : Set G))) :=
    hK.preimage continuous_subtype_val
  let e := MulEquiv.ofBijective θ hbij
  exact ⟨{ e with
    continuous_toFun := hθ
    continuous_invFun :=
      (Continuous.homeoOfEquivCompactToT2 (f := e.toEquiv) hθ).symm.continuous }⟩

variable {m : ℕ}

/-- The point `(1 : G)` of `G/K` has all cosets in its orbit. -/
theorem mem_orbit_coset_one {G : Type*} [Group G] {K : Subgroup G} (y : G ⧸ K) :
    y ∈ orbit G ((1 : G) : G ⧸ K) := by
  rw [orbit_eq_univ]
  exact mem_univ y

/-- **`N(U(n - 1))/U(n - 1) ≅ U(1)`** (Bredon, *Introduction to Compact Transformation Groups*,
Example V.5.2 (p. 251)), by `z ↦ diag(z, 1, …, 1)`. -/
theorem nonempty_normalizerQuotient_unitary :
    Nonempty (Circle ≃ₜ* NormalizerQuotient (unitaryStabOne m)) :=
  nonempty_normalizerQuotient_equiv isClosed_unitaryStabOne circleU continuous_circleU
    (stabilizer_circleU_smul (stabilizer_quotient _)) fun y hy =>
      existsUnique_circleU_smul (stabilizer_quotient _) hy (mem_orbit_coset_one y)

/-- **`N(Sp(n - 1))/Sp(n - 1) ≅ S³`**, by `q ↦ diag(q, 1, …, 1)` (Bredon, *Introduction to Compact
Transformation Groups*, Example V.5.2 (p. 252)). -/
theorem nonempty_normalizerQuotient_quaternionic :
    Nonempty (QuatSphere ≃ₜ* NormalizerQuotient (quatStabOne m)) :=
  nonempty_normalizerQuotient_equiv isClosed_quatStabOne quatU continuous_quatU
    (stabilizer_quatU_smul (stabilizer_quotient _)) fun y hy =>
      existsUnique_quatU_smul (stabilizer_quotient _) hy (mem_orbit_coset_one y)

/-- **Up to equivalence there is exactly one equivariant map `U(n)/U(n - 2) → U(n)/U(n - 1)`**
(Bredon, *Introduction to Compact Transformation Groups*, Example V.5.2 (p. 251), with Proposition
V.4.3 (p. 245)); the canonical projection is one. -/
theorem areEquivalentMaps_unitary
    (φ ψ : EquivariantMap (unitaryGroup (Fin 2 ⊕ Fin m) ℂ)
      (unitaryGroup (Fin 2 ⊕ Fin m) ℂ ⧸ unitaryStabTwo m)
      (unitaryGroup (Fin 2 ⊕ Fin m) ℂ ⧸ unitaryStabOne m)) : AreEquivalentMaps φ ψ := by
  obtain ⟨_, d, _, hL⟩ := isFiniteDimRealLieGroup_unitaryGroup (Fin 2 ⊕ Fin m)
  have : LieGroup (𝓡 d) ∞ (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) := hL
  exact forall_areEquivalentMaps_of_isPreconnected (𝓡 d) isClosed_unitaryStabTwo
    isClosed_unitaryStabOne unitaryStabTwo_le_one isPreconnected_fixedPointsNormalizer_unitary φ ψ

/-- **Up to equivalence there is exactly one equivariant map `Sp(n)/Sp(n - 2) → Sp(n)/Sp(n - 1)`**
(Bredon, *Introduction to Compact Transformation Groups*, Example V.5.2 (p. 252), with Proposition
V.4.3 (p. 245)); the canonical projection is one. -/
theorem areEquivalentMaps_quaternionic
    (φ ψ : EquivariantMap (QuatUnitary (Fin 2 ⊕ Fin m))
      (QuatUnitary (Fin 2 ⊕ Fin m) ⧸ quatStabTwo m)
      (QuatUnitary (Fin 2 ⊕ Fin m) ⧸ quatStabOne m)) : AreEquivalentMaps φ ψ := by
  obtain ⟨_, d, _, hL⟩ := isFiniteDimRealLieGroup_quatUnitary (Fin 2 ⊕ Fin m)
  have : LieGroup (𝓡 d) ∞ (QuatUnitary (Fin 2 ⊕ Fin m)) := hL
  exact forall_areEquivalentMaps_of_isPreconnected (𝓡 d) isClosed_quatStabTwo
    isClosed_quatStabOne quatStabTwo_le_one isPreconnected_fixedPointsNormalizer_quat φ ψ

end TopComb
