module

public import TopComb.TransformationGroups.ComplementaryDimensionSectionVanKampen

/-!
# The correspondence between actions and orbit spaces

The last paragraph of Theorem V.2.1 of G. E. Bredon, *Introduction to Compact Transformation
Groups* (Academic Press, 1972), p. 230, for an orthogonal action `ρ` of a compact Lie group `G` that
is transitive on `Sᵈ` and `m ≥ 1`: `M ↦ M/G` is a one-one correspondence between the equivalence
classes of the actions `TopComb.IsComplementaryAction ρ m M` and the homeomorphism classes of the
compact acyclic `(m + 1)`-manifolds with boundary; and `M` is simply connected if and only if `M/G`
is, and then `M/G` is contractible.

## Main results

* `TopComb.isComplementaryAction_of_complementaryDimension`: under the hypotheses of the theorem
  there is a representation `ρ` with `IsComplementaryAction ρ (n - d - 1) M`.
* `TopComb.IsComplementaryAction.exists_equivariant_homeomorph_iff`: two actions are equivalent if
  and only if the orbit spaces are homeomorphic.
* `TopComb.complementaryDimension_simplyConnected`: the statement on simple connectivity.
-/

@[expose] public section

noncomputable section

open Set Topology TopologicalSpace MulAction

namespace TopComb

/-- **The hypotheses of Theorem V.2.1 give an action of complementary dimension** (Bredon,
*Introduction to Compact Transformation Groups*, Theorem V.2.1(a), p. 230), for some orthogonal
representation `ρ` of `G` on `ℝᵈ⁺¹`. -/
theorem isComplementaryAction_of_complementaryDimension {G : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [MulAction G M] [ContinuousSMul G M]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hM : IsLocallySmooth G M) (hS : Cech.IsIntCohomologySphere M n) {H : Subgroup G}
    (hH : IsPrincipalIsotropy G M H) {d : ℕ} (hd : coveringDim (G ⧸ H) = d)
    (hdn : 1 ≤ n - d - 1) {x₀ : M} (hx₀ : x₀ ∈ fixedPoints G M)
    (hloc : IsLocallyEuclideanAt (⟨x₀, hx₀⟩ : fixedPoints G M) (n - d - 1)) :
    ∃ ρ : G →* Matrix.orthogonalGroup (Fin (d + 1)) ℝ, Continuous ρ ∧
      IsComplementaryAction ρ (n - d - 1) M := by
  obtain ⟨ρ, hρ, h⟩ := complementaryDimension_orbit hG hM hS hH hd hdn hx₀ hloc
  have hn : n - d - 1 + d + 1 = n := by omega
  refine ⟨ρ, hρ, fun x => ?_, hM, hn.symm ▸ hS, fun x hx => (h x hx).2, x₀, hx₀, hloc⟩
  have h₁ := isLocallyEuclideanAt_of_chartedSpace (E := EuclideanSpace ℝ (Fin n)) x
  rwa [finrank_euclideanSpace_fin, ← hn] at h₁

/-- An equivariant homeomorphism induces a homeomorphism of the orbit spaces. -/
theorem nonempty_quotient_homeomorph_of_equivariant {G M N : Type*} [Group G] [TopologicalSpace M]
    [TopologicalSpace N] [MulAction G M] [MulAction G N] (F : M ≃ₜ N)
    (hF : ∀ (g : G) (x : M), F (g • x) = g • F x) :
    Nonempty (orbitRel.Quotient G M ≃ₜ orbitRel.Quotient G N) := by
  have hF' : ∀ (g : G) (y : N), F.symm (g • y) = g • F.symm y := fun g y => by
    rw [F.symm_apply_eq, hF, F.apply_symm_apply]
  have h₁ : ∀ a b : M, orbitRel G M a b → orbitRel G N (F a) (F b) := by
    rintro _ b ⟨g, rfl⟩
    exact ⟨g, (hF g b).symm⟩
  have h₂ : ∀ a b : N, orbitRel G N a b → orbitRel G M (F.symm a) (F.symm b) := by
    rintro _ b ⟨g, rfl⟩
    exact ⟨g, (hF' g b).symm⟩
  refine ⟨⟨⟨Quotient.map F h₁, Quotient.map F.symm h₂, ?_, ?_⟩, ?_, ?_⟩⟩
  · rintro ⟨x⟩
    exact congrArg (Quotient.mk (orbitRel G M)) (F.symm_apply_apply x)
  · rintro ⟨y⟩
    exact congrArg (Quotient.mk (orbitRel G N)) (F.apply_symm_apply y)
  · exact F.continuous.quotient_map' h₁
  · exact F.symm.continuous.quotient_map' h₂

namespace IsComplementaryAction

variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G] {d m : ℕ}
  {ρ : G →* Matrix.orthogonalGroup (Fin (d + 1)) ℝ} {M N : Type} [TopologicalSpace M]
  [T2Space M] [SecondCountableTopology M] [CompactSpace M] [MulAction G M] [ContinuousSMul G M]
  [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [CompactSpace N] [MulAction G N]
  [ContinuousSMul G N]

/-- **Two actions are equivalent if and only if their orbit spaces are homeomorphic** (Bredon,
*Introduction to Compact Transformation Groups*, Theorem V.2.1, p. 230), for locally smooth actions
on cohomology spheres with the same orthogonal action `ρ` on `Sᵈ` and fixed point sets of
complementary dimension `m ≥ 1`. -/
theorem exists_equivariant_homeomorph_iff (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hm : m ≠ 0) (h : IsComplementaryAction ρ m M) (h' : IsComplementaryAction ρ m N) :
    (∃ F : M ≃ₜ N, ∀ (g : G) (x : M), F (g • x) = g • F x) ↔
      Nonempty (orbitRel.Quotient G M ≃ₜ orbitRel.Quotient G N) := by
  constructor
  · rintro ⟨F, hF⟩
    exact nonempty_quotient_homeomorph_of_equivariant F hF
  · rintro ⟨f⟩
    obtain ⟨F, hF, -⟩ := h.exists_homeomorph hG hm h' f
    exact ⟨F, hF⟩

end IsComplementaryAction

/-- **Simple connectivity in Theorem V.2.1** (Bredon, *Introduction to Compact Transformation
Groups*, Theorem V.2.1, p. 230). Let a compact Lie group `G` act locally smoothly on a compact
`n`-manifold `M` that is an integral Čech cohomology `n`-sphere, with principal isotropy group `H`
and principal orbits of dimension `d = dim G/H`. Let `n - d - 1 ≥ 1` and let some point of `M^G`
have a neighbourhood in `M^G` homeomorphic to `ℝⁿ⁻ᵈ⁻¹`. Then `M` is simply connected if and only if
`M* = M/G` is simply connected, and then `M*` is contractible. -/
theorem complementaryDimension_simplyConnected {G : Type} [Group G] [TopologicalSpace G]
    [CompactSpace G] {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [MulAction G M] [ContinuousSMul G M]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hM : IsLocallySmooth G M) (hS : Cech.IsIntCohomologySphere M n) {H : Subgroup G}
    (hH : IsPrincipalIsotropy G M H) {d : ℕ} (hd : coveringDim (G ⧸ H) = d)
    (hdn : 1 ≤ n - d - 1) {x₀ : M} (hx₀ : x₀ ∈ fixedPoints G M)
    (hloc : IsLocallyEuclideanAt (⟨x₀, hx₀⟩ : fixedPoints G M) (n - d - 1)) :
    (SimplyConnectedSpace M ↔ SimplyConnectedSpace (orbitRel.Quotient G M)) ∧
      (SimplyConnectedSpace (orbitRel.Quotient G M) →
        ContractibleSpace (orbitRel.Quotient G M)) := by
  obtain ⟨ρ, hρ, h⟩ :=
    isComplementaryAction_of_complementaryDimension hG hM hS hH hd hdn hx₀ hloc
  have hm : n - d - 1 ≠ 0 := by omega
  exact ⟨⟨fun _ => h.simplyConnectedSpace_quotient hG, fun _ => h.simplyConnectedSpace hG hm hρ⟩,
    fun _ => h.contractibleSpace_quotient hG hm⟩

end TopComb
