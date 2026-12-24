module

public import TopComb.KTheory.FixedPointRepresentationExamples.ConnectedSumConnectivity
public import TopComb.KTheory.FixedPointRepresentationExamples.ConnectedSumFramings
public import TopComb.KTheory.FixedPointRepresentationExamples.OrderFive
public import TopComb.TransformationGroups.InvolutionFixedDegrees

@[expose] public section

/-!
# Actions of the group of order five on connected sums of copies of `S⁴ × S⁴`

Let the group `G` of order 5 act smoothly on a connected sum of copies of `S⁴ × S⁴` with isolated
fixed points only. Then the representations of `G` on the tangent spaces at the fixed points are
equivalent (G. E. Bredon, *Introduction to Compact Transformation Groups*, Exercise VI.12
(p. 367)).

The manifold is 3-connected and its tangent bundle is stably trivial. These two properties are those
which the proof uses.

* `TopComb.nonempty_tangentRep_iso_of_isNConnected_three`: smooth actions of the group of order 5
  with isolated fixed points on a 3-connected manifold of dimension at most 9 with a stably trivial
  tangent bundle;
* `TopComb.IsConnectedSumOfSphereProducts`: the class of the connected sums of copies of `S⁴ × S⁴`;
* `TopComb.IsConnectedSumOfSphereProducts.isNConnected`,
  `TopComb.IsConnectedSumOfSphereProducts.isStablyTrivial`: the two properties of these manifolds;
* `TopComb.nonempty_tangentRep_iso_of_isConnectedSumOfSphereProducts`: the actions on them.
-/

noncomputable section

open Function Metric Module Set Topology MulAction TopComb.KTheory
  TopComb.EquivariantVectorBundle
open TopologicalSpace (IsNConnected isNConnected_iff)
open scoped Manifold ContDiff

namespace TopComb

/-! ### Isolated fixed points -/

section Isolated

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] (J : ModelWithCorners ℝ EG HG) [J.Boundaryless]
  {G : Type} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup J ∞ G]
  {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM) [IM.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  [MulAction G M] [ContMDiffSMul J IM ∞ G M]

include J in
/-- At an isolated fixed point of a smooth action zero is the only fixed tangent vector. -/
theorem finrank_fixedTangentSubspace_eq_zero [CompactSpace G]
    [DiscreteTopology (fixedPoints G M)] {x : M} (hx : ∀ g : G, g • x = x) :
    finrank ℝ (TauCeti.fixedTangentSubspace IM G x) = 0 := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup J ∞
  refine (isLocallyEuclideanAt_fixedPoints_of_contMDiffSMul IM J (⟨x, hx⟩ : fixedPoints G M)).eq
    ⟨fun _ => ⟨x, hx⟩, .of_continuous_injective_isOpenMap continuous_const
      (injective_of_subsingleton _) fun _ _ => isOpen_discrete _, 0, rfl⟩

/-- **Actions of the group of order 5 with isolated fixed points**: let the group `G` of order 5 act
smoothly and with isolated fixed points on the manifold `M` of dimension at most 9. If `M` is
3-connected and the tangent bundle of `M` is stably trivial, then the representations of `G` on the
tangent spaces at any two fixed points are equivalent. -/
theorem nonempty_tangentRep_iso_of_isNConnected_three [DiscreteTopology G] (h5 : Nat.card G = 5)
    (hM : IsNConnected 3 M) (hT : (tangentBundleOf IM M).IsStablyTrivial)
    (hd : finrank ℝ EM ≤ 9) [DiscreteTopology (fixedPoints G M)] {x y : M}
    (hx : ∀ g : G, g • x = x) (hy : ∀ g : G, g • y = y) :
    Nonempty (tangentRep J IM hx ≅ tangentRep J IM hy) := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have : IsCyclic G := have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    isCyclic_of_prime_card h5
  obtain ⟨χ, hχ⟩ := exists_injective_character G
  have : SimplyConnectedSpace M := hM.simplyConnectedSpace (by norm_num)
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul («I» := J) (I' := IM) ∞
  exact nonempty_tangentRep_iso_of_isStablyDivisible_five J IM hx hy h5 hχ
    (fun i hi => hM.subsingleton_homotopyGroup (by omega) x)
    (fun ψ => (hT.isStablyDivisible (by norm_num)).pullback ψ) hd
    (by rw [finrank_fixedTangentSubspace_eq_zero J IM hx,
      finrank_fixedTangentSubspace_eq_zero J IM hy])

end Isolated

/-! ### Connected sums of copies of `S⁴ × S⁴` -/

section Sums

open TauCeti

/-- The Euclidean space of dimension 8. -/
local notation "E₈" => EuclideanSpace ℝ (Fin 8)

/-- The sphere `S⁴`. -/
local notation "S⁴" => sphere (0 : EuclideanSpace ℝ (Fin 5)) 1

/-- **The connected sums of copies of `S⁴ × S⁴`**: the smallest class of smooth manifolds of
dimension 8 which contains the manifolds diffeomorphic to `S⁴ × S⁴`, and which contains with two
Hausdorff manifolds `M` and `N` each manifold diffeomorphic to the connected sum of `M` and `N`
along two smooth balls `e₁ : ℝ⁸ → M` and `e₂ : ℝ⁸ → N`. The orientations of the balls are
arbitrary. -/
inductive IsConnectedSumOfSphereProducts :
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace E₈ M], Prop
  /-- The product of two spheres. -/
  | sphereProd {M : Type} [TopologicalSpace M] [ChartedSpace E₈ M]
      (φ : M ≃ₘ^∞⟮𝓡 8, (𝓡 4).prod (𝓡 4)⟯ (S⁴ × S⁴)) : IsConnectedSumOfSphereProducts M
  /-- The connected sum of two manifolds of the class. -/
  | connectedSum {M N P : Type} [TopologicalSpace M] [ChartedSpace E₈ M] [IsManifold (𝓡 8) ∞ M]
      [T2Space M] [TopologicalSpace N] [ChartedSpace E₈ N] [IsManifold (𝓡 8) ∞ N] [T2Space N]
      [TopologicalSpace P] [ChartedSpace E₈ P] {e₁ : E₈ → M} {e₂ : E₈ → N}
      (h₁ : IsOpenEmbedding e₁) (h₂ : IsOpenEmbedding e₂)
      (d₁ : IsLocalDiffeomorph 𝓘(ℝ, E₈) (𝓡 8) ∞ e₁) (d₂ : IsLocalDiffeomorph 𝓘(ℝ, E₈) (𝓡 8) ∞ e₂)
      (φ : letI := ConnectedSum.chartedSpace (H := E₈) h₁ h₂
        P ≃ₘ^∞⟮𝓡 8, 𝓡 8⟯ ConnectedSum e₁ e₂)
      (hM : IsConnectedSumOfSphereProducts M) (hN : IsConnectedSumOfSphereProducts N) :
      IsConnectedSumOfSphereProducts P

variable {M : Type} [TopologicalSpace M] [ChartedSpace E₈ M]

/-- A connected sum of copies of `S⁴ × S⁴` is 3-connected. -/
theorem IsConnectedSumOfSphereProducts.isNConnected (h : IsConnectedSumOfSphereProducts M) :
    IsNConnected 3 M := by
  induction h with
  | sphereProd φ =>
    have hf : finrank ℝ (EuclideanSpace ℝ (Fin 5)) = 4 + 1 := finrank_euclideanSpace_fin
    have h1 : IsNConnected 3 S⁴ := isNConnected_iff.2
      ⟨⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩, fun k hk x =>
        TauCeti.subsingleton_homotopyGroup_sphere_of_lt hf (by rw [Nat.card_fin]; omega) x⟩
    exact φ.toHomeomorph.isNConnected_space_iff.2
      (TopologicalSpace.isNConnected_prod_iff.2 ⟨h1, h1⟩)
  | @connectedSum M N P _ _ _ _ _ _ _ _ _ _ e₁ e₂ h₁ h₂ d₁ d₂ φ _ _ hM hN =>
    let := ConnectedSum.chartedSpace (H := E₈) h₁ h₂
    have := ChartedSpace.locallyPathConnectedSpace E₈ M
    have := ChartedSpace.locallyPathConnectedSpace E₈ N
    exact φ.toHomeomorph.isNConnected_space_iff.2
      (isNConnected_connectedSum (by rw [finrank_euclideanSpace_fin]; norm_num) h₁ h₂ hM hN)

/-- The tangent bundle of a connected sum of copies of `S⁴ × S⁴` is stably trivial. -/
theorem IsConnectedSumOfSphereProducts.isStablyTrivial (h : IsConnectedSumOfSphereProducts M)
    [IsManifold (𝓡 8) ∞ M] : (tangentBundleOf (𝓡 8) M).IsStablyTrivial := by
  suffices H : ∀ _ : IsManifold (𝓡 8) ∞ M, (tangentBundleOf (𝓡 8) M).IsStablyTrivial from H _
  induction h with
  | sphereProd φ =>
    intro _
    have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 5)) = 4 + 1) := ⟨finrank_euclideanSpace_fin⟩
    obtain ⟨m, n, h⟩ := exists_hasFraming (isStablyTrivial_tangentBundleOf_sphere_prod
      (E := EuclideanSpace ℝ (Fin 5)) (n := 4) (E' := EuclideanSpace ℝ (Fin 5)) (n' := 4))
    exact (h.of_isLocalDiffeomorph φ.isLocalDiffeomorph).isStablyTrivial
  | @connectedSum M N P _ _ _ _ _ _ _ _ _ _ e₁ e₂ h₁ h₂ d₁ d₂ φ _ _ hM hN =>
    intro _
    let := ConnectedSum.chartedSpace (H := E₈) h₁ h₂
    have : IsManifold (𝓡 8) ∞ (ConnectedSum e₁ e₂) := ConnectedSum.isManifold (n := ⊤) h₁ h₂ d₁ d₂
    obtain ⟨m, n, h⟩ := exists_hasFraming
      (isStablyTrivial_tangentBundleOf_connectedSum (hM ‹_›) (hN ‹_›) h₁ h₂ d₁ d₂)
    exact (h.of_isLocalDiffeomorph φ.isLocalDiffeomorph).isStablyTrivial

/-- A connected sum of copies of `S⁴ × S⁴` is a compact Hausdorff space. -/
theorem IsConnectedSumOfSphereProducts.compactSpace_t2Space
    (h : IsConnectedSumOfSphereProducts M) : CompactSpace M ∧ T2Space M := by
  induction h with
  | sphereProd φ => exact ⟨φ.toHomeomorph.symm.compactSpace, φ.toHomeomorph.symm.t2Space⟩
  | @connectedSum M N P _ _ _ _ _ _ _ _ _ _ e₁ e₂ h₁ h₂ d₁ d₂ φ _ _ hM hN =>
    let := ConnectedSum.chartedSpace (H := E₈) h₁ h₂
    have := hM.1
    have := hN.1
    have := ConnectedSum.compactSpace h₁ h₂
    have := ConnectedSum.t2Space h₁ h₂
    exact ⟨φ.toHomeomorph.symm.compactSpace, φ.toHomeomorph.symm.t2Space⟩

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] (J : ModelWithCorners ℝ EG HG) [J.Boundaryless]
  {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [ChartedSpace HG G]
  [LieGroup J ∞ G] [IsManifold (𝓡 8) ∞ M] [MulAction G M] [ContMDiffSMul J (𝓡 8) ∞ G M]

/-- **Actions of the group of order 5 on connected sums of copies of `S⁴ × S⁴`**: the
representations of the group `G` of order 5 at any two fixed points of a smooth action with isolated
fixed points are equivalent (G. E. Bredon, *Introduction to Compact Transformation Groups*, Exercise
VI.12 (p. 367)). -/
theorem nonempty_tangentRep_iso_of_isConnectedSumOfSphereProducts (h5 : Nat.card G = 5)
    (hM : IsConnectedSumOfSphereProducts M) [DiscreteTopology (fixedPoints G M)] {x y : M}
    (hx : ∀ g : G, g • x = x) (hy : ∀ g : G, g • y = y) :
    Nonempty (tangentRep J (𝓡 8) hx ≅ tangentRep J (𝓡 8) hy) :=
  nonempty_tangentRep_iso_of_isNConnected_three J (𝓡 8) h5 hM.isNConnected hM.isStablyTrivial
    (by rw [finrank_euclideanSpace_fin]; norm_num) hx hy

end Sums

end TopComb
