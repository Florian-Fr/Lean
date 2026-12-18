module

public import TopComb.TransformationGroups.MaximalTori
public import TopComb.CompactLie.WeylEuler
public import TauCeti.Geometry.Lie.Subgroup.Weyl.Finite

/-!
# Chapter 0, Section 6: maximal tori of compact Lie groups

Statements of Section 6 of Chapter 0 of G. E. Bredon, *Introduction to Compact Transformation
Groups*, for Mathlib's model of a Lie group: a group `G` with a smooth structure `LieGroup I ∞ G`
modelled on a finite-dimensional real space `E`. The book calls a topological group Lie if it
admits analytic local coordinates near `e` (p. 22) and does not take the structure as part of the
data (p. 23); here a structure is chosen. A Lie group in this model is Hausdorff and a topological
group (TauCeti's `ModelWithCorners.t2Space_of_lieGroup` and `topologicalGroup_of_lieGroup`), so the
book's standing assumptions need not be stated.

A torus of `G` is TauCeti's `TauCeti.Lie.IsTorus`, a compact connected commutative subgroup, and a
maximal torus is `TauCeti.Lie.IsMaximalTorus`, a torus not properly contained in another torus
(p. 26). A closed subgroup of a Lie group is a Lie group (p. 23), so these are the toral subgroups
of the book. The normalizer `N(T)` is `Subgroup.normalizer (T : Set G)`, and "conjugate" means
`x ↦ g x g⁻¹`, written `MulAut.conj g`. The centralizer `Z(T)` is
`Subgroup.centralizer (T : Set G)`, and the identity component `N₀(T)` of `N(T)` is
`connectedComponentIn (N(T) : Set G) 1`.

Proposition 0.6.3 is stated for `G` in `Type`. The Euler characteristic `χ(M) = Σ (-1)ⁱ rank Hᵢ(M)`
(p. 27) is written as the alternating sum of the dimensions of the singular homology groups with
rational coefficients, which are finite-dimensional, Mathlib's
`AlgebraicTopology.singularHomologyFunctor`; the rank of `Hᵢ(M)` is the dimension of `Hᵢ(M; ℚ)` by
the universal coefficient theorem. The singular homology functor and its coefficients live in the
universe of the space. `N(T)/T` is the quotient
`Subgroup.normalizer (T : Set G) ⧸ T.subgroupOf (Subgroup.normalizer (T : Set G))`, of order
`Nat.card`, and the coset spaces `G ⧸ T` and `G ⧸ N(T)` carry the quotient topology. The proof is
not the one of the book: `χ(G/T) = ord(N(T)/T)` comes from the Morse function `gT ↦ B(Ad g X, X)`
on `G/T` (`TopComb.isMorse_weylHeight`), whose critical points are the elements of `N(T)/T`, all of
even index, and `χ(G/N(T)) = 1` from the `ord(N(T)/T)`-sheeted covering `G/T → G/N(T)`
(`TopComb.isCoveringMap_quotientMapOfLE_normalizer`).
-/

@[expose] public section

open Set Topology Manifold TauCeti.Lie

open scoped ContDiff

namespace CompactTransformationGroups

/-- **Lemma 0.6.1** (p. 26). The automorphism group `Aut T` of a torus `T` is discrete in the
compact-open topology. A torus is a compact connected commutative Lie group (p. 26); `Aut T` is the
set of continuous automorphisms, a subspace of `C(T, T)` with the compact-open topology. -/
theorem lemma_0_6_1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {T : Type*} [TopologicalSpace T] [ChartedSpace H T] [CommGroup T] [LieGroup I ∞ T]
    [CompactSpace T] [ConnectedSpace T] :
    DiscreteTopology (range fun e : T ≃ₜ* T => (⟨e, e.continuous⟩ : C(T, T))) := by
  let _ : IsTopologicalGroup T := topologicalGroup_of_lieGroup I ∞
  have h := TopComb.discreteTopology_setOf_map_mul
    (TopComb.exists_nhds_one_forall_eq_bot_of_lieGroup I (T := T))
  refine h.of_subset ?_
  rintro _ ⟨e, rfl⟩ x y
  exact map_mul e x y

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)

include I

section Weyl

variable {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

/-- **Corollary 0.6.2** (p. 26). If `T` is a maximal torus of the compact Lie group `G`, then
`N(T)/T` (the Weyl group) is finite. -/
theorem corollary_0_6_2 [CompactSpace G] {T : Subgroup G} (hT : IsMaximalTorus T) :
    Finite (Subgroup.normalizer (T : Set G) ⧸ T.subgroupOf (Subgroup.normalizer (T : Set G))) :=
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  hT.finite_normalizerQuotient I

end Weyl

section Euler

open TauCeti Module

variable {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

/-- **Proposition 0.6.3, the torus** (p. 27). If `T` is a maximal torus of the compact Lie group
`G` and `N = N(T)`, then `χ(G/T) = ord(N/T)`: the rational singular homology of `G/T` is
finite-dimensional in each degree and `Σ (-1)ⁱ dim Hᵢ(G/T; ℚ) = ord(N/T)`. -/
theorem proposition_0_6_3_torus [CompactSpace G] {T : Subgroup G} (hT : IsMaximalTorus T) :
    (∀ i : ℕ, Module.Finite ℚ (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) i).obj
      (ModuleCat.of ℚ ℚ)).obj (TopCat.of (G ⧸ T)))) ∧
    ∑ᶠ i : ℕ, (-1 : ℤ) ^ i * finrank ℚ (((AlgebraicTopology.singularHomologyFunctor
      (ModuleCat.{0} ℚ) i).obj (ModuleCat.of ℚ ℚ)).obj (TopCat.of (G ⧸ T))) =
      Nat.card (Subgroup.normalizer (T : Set G) ⧸
        T.subgroupOf (Subgroup.normalizer (T : Set G))) := by
  have := TopComb.finiteCWType_quotient I (TopComb.isClosed_of_isMaximalTorus I hT)
  refine ⟨fun i ↦ finite_singularHomology_of_finiteCWType (G ⧸ T) (ModuleCat.of ℚ ℚ) i, ?_⟩
  rw [← eulerChar_eq_finsum_finrank_singularHomology (G ⧸ T) ℚ]
  exact TopComb.eulerChar_quotient_maximalTorus I hT

/-- **Proposition 0.6.3, the normalizer** (p. 27). If `T` is a maximal torus of the compact Lie
group `G` and `N = N(T)`, then `χ(G/N) = 1`: the rational singular homology of `G/N` is
finite-dimensional in each degree and `Σ (-1)ⁱ dim Hᵢ(G/N; ℚ) = 1`. -/
theorem proposition_0_6_3_normalizer [CompactSpace G] {T : Subgroup G} (hT : IsMaximalTorus T) :
    (∀ i : ℕ, Module.Finite ℚ (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) i).obj
      (ModuleCat.of ℚ ℚ)).obj (TopCat.of (G ⧸ Subgroup.normalizer (T : Set G))))) ∧
    ∑ᶠ i : ℕ, (-1 : ℤ) ^ i * finrank ℚ (((AlgebraicTopology.singularHomologyFunctor
      (ModuleCat.{0} ℚ) i).obj (ModuleCat.of ℚ ℚ)).obj
        (TopCat.of (G ⧸ Subgroup.normalizer (T : Set G)))) = 1 := by
  have := TopComb.finiteCWType_quotient I (TopComb.isClosed_normalizer_of_isMaximalTorus I hT)
  refine ⟨fun i ↦ finite_singularHomology_of_finiteCWType (G ⧸ Subgroup.normalizer (T : Set G))
    (ModuleCat.of ℚ ℚ) i, ?_⟩
  rw [← eulerChar_eq_finsum_finrank_singularHomology (G ⧸ Subgroup.normalizer (T : Set G)) ℚ]
  exact TopComb.eulerChar_quotient_normalizer I hT

/-- **Proposition 0.6.3** (p. 27). If `T` is a maximal torus of the compact Lie group `G` and
`N = N(T)`, then `χ(G/N) = 1` and `χ(G/T) = ord(N/T)`. Here `χ(M) = Σ (-1)ⁱ dim Hᵢ(M; ℚ)`, the
rational singular homology groups being finite-dimensional
(`CompactTransformationGroups.proposition_0_6_3_normalizer`,
`CompactTransformationGroups.proposition_0_6_3_torus`). -/
theorem proposition_0_6_3 [CompactSpace G] {T : Subgroup G} (hT : IsMaximalTorus T) :
    ∑ᶠ i : ℕ, (-1 : ℤ) ^ i * finrank ℚ (((AlgebraicTopology.singularHomologyFunctor
      (ModuleCat.{0} ℚ) i).obj (ModuleCat.of ℚ ℚ)).obj
        (TopCat.of (G ⧸ Subgroup.normalizer (T : Set G)))) = 1 ∧
    ∑ᶠ i : ℕ, (-1 : ℤ) ^ i * finrank ℚ (((AlgebraicTopology.singularHomologyFunctor
      (ModuleCat.{0} ℚ) i).obj (ModuleCat.of ℚ ℚ)).obj (TopCat.of (G ⧸ T))) =
      Nat.card (Subgroup.normalizer (T : Set G) ⧸
        T.subgroupOf (Subgroup.normalizer (T : Set G))) :=
  ⟨(proposition_0_6_3_normalizer I hT).2, (proposition_0_6_3_torus I hT).2⟩

end Euler

section Conjugacy

variable {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

/-- **Theorem 0.6.4** (p. 28). Let `T` be a maximal torus of the compact connected Lie group `G` and
let `g ∈ G`. Then `k⁻¹ g k ∈ T` for some `k ∈ G`. -/
theorem theorem_0_6_4 [CompactSpace G] [ConnectedSpace G] {T : Subgroup G}
    (hT : IsMaximalTorus T) (g : G) : ∃ k : G, k⁻¹ * g * k ∈ T := by
  have hg : g ∈ ⋃ a : G, (T.map (MulAut.conj a).toMonoidHom : Set G) := by
    rw [hT.iUnion_map_conj_eq_univ I]
    exact mem_univ g
  obtain ⟨k, t, ht, hkt⟩ := mem_iUnion.1 hg
  refine ⟨k, ?_⟩
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hkt
  rw [← hkt]
  simpa [mul_assoc] using ht

/-- **Corollary 0.6.5** (p. 28). Any two maximal tori of a compact Lie group `G` are conjugate in
`G`. -/
theorem corollary_0_6_5 [CompactSpace G] {S T : Subgroup G} (hS : IsMaximalTorus S)
    (hT : IsMaximalTorus T) : ∃ g : G, S.map (MulAut.conj g).toMonoidHom = T :=
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  hS.exists_map_conj_eq I hT

/-- **Corollary 0.6.6** (p. 28). Let `T` be a maximal torus of a compact Lie group `G`, let `A ⊆ T`,
and let `g ∈ G` with `g A g⁻¹ ⊆ T`. Then there is `k ∈ N(T)` with `k a k⁻¹ = g a g⁻¹` for all
`a ∈ A`. -/
theorem corollary_0_6_6 [CompactSpace G] {T : Subgroup G} (hT : IsMaximalTorus T) (A : Set G)
    (hA : A ⊆ T) (g : G) (hg : ∀ a ∈ A, g * a * g⁻¹ ∈ T) :
    ∃ k ∈ Subgroup.normalizer (T : Set G), ∀ a ∈ A, k * a * k⁻¹ = g * a * g⁻¹ :=
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  TopComb.Lie.IsMaximalTorus.exists_mem_normalizer_forall_conj_eq I hT hA hg

/-- **Corollary 0.6.7** (p. 28). Let `T` be a torus in the compact connected Lie group `G` and let
`g ∈ G` commute with each element of `T`. Then there is a maximal torus of `G` containing both `g`
and `T`. -/
theorem corollary_0_6_7 [CompactSpace G] [ConnectedSpace G] {T : Subgroup G} (hT : IsTorus T)
    (g : G) (hg : ∀ t ∈ T, g * t = t * g) :
    ∃ T' : Subgroup G, IsMaximalTorus T' ∧ g ∈ T' ∧ T ≤ T' := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  obtain ⟨T', hT', hTT', hg'⟩ :=
    TopComb.Lie.IsTorus.exists_isMaximalTorus_le_mem_of_commute I hT hg
  exact ⟨T', hT', hg', hTT'⟩

/-- **Corollary 0.6.8** (p. 29). Let `T` be an arbitrary torus in the compact connected Lie group
`G`. Then the centralizer `Z(T)` of `T` in `G` is connected and is precisely the identity
component of `N(T)`. -/
theorem corollary_0_6_8 [CompactSpace G] [ConnectedSpace G] {T : Subgroup G} (hT : IsTorus T) :
    IsConnected (Subgroup.centralizer (T : Set G) : Set G) ∧
      (Subgroup.centralizer (T : Set G) : Set G) =
        connectedComponentIn (Subgroup.normalizer (T : Set G) : Set G) 1 :=
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  ⟨TopComb.Lie.IsTorus.isConnected_centralizer I hT,
    TopComb.Lie.IsTorus.centralizer_eq_connectedComponentIn I hT⟩

end Conjugacy

end CompactTransformationGroups
