module

public import TopComb.ConfigurationCoincidences.ConfigurationSpaces

/-!
# Coincidences on the orbits of elementary abelian groups: main results

Let `G` be an elementary abelian group with `p ^ k` elements, `k ≥ 1`, and let
`N = (d - 1) (p ^ k - p ^ (k - 1))`. This module collects results of Sections 7 and 8.4 of
P. V. M. Blagojević, W. Lück, G. M. Ziegler, *Equivariant topology of configuration spaces*,
J. Topology 8 (2015), 414–456, arXiv:1207.2852, on the configuration space `F(ℝᵈ, G)` and on
coincidences `f x = f (g x)` for maps to `ℝᵈ`.

## Main results

* `ConfigurationCoincidences.exists_partialIndex_injTuple_ne_bot`: the partial Fadell–Husseini index
  `Index^{N + 2}(F(ℝᵈ, G); 𝔽_p)` is not zero, for `d ≥ 2`; by
  `ConfigurationCoincidences.exists_partialIndex_injTuple_ne_bot_iff` the page `N + 2` is the first
  page with this property.
* `ConfigurationCoincidences.exists_coincidence`: **the first coincidence theorem.** Let `X` be a
  path connected `G`-space such that the representations of `G` on `H^i(X; 𝔽_p)`, `1 ≤ i ≤ N`, are
  filtered induced. For every continuous map `f : X → ℝᵈ` there are `x ∈ X` and `g ≠ 1` with
  `f x = f (g x)`.
* `ConfigurationCoincidences.exists_coincidence_mem`: the element `g` can be found in a given
  subgroup `H ≠ 1`, with `(d - 1) (|G| - |G/H|)` in place of `N`.
* `ConfigurationCoincidences.exists_continuous_no_coincidence_iff`: maps from the configuration
  space of one vector space to another vector space.
* `JoinBorel.partialIndex_eq_ker_of_subsingleton`: if the cohomology of a `G`-space `X` vanishes
  above the degree `n`, the partial index on the page `n + 2` is the index of `X`.

## Method

For a subgroup `H` of order `p` let `Z` be the space of the families `G → ℝᵈ` that are injective on
every left coset of `H`. It contains `F(ℝᵈ, G)`, and its cohomology vanishes above the degree `N`.
The Fourier coefficients for the characters that are not trivial on `H` define a `G`-map from `Z` to
the nonzero vectors of a representation without trivial summands. So a product of classes of
nontrivial characters lies in the index of `Z`, which is the partial index on the page `N + 2`.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti TopComb.JoinBorel TopComb.ConfigurationCohomology

namespace TopComb.ConfigurationCoincidences

/-! ### Worked examples -/

/-- Let `(ℤ/p)^k`, `k ≥ 1`, act on a path connected space `X` with `H^i(X; 𝔽_p) = 0` for
`1 ≤ i ≤ (d - 1) (p ^ k - p ^ (k - 1))`. Every continuous map `X → ℝᵈ` takes the same value at two
points `x` and `g x`, `g ≠ 1`. -/
example (p k d : ℕ) [Fact p.Prime] (hk : 0 < k) {X : Type} [TopologicalSpace X]
    [PathConnectedSpace X] [MulAction (Multiplicative (Fin k → ZMod p)) X]
    [ContinuousConstSMul (Multiplicative (Fin k → ZMod p)) X]
    (hX : ∀ i, 1 ≤ i → i ≤ (d - 1) * (p ^ k - p ^ (k - 1)) →
      Subsingleton (CohomologyGroup (ZMod p) (TopCat.of X) i))
    {f : X → EuclideanSpace ℝ (Fin d)} (hf : Continuous f) :
    ∃ x : X, ∃ g : Multiplicative (Fin k → ZMod p), g ≠ 1 ∧ f x = f (g • x) :=
  exists_coincidence_of_subsingleton ConfigurationIndex.pow_eq_one_elementaryAbelian
    ConfigurationIndex.card_elementaryAbelian hk (by simp) hX hf

/-- For `p = 2` the element can be prescribed: if `X` is a path connected space with commuting
involutions that generate a group `G` with `2 ^ k` elements, `h` is a nontrivial element of `G` and
`H^i(X; 𝔽₂) = 0` for `1 ≤ i ≤ (d - 1) 2 ^ (k - 1)`, then every continuous map `f : X → ℝᵈ` has a
point `x` with `f x = f (h x)`. -/
example (k d : ℕ) {G : Type} [CommGroup G] [Finite G] (hexp : ∀ g : G, g ^ 2 = 1)
    (hG : Nat.card G = 2 ^ k) {h : G} (hh : h ≠ 1) {X : Type} [TopologicalSpace X]
    [PathConnectedSpace X] [MulAction G X] [ContinuousConstSMul G X]
    (hX : ∀ i, 1 ≤ i → i ≤ (d - 1) * 2 ^ (k - 1) →
      Subsingleton (CohomologyGroup (ZMod 2) (TopCat.of X) i))
    {f : X → EuclideanSpace ℝ (Fin d)} (hf : Continuous f) : ∃ x : X, f x = f (h • x) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hk : 0 < k := Nat.pos_of_ne_zero fun hk ↦ by
    have : Subsingleton G := Finite.card_le_one_iff_subsingleton.1 (by rw [hG, hk, pow_zero])
    exact hh (Subsingleton.elim _ _)
  have h₁ : Nat.card (Subgroup.zpowers h) = 2 :=
    (Nat.card_zpowers h).trans (orderOf_eq_prime (hexp h) hh)
  have h₂ : (Subgroup.zpowers h).index = 2 ^ (k - 1) := by
    have h₂ := (Subgroup.zpowers h).card_mul_index
    rw [h₁, hG, ← Nat.sub_add_cancel hk, pow_succ'] at h₂
    exact Nat.eq_of_mul_eq_mul_left two_pos h₂
  have h₃ : 2 ^ k - 2 ^ (k - 1) = 2 ^ (k - 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ]
    omega
  obtain ⟨x, g, hg, hg', hx⟩ := exists_coincidence_mem (p := 2) (H := Subgroup.zpowers h) hexp
    (fun h' ↦ hh (Subgroup.zpowers_eq_bot.1 h')) (d := d) (by simp) (X := X) (fun i hi hi' ↦ by
      rw [h₂, hG, h₃] at hi'
      have := hX i hi hi'
      exact isFilteredInduced_of_subsingleton) hf
  have h₄ : g = h := by
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hg
    rcases Int.even_or_odd' n with ⟨m, rfl | rfl⟩
    · refine (hg' ?_).elim
      rw [zpow_mul, zpow_ofNat, hexp, one_zpow]
    · rw [zpow_add, zpow_mul, zpow_ofNat, hexp, one_zpow, one_mul, zpow_one]
  exact ⟨x, h₄ ▸ hx⟩

/-- The space `X` has to be connected: the group `G` with the discrete topology is a free `G`-space
with `H^i(G; k) = 0` for all `i ≥ 1`, and there is a map `f : G → ℝ` with `f x ≠ f (g x)` for all
`x` and all `g ≠ 1`. -/
example (k : Type) [Field k] {G : Type} [Group G] [Finite G] [TopologicalSpace G]
    [DiscreteTopology G] :
    (∀ i, 1 ≤ i → Subsingleton (CohomologyGroup k (TopCat.of G) i)) ∧
      ∃ f : G → ℝ, Continuous f ∧ ∀ x g : G, g ≠ 1 → f x ≠ f (g • x) := by
  refine ⟨fun i hi ↦ ?_, fun x ↦ ((Finite.equivFin G x : ℕ) : ℝ), continuous_of_discreteTopology,
    fun x g hg h ↦ hg ?_⟩
  · have h := AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
      (ModuleCat.{0} k) i (ModuleCat.of k k) (TopCat.of G) (by omega)
    have := ModuleCat.subsingleton_of_isZero h
    exact ((TopCat.of G).singularCohomologyDualEquiv (k := k) i).toEquiv.subsingleton
  · have h₁ := (Finite.equivFin G).injective (Fin.ext (Nat.cast_injective h))
    exact mul_eq_right.1 h₁.symm

/-- For four points in the plane that are permuted by `(ℤ/2)²` the number `N` is `2`: the partial
index of `F(ℝ², (ℤ/2)²)` on the fourth page is not zero. -/
example [TopologicalSpace (Multiplicative (Fin 2 → ZMod 2))]
    [DiscreteTopology (Multiplicative (Fin 2 → ZMod 2))] :
    open scoped TopComb.ConfigurationIndex in
    ∃ s ≤ 4, partialIndex (Multiplicative (Fin 2 → ZMod 2)) (ZMod 2)
      (InjTuple (EuclideanSpace ℝ (Fin 2)) (Multiplicative (Fin 2 → ZMod 2))) 4 s ≠ ⊥ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact exists_partialIndex_injTuple_ne_bot (p := 2) (k := 2) (d := 2)
    ConfigurationIndex.pow_eq_one_elementaryAbelian ConfigurationIndex.card_elementaryAbelian
    two_pos le_rfl (by simp)

end TopComb.ConfigurationCoincidences
