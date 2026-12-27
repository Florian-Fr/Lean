module

public import TopComb.ConfigurationCoincidences.CosetConfigurations
public import TopComb.ConfigurationCoincidences.HighRows
public import TopComb.ElementaryAbelianIndex.Dold

/-!
# The partial index of the families that are injective on the cosets of a subgroup

Let `G` be a finite elementary abelian `p`-group, `H ≠ 1` a subgroup, `V` a real vector space of
dimension `d ≥ 2`, and `n = (d - 1) (|G| - |G/H|)`. The cohomology of the `G`-space
`Z = cosetConfiguration V H` of the families `G → V` that are injective on the left cosets of `H`
vanishes above the degree `n`, so that the partial index `Index^{n + 2}(Z)` is the index of `Z`,
and the index of `Z` is not zero because `Z` has a `G`-map to the nonzero vectors of a
representation without trivial summands. By monotonicity `Index^{n + 2}(X) ≠ 0` for every `G`-space
`X` with a `G`-map `X → Z`.

* `exists_partialIndex_ne_bot`: this statement, with the bound `s ≤ d (|G| - |G/H|)` for the degree;
* `isEmpty_equivariantMap_cosetConfiguration`: there is no `G`-map `X → Z` from a path connected
  `G`-space `X` such that the representations on `H^q(X; 𝔽_p)`, `1 ≤ q ≤ n`, are filtered induced.

References: P. V. M. Blagojević, W. Lück, G. M. Ziegler, *Equivariant topology of configuration
spaces*, J. Topology 8 (2015), Section 7.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti TopComb.ConfigurationCohomology TopComb.Volovikov TopComb.JoinBorel

namespace TopComb

variable {p : ℕ} {G : Type} [Group G]

/-- If Volovikov's index of a `G`-space is at most `m`, then the partial Fadell–Husseini index
`Index^r(X; 𝔽_p)` is not zero in some degree `s ≤ m`, for every `r` with `r ≥ n + 2`, where
`H^q(X; 𝔽_p) = 0` for all `q > n`. -/
theorem JoinBorel.exists_partialIndex_ne_bot_of_volovikovIndex_le [TopologicalSpace G]
    [DiscreteTopology G] {X : Type} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    {m n r : ℕ} (hm : volovikovIndex p G X ≤ (m : ℕ∞))
    (hX : ∀ q, n < q → Subsingleton (CohomologyGroup (ZMod p) (TopCat.of X) q)) (hr : n + 2 ≤ r) :
    ∃ s ≤ m, partialIndex G (ZMod p) X r s ≠ ⊥ := by
  by_contra! h
  have h₁ : ((m + 1 : ℕ) : ℕ∞) ≤ volovikovIndex p G X := le_volovikovIndex_iff.2 fun s hs ↦ by
    refine (injective_iff_map_eq_zero _).2 fun a ha ↦ ?_
    obtain ⟨u, rfl⟩ := (comparisonBaseEquiv G (ZMod p) s).surjective a
    have h₂ : u ∈ partialIndex G (ZMod p) X r s := by
      rw [partialIndex_eq_ker_of_subsingleton hX hr, LinearMap.mem_ker]
      exact (cohomologyMap_projHom_eq_zero_iff (X := X) u).2 ha
    rw [h s (by omega), Submodule.mem_bot] at h₂
    exact (congrArg _ h₂).trans (map_zero _)
  have := Nat.cast_le.1 (h₁.trans hm)
  omega

namespace ConfigurationCoincidences

variable {G : Type} [CommGroup G] [Finite G] [Fact p.Prime] {V : Type} [NormedAddCommGroup V]
  [NormedSpace ℝ V] {d : ℕ} (hexp : ∀ g : G, g ^ p = 1) {H : Subgroup G} (hH : H ≠ ⊥)
include hexp hH

/-- **The partial index of a `G`-space with a `G`-map to the space of the families that are
injective on the left cosets of a subgroup `H ≠ 1` is not zero** on the page `n + 2`,
`n = (d - 1) (|G| - |G/H|)`, for a finite elementary abelian `p`-group `G` and a real vector space
`V` of dimension `d ≥ 2`. There is a nonzero element in some degree `s ≤ d (|G| - |G/H|)`. -/
theorem exists_partialIndex_ne_bot [TopologicalSpace G] [DiscreteTopology G] (hd : 2 ≤ d)
    (hV : Module.finrank ℝ V = d) {X : Type} [TopologicalSpace X] [MulAction G X]
    [ContinuousSMul G X] (f : EquivariantMap G X (cosetConfiguration V H)) :
    ∃ s ≤ d * (Nat.card G - H.index),
      partialIndex G (ZMod p) X ((d - 1) * (Nat.card G - H.index) + 2) s ≠ ⊥ := by
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  obtain ⟨s, hs, h⟩ := exists_partialIndex_ne_bot_of_volovikovIndex_le
    (volovikovIndex_cosetConfiguration_le hexp hH hV)
    (fun q hq ↦ subsingleton_cohomology_cosetConfiguration (ZMod p) H hd hV hq) le_rfl
  exact ⟨s, hs, fun h' ↦ h (eq_bot_iff.2 ((partialIndex_anti f _ s).trans h'.le))⟩

/-- **Nonexistence of equivariant maps.** Let `G` be a finite elementary abelian `p`-group,
`H ≠ 1` a subgroup and `V` a real vector space of dimension `d ≥ 2`. If `X` is a path connected
`G`-space such that the representations of `G` on `H^i(X; 𝔽_p)` are filtered induced for
`1 ≤ i ≤ (d - 1) (|G| - |G/H|)`, there is no `G`-map from `X` to the space of the families `G → V`
that are injective on the left cosets of `H`. -/
theorem isEmpty_equivariantMap_cosetConfiguration (hd : 2 ≤ d) (hV : Module.finrank ℝ V = d)
    {X : Type} [TopologicalSpace X] [PathConnectedSpace X] [MulAction G X]
    [ContinuousConstSMul G X]
    (hX : ∀ i, 1 ≤ i → i ≤ (d - 1) * (Nat.card G - H.index) →
      IsFilteredInduced (cohomologyRepresentation G (ZMod p) X i)) :
    IsEmpty (EquivariantMap G X (cosetConfiguration V H)) := by
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have : ContinuousSMul G X := ⟨continuous_prod_of_discrete_left.2 continuous_const_smul⟩
  refine ⟨fun f ↦ ?_⟩
  obtain ⟨s, -, hs⟩ := exists_partialIndex_ne_bot hexp hH hd hV f
  exact hs (ElementaryLocalization.partialIndex_eq_bot hexp hX le_rfl s)

omit hexp hH in
/-- A group with `p ^ k` elements, `k ≥ 1`, has a subgroup of order `p`, so of index `p ^ (k - 1)`.
-/
theorem exists_subgroup_index_eq {k : ℕ} (hG : Nat.card G = p ^ k) (hk : 0 < k) :
    ∃ H : Subgroup G, H ≠ ⊥ ∧ H.index = p ^ (k - 1) := by
  have hp : p.Prime := Fact.out
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' p (hG ▸ dvd_pow_self p hk.ne' : p ∣ Nat.card G)
  have h₁ : Nat.card (Subgroup.zpowers g) = p := (Nat.card_zpowers g).trans hg
  refine ⟨Subgroup.zpowers g, fun h ↦ ?_, ?_⟩
  · rw [h, Subgroup.card_bot] at h₁
    exact hp.one_lt.ne h₁
  · have h₂ := (Subgroup.zpowers g).card_mul_index
    rw [h₁, hG, ← Nat.sub_add_cancel hk, pow_succ'] at h₂
    exact Nat.eq_of_mul_eq_mul_left hp.pos h₂

end ConfigurationCoincidences

end TopComb
