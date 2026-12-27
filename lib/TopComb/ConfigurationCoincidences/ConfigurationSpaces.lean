module

public import TopComb.ConfigurationCoincidences.Coincidence
public import TopComb.ConfigurationIndex.Estimate

/-!
# The partial index of the configuration space is not zero

Let `G` be an elementary abelian group with `p ^ k` elements, `k ≥ 1`, and let `V` be a real vector
space of dimension `d ≥ 2`. The group acts on the configuration space `F(V, G)` of the injective
families `G → V` by `(g x)(a) = x(g⁻¹ a)`. Let `N = (d - 1) (p ^ k - p ^ (k - 1))`.

* `exists_partialIndex_injTuple_ne_bot`: the partial Fadell–Husseini index `Index^{N + 2}(F(V, G))`
  is not zero, and the partial indices on the pages up to `N + 1` are zero
  (`exists_partialIndex_injTuple_ne_bot_iff`);
* `volovikovIndex_injTuple_le`: `H^s(BG; 𝔽_p) → H^s(F(V, G)_G; 𝔽_p)` is not injective for some
  `s ≤ d (p ^ k - p ^ (k - 1))`;
* `exists_coincidence_injTuple`: for every continuous map `f : F(V, G) → W` to a real vector space
  of dimension less than `d` there are a configuration `x` and `g ≠ 1` with `f x = f (g x)`. The map
  `x ↦ x(1)` shows that this does not hold for `W = V`
  (`exists_continuous_no_coincidence_iff`).

The configuration space is contained in the space of the families that are injective on the cosets
of a subgroup of order `p`, to which the results of
`TopComb.ConfigurationCoincidences.CosetIndex` apply.

References: P. V. M. Blagojević, W. Lück, G. M. Ziegler, *Equivariant topology of configuration
spaces*, J. Topology 8 (2015), 414–456, arXiv:1207.2852, Section 7, first statement of the first
theorem.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti TopComb.ConfigurationCohomology TopComb.JoinBorel TopComb.Volovikov
open scoped TopComb.ConfigurationIndex

namespace TopComb.ConfigurationCoincidences

/-- The inclusion of the configuration space of the injective families `G → V` in the space of the
families that are injective on the left cosets of `H`, as a `G`-map. -/
def cosetInclusion (V : Type) [TopologicalSpace V] {G : Type} [Group G] (H : Subgroup G) :
    EquivariantMap G (InjTuple V G) (cosetConfiguration V H) where
  toFun := blockInclusion (QuotientGroup.leftRel H)
  continuous_toFun := (blockInclusion (QuotientGroup.leftRel H)).continuous
  map_smul' _ _ := rfl

variable {p k d : ℕ} [Fact p.Prime] {G : Type} [CommGroup G] [Finite G] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] (hexp : ∀ g : G, g ^ p = 1) (hG : Nat.card G = p ^ k)
  (hk : 0 < k)
include hexp hG hk

/-- **The partial index of the configuration space is not zero.** Let `G` be an elementary abelian
group with `p ^ k` elements, `k ≥ 1`, and `V` a real vector space of dimension `d ≥ 2`. The partial
Fadell–Husseini index `Index^{N + 2}(F(V, G); 𝔽_p)`, `N = (d - 1) (p ^ k - p ^ (k - 1))`, the kernel
of `H^*(BG; 𝔽_p) → E_{N + 2}^{*,0}`, has a nonzero element in some degree
`s ≤ d (p ^ k - p ^ (k - 1))`. This is the first statement of the first theorem in Section 7 of
P. V. M. Blagojević, W. Lück and G. M. Ziegler, *Equivariant topology of configuration spaces*,
arXiv:1207.2852. -/
theorem exists_partialIndex_injTuple_ne_bot [TopologicalSpace G] [DiscreteTopology G] (hd : 2 ≤ d)
    (hV : Module.finrank ℝ V = d) :
    ∃ s ≤ d * (p ^ k - p ^ (k - 1)),
      partialIndex G (ZMod p) (InjTuple V G) ((d - 1) * (p ^ k - p ^ (k - 1)) + 2) s ≠ ⊥ := by
  obtain ⟨H, hH, hH'⟩ := exists_subgroup_index_eq hG hk
  have h := exists_partialIndex_ne_bot hexp hH hd hV (cosetInclusion V H)
  rwa [hH', hG] at h

/-- **The first page with a nonzero partial index.** Let `G` be an elementary abelian group with
`p ^ k` elements, `k ≥ 1`, and `V` a real vector space of dimension `d ≥ 2`. The partial index
`Index^r(F(V, G); 𝔽_p)` is not zero if and only if `r ≥ (d - 1) (p ^ k - p ^ (k - 1)) + 2`. -/
theorem exists_partialIndex_injTuple_ne_bot_iff [TopologicalSpace G] [DiscreteTopology G]
    (hd : 2 ≤ d) (hV : Module.finrank ℝ V = d) (r : ℕ) :
    (∃ s, partialIndex G (ZMod p) (InjTuple V G) r s ≠ ⊥) ↔
      (d - 1) * (p ^ k - p ^ (k - 1)) + 2 ≤ r := by
  constructor
  · rintro ⟨s, hs⟩
    by_contra! hr
    exact hs (ConfigurationIndex.partialIndex_injTuple_eq_bot hexp hG hd hV (by omega) s)
  · intro hr
    obtain ⟨s, -, hs⟩ := exists_partialIndex_injTuple_ne_bot hexp hG hk hd hV
    exact ⟨s, fun h ↦ hs (eq_bot_iff.2 ((partialIndex_mono hr s).trans h.le))⟩

/-- **Upper bound for the index of the configuration space.** For an elementary abelian group `G`
with `p ^ k` elements, `k ≥ 1`, and a real vector space `V` of dimension `d` the map
`H^s(BG; 𝔽_p) → H^s(F(V, G)_G; 𝔽_p)` is not injective for some `s ≤ d (p ^ k - p ^ (k - 1))`. -/
theorem volovikovIndex_injTuple_le [FiniteDimensional ℝ V] (hV : Module.finrank ℝ V = d) :
    volovikovIndex p G (InjTuple V G) ≤ ((d * (p ^ k - p ^ (k - 1)) : ℕ) : ℕ∞) := by
  obtain ⟨H, hH, hH'⟩ := exists_subgroup_index_eq hG hk
  have h := (volovikovIndex_anti (p := p) (cosetInclusion V H)).trans
    (volovikovIndex_cosetConfiguration_le hexp hH hV)
  rwa [hH', hG] at h

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- **Coincidences for maps of configuration spaces.** Let `G` be an elementary abelian group with
`p ^ k` elements, `k ≥ 1`, and let `V`, `W` be real vector spaces with `dim V ≥ 2` and
`dim W < dim V`. For every continuous map `f : F(V, G) → W` there are a configuration `x` and an
element `g ≠ 1` of `G` with `f x = f (g x)`. -/
theorem exists_coincidence_injTuple (hV : 2 ≤ Module.finrank ℝ V)
    (hW : Module.finrank ℝ W < Module.finrank ℝ V) {f : InjTuple V G → W} (hf : Continuous f) :
    ∃ x : InjTuple V G, ∃ g : G, g ≠ 1 ∧ f x = f (g • x) := by
  have := ConfigurationIndex.pathConnectedSpace_injTuple hV rfl G
  refine exists_coincidence hexp hG hk rfl (fun i hi hi' ↦ ?_) hf
  refine ConfigurationIndex.isFilteredInduced_cohomologyRepresentation (ZMod p)
    (IsPGroup.of_card hG) hG hV rfl hi (hi'.trans_lt (Nat.mul_lt_mul_of_pos_right (by omega) ?_))
  exact Nat.sub_pos_of_lt (Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt (by omega))

/-- **Maps of the configuration space without coincidences on the orbits.** For an elementary
abelian group `G` with `p ^ k` elements, `k ≥ 1`, and real vector spaces `V`, `W` with `dim V ≥ 2`
there is a continuous map `f : F(V, G) → W` with `f x ≠ f (g x)` for all `x` and all `g ≠ 1` if and
only if `dim V ≤ dim W`. -/
theorem exists_continuous_no_coincidence_iff (hV : 2 ≤ Module.finrank ℝ V) :
    (∃ f : InjTuple V G → W, Continuous f ∧ ∀ x, ∀ g : G, g ≠ 1 → f x ≠ f (g • x)) ↔
      Module.finrank ℝ V ≤ Module.finrank ℝ W := by
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  constructor
  · rintro ⟨f, hf, h⟩
    by_contra! hW
    obtain ⟨x, g, hg, he⟩ := exists_coincidence_injTuple hexp hG hk hV hW hf
    exact h x g hg he
  · intro hW
    obtain ⟨l, hl⟩ := (finrank_le_iff_exists_linearMap (R := ℝ) (M := V) (M' := W)).1 hW
    refine ⟨fun x ↦ l (x.1 1), (LinearMap.continuous_of_finiteDimensional l).comp
      ((continuous_apply 1).comp continuous_subtype_val), fun x g hg he ↦ hg ?_⟩
    have h : (1 : G) = g⁻¹ * 1 := x.2 (hl he)
    rwa [mul_one, eq_comm, inv_eq_one] at h

end TopComb.ConfigurationCoincidences
