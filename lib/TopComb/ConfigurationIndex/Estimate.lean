module

public import TopComb.ConfigurationIndex.IndexIdeal
public import TopComb.ConfigurationIndex.TupleAction
public import TopComb.ElementaryAbelianIndex.Dold

/-!
# An estimate of the index of the configuration space of `p ^ k` points

Let `p` be a prime, `G` a finite elementary abelian `p`-group that acts transitively on a set `ι`
with `p ^ k` elements, and `V` a real vector space of dimension `d ≥ 2`. The main example is
`G = (ℤ/p)^k` with the translations of `ι = G`. With `N = (d - 1) (p ^ k - p ^ (k - 1))`:

* `injective_borelPull_injTuple`: `H^j(BG; 𝔽_p) → H^j(F(V, ι)_G; 𝔽_p)` is injective for `j ≤ N`;
* `indexIdeal_injTuple_le`: **the Fadell–Husseini index of `F(V, ι)` is contained in
  `H^{≥ N + 1}(BG; 𝔽_p)`**;
* `partialIndex_injTuple_eq_bot`, `partialIndexIdeal_injTuple_eq_bot`: the partial indices
  `Index^r(F(V, ι))` are zero for `r ≤ N + 1`;
* `indexIdeal_elementaryAbelian_le`: the statement for `(ℤ/p)^k` and the points of `ℝᵈ`;
* `isEmpty_equivariantMap_injTuple`: there is no `G`-map from `F(V, ι)` to a `G`-space whose index
  has an element `≠ 0` of degree at most `N`.

The proof applies the theorem on the differentials into the row zero of the Leray–Serre spectral
sequence (`TopComb.ElementaryAbelianIndex.Dold`) to the representations of
`TopComb.ConfigurationIndex.TupleAction`. The case `k = 0` is included, with `N = 0`.

References: P. V. M. Blagojević, W. Lück, G. M. Ziegler, *Equivariant topology of configuration
spaces*, J. Topology 8 (2015), 414–456, arXiv:1207.2852, Section 6.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti AlgebraicTopology TopComb.ConfigurationCohomology TopComb.JoinBorel

namespace TopComb.ConfigurationIndex

variable {p k d : ℕ} [Fact p.Prime] {G ι V : Type} [CommGroup G] [Finite G] [MulAction G ι]
  [Finite ι] [MulAction.IsPretransitive G ι] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The hypothesis of the theorem on the differentials for the configuration space, up to the
degree `(d - 1) (p ^ k - p ^ (k - 1)) - 1`. -/
theorem isFilteredInduced_injTuple (hexp : ∀ g : G, g ^ p = 1) (hι : Nat.card ι = p ^ k)
    (hd : 2 ≤ d) (hV : Module.finrank ℝ V = d) (q : ℕ) (hq : 1 ≤ q)
    (hq' : q ≤ (d - 1) * (p ^ k - p ^ (k - 1)) - 1) :
    IsFilteredInduced (cohomologyRepresentation G (ZMod p) (InjTuple V ι) q) :=
  isFilteredInduced_cohomologyRepresentation (ZMod p)
    (fun g => ⟨1, by rw [pow_one]; exact hexp g⟩) hι hd hV hq (by omega)

/-- **The index of the configuration space of `p ^ k` points in low degrees.** Let `G` be a finite
elementary abelian `p`-group that acts transitively on a set `ι` with `p ^ k` elements, and let `V`
be a real vector space of dimension `d ≥ 2`. Then `H^j(BG; 𝔽_p) → H^j(F(V, ι)_G; 𝔽_p)` is injective
for `j ≤ (d - 1) (p ^ k - p ^ (k - 1))`. -/
theorem injective_borelPull_injTuple (hexp : ∀ g : G, g ^ p = 1) (hι : Nat.card ι = p ^ k)
    (hd : 2 ≤ d) (hV : Module.finrank ℝ V = d) {j : ℕ}
    (hj : j ≤ (d - 1) * (p ^ k - p ^ (k - 1))) :
    Function.Injective (Volovikov.borelPull p G (InjTuple V ι) j) :=
  have := pathConnectedSpace_injTuple hd hV ι
  Volovikov.injective_borelPull_of_isFilteredInduced hexp
    (isFilteredInduced_injTuple hexp hι hd hV) (by omega)

/-- The lower bound `(d - 1) (p ^ k - p ^ (k - 1)) + 1` for Volovikov's index of the configuration
space of `p ^ k` points. -/
theorem le_volovikovIndex_injTuple (hexp : ∀ g : G, g ^ p = 1) (hι : Nat.card ι = p ^ k)
    (hd : 2 ≤ d) (hV : Module.finrank ℝ V = d) :
    (((d - 1) * (p ^ k - p ^ (k - 1)) + 1 : ℕ) : ℕ∞) ≤
      Volovikov.volovikovIndex p G (InjTuple V ι) :=
  Volovikov.le_volovikovIndex_iff.2 fun _ hj =>
    injective_borelPull_injTuple hexp hι hd hV (Nat.le_of_lt_succ hj)

/-- **Estimate of the Fadell–Husseini index** (P. V. M. Blagojević, W. Lück, G. M. Ziegler,
*Equivariant topology of configuration spaces*, J. Topology 8 (2015), Section 6). Let `G` be a
finite elementary abelian `p`-group that acts transitively on a set `ι` with `p ^ k` elements, for
instance `(ℤ/p)^k` by translations on itself, and let `V` be a real vector space of dimension
`d ≥ 2`. Then the index of the `G`-space `F(V, ι)` with coefficients `𝔽_p` is contained in
`H^{≥ N + 1}(BG; 𝔽_p)`, `N = (d - 1) (p ^ k - p ^ (k - 1))`. -/
theorem indexIdeal_injTuple_le (hexp : ∀ g : G, g ^ p = 1) (hι : Nat.card ι = p ^ k)
    (hd : 2 ≤ d) (hV : Module.finrank ℝ V = d) :
    indexIdeal (ZMod p) G (InjTuple V ι) ≤
      degreeIdeal (ZMod p) (TopCat.of (classifyingSpace G))
        ((d - 1) * (p ^ k - p ^ (k - 1)) + 1) :=
  indexIdeal_le_degreeIdeal_iff.2 fun _ hj =>
    injective_borelPull_injTuple hexp hι hd hV (Nat.le_of_lt_succ hj)

/-- **The partial indices of the configuration space** of `p ^ k` points are zero up to the page
`N + 1`, `N = (d - 1) (p ^ k - p ^ (k - 1))` (P. V. M. Blagojević, W. Lück, G. M. Ziegler,
*Equivariant topology of configuration spaces*, J. Topology 8 (2015), Section 6). -/
theorem partialIndex_injTuple_eq_bot [TopologicalSpace G] [DiscreteTopology G]
    (hexp : ∀ g : G, g ^ p = 1) (hι : Nat.card ι = p ^ k) (hd : 2 ≤ d)
    (hV : Module.finrank ℝ V = d) {r : ℕ} (hr : r ≤ (d - 1) * (p ^ k - p ^ (k - 1)) + 1) (s : ℕ) :
    partialIndex G (ZMod p) (InjTuple V ι) r s = ⊥ :=
  have := pathConnectedSpace_injTuple hd hV ι
  ElementaryLocalization.partialIndex_eq_bot hexp (isFilteredInduced_injTuple hexp hι hd hV)
    (by omega) s

/-- The partial indices of the configuration space of `p ^ k` points, as ideals, are zero up to the
page `(d - 1) (p ^ k - p ^ (k - 1)) + 1`. -/
theorem partialIndexIdeal_injTuple_eq_bot [TopologicalSpace G] [DiscreteTopology G]
    (hexp : ∀ g : G, g ^ p = 1) (hι : Nat.card ι = p ^ k) (hd : 2 ≤ d)
    (hV : Module.finrank ℝ V = d) {r : ℕ} (hr : r ≤ (d - 1) * (p ^ k - p ^ (k - 1)) + 1) :
    partialIndexIdeal (ZMod p) G (InjTuple V ι) r = ⊥ := by
  refine eq_bot_iff.2 fun x hx => (Submodule.mem_bot _).2 (DFinsupp.ext fun s => ?_)
  have h := mem_partialIndexIdeal_iff.1 hx s
  rwa [partialIndex_injTuple_eq_bot hexp hι hd hV hr, Submodule.mem_bot] at h

/-- **Missing equivariant maps.** Let `G` and `ι` be as in `indexIdeal_injTuple_le`, and let `Y` be a
`G`-space such that `H^j(BG; 𝔽_p) → H^j(Y_G; 𝔽_p)` is not injective for some
`j ≤ (d - 1) (p ^ k - p ^ (k - 1))`. Then there is no `G`-map `F(V, ι) → Y`. -/
theorem isEmpty_equivariantMap_injTuple (hexp : ∀ g : G, g ^ p = 1) (hι : Nat.card ι = p ^ k)
    (hd : 2 ≤ d) (hV : Module.finrank ℝ V = d) {Y : Type} [TopologicalSpace Y] [MulAction G Y]
    {j : ℕ} (hj : j ≤ (d - 1) * (p ^ k - p ^ (k - 1)))
    (hY : ¬ Function.Injective (Volovikov.borelPull p G Y j)) :
    IsEmpty (EquivariantMap G (InjTuple V ι) Y) := by
  refine ⟨fun f => ?_⟩
  have h := ((le_volovikovIndex_injTuple hexp hι hd hV).trans
    (Volovikov.volovikovIndex_anti (p := p) f)).trans (Volovikov.volovikovIndex_le hY)
  have := Nat.cast_le.1 h
  omega

/-! ### The group `(ℤ/p)^k` -/

theorem pow_eq_one_elementaryAbelian (g : Multiplicative (Fin k → ZMod p)) : g ^ p = 1 :=
  Multiplicative.toAdd.injective (funext fun i => by simp)

omit [Fact p.Prime] in
theorem card_elementaryAbelian : Nat.card (Multiplicative (Fin k → ZMod p)) = p ^ k := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_zmod, Nat.card_fin]

/-- **Estimate of the index of `F(ℝᵈ, p ^ k)` for the group `(ℤ/p)^k`** that acts by translations of
the index set `(ℤ/p)^k`, for `d ≥ 2`:
`Index(F(ℝᵈ, p ^ k); 𝔽_p) ⊆ H^{≥ (d - 1)(p ^ k - p ^ (k - 1)) + 1}(B(ℤ/p)^k; 𝔽_p)`. -/
theorem indexIdeal_elementaryAbelian_le (p k : ℕ) [Fact p.Prime] (hd : 2 ≤ d) :
    indexIdeal (ZMod p) (Multiplicative (Fin k → ZMod p))
        (InjTuple (EuclideanSpace ℝ (Fin d)) (Multiplicative (Fin k → ZMod p))) ≤
      degreeIdeal (ZMod p) (TopCat.of (classifyingSpace (Multiplicative (Fin k → ZMod p))))
        ((d - 1) * (p ^ k - p ^ (k - 1)) + 1) :=
  indexIdeal_injTuple_le pow_eq_one_elementaryAbelian card_elementaryAbelian hd (by simp)

end TopComb.ConfigurationIndex
