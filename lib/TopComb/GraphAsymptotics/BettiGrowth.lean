module

public import TopComb.GraphAsymptotics.Betti
public import TopComb.GraphAsymptotics.IteratedConeEstimate

/-!
# The leading term of the Betti numbers of the ordered configuration spaces of a graph

Let `Γ` be a connected finite graph that is not a circle. For a set `S` of vertices of degree at
least three, let `Γ_S` be the graph that arises from `Γ` if each vertex in `S` is replaced by one
leaf for each end of an edge. Let `E^S` and `Λ^S` be the numbers of components of `Γ_S` with and
without a vertex of degree at least three, and let `Λ^i` be the maximum of `Λ^S` for the sets `S` of
`i` vertices. If `Λ^i > 0`, then the `i`-th Betti number of the space `F_k(Γ)` of `k` ordered points
on `Γ` is determined up to `o(k ^ (Λ^i - 1) * k!)` by the graphs `Γ_S`.

The proof uses the dimensions of the homology of the iterated cone. The case that `i` is the number
of all vertices of degree at least three is also proved in `TopComb.GraphAsymptotics.TopDegree`, by
the expansion of vertices.

## Main results

* `TopComb.Multigraph.isLittleO_bettiConf_sub_mapWordCount`: the Betti numbers in terms of the
  numbers `mapWordCount E^S Λ^S k`.
* `TopComb.Multigraph.isLittleO_bettiConf_sub_sum_explode`: **the Betti numbers in terms of the
  graphs `Γ_S`.**
* `TopComb.Multigraph.isEquivalent_bettiConf`: **the leading term of the Betti numbers in all
  degrees.**

## References

* L. Hainaut, B. Knudsen, N. Wawrykow, *Representation asymptotics in the homology of pure graph
  braid groups*, arXiv:2510.00201, Theorems 1.1 and 1.2.
-/

@[expose] public section

open TopComb.GraphAsymptotics Asymptotics Filter
open scoped Nat

universe u

namespace TopComb.Multigraph

variable {V E : Type u} (F : Type u) [Field F]

/-- **The growth of the Betti numbers in terms of the numbers `mapWordCount E^S Λ^S k`.** Let `Γ` be
a connected finite graph that is not a circle, and let `Λ^i > 0`. Then the `i`-th Betti number of
`F_k(Γ)` is, up to `o(k ^ (Λ^i - 1) * k!)`, the sum over the sets `S` of `i` vertices of degree at
least three of `∏_{w ∈ S} (d(w) - 2)` times the number `mapWordCount E^S Λ^S k`, which is the number
of components of `F_k(Γ_S)`. See Theorem 1.1 of arXiv:2510.00201. -/
theorem isLittleO_bettiConf_sub_mapWordCount [Fintype V] [Finite E] (Γ : Multigraph V E)
    [ConnectedSpace Γ.Realization] [Nonempty E] (hc : ∃ v, Γ.degree v ≠ 2) (i : ℕ)
    (hi : 0 < Γ.maxInessential i) :
    (fun k => (bettiConf F Γ i k : ℝ) - ∑ S ∈ Γ.essentialSets i,
      (∏ w ∈ S, ((Γ.degree w : ℝ) - 2)) * mapWordCount (Γ.numEssential S) (Γ.numInessential S) k)
        =o[atTop] growthScale (Γ.maxInessential i - 1) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi'
  · simp only [bettiConf_zero_eq_sum_essentialSets F hc, sub_self]
    exact isLittleO_zero _ _
  have hw : ∃ w, 3 ≤ Γ.degree w := by
    by_contra! h
    have h1 : Γ.essentialSets i = ∅ := essentialSets_eq_empty (by
      rwa [Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun v hv =>
        (h v).not_ge (mem_essentialVertices.1 hv))])
    rw [maxInessential, h1, Finset.sup_empty] at hi
    exact hi.false
  obtain ⟨V', E', _, _, Γ', g, hg, f, -⟩ := Γ.exists_isSmoothing hw
  have := f.surjective.connectedSpace f.continuous
  let := Fintype.ofFinite V'
  let := Fintype.ofFinite E'
  obtain ⟨w, hw⟩ := hw
  obtain ⟨w', rfl⟩ : w ∈ Set.range g := hg.range_eq ▸ (show Γ.degree w ≠ 2 by omega)
  rw [hg.degree_eq] at hw
  have : Nonempty E' := nonempty_edges_of_degree (by omega : 0 < Γ'.degree w')
  rw [hg.maxInessential_eq] at hi
  obtain ⟨l, hl, hl', h⟩ :=
    exists_isLittleO_letterDim_iteratedCone_sub Γ' F (I := ℕ) ⟨w', hw⟩ hg.degree_ne_two hi
  exact hg.isLittleO_bettiConf_sub_mapWordCount F f
    (isLittleO_bettiConf_sub_mapWordCount_of_letterDim F (fun v => Γ'.degree_ne_zero v) hi hl hl' h)

/-- **The Betti numbers in terms of exploded graphs**, Theorem 1.1 of arXiv:2510.00201 for the
dimensions. Let `Γ` be a connected finite graph that is not a circle, and let `Λ^i > 0`. Then the
`i`-th Betti number of `F_k(Γ)` is, up to `o(k ^ (Λ^i - 1) * k!)`, the sum over the sets `S` of `i`
vertices of degree at least three of `∏_{w ∈ S} (d(w) - 2)` times the `0`-th Betti number of
`F_k(Γ_S)`. -/
theorem isLittleO_bettiConf_sub_sum_explode [Fintype V] [Finite E] (Γ : Multigraph V E)
    [ConnectedSpace Γ.Realization] [Nonempty E] (hc : ∃ v, Γ.degree v ≠ 2) (i : ℕ)
    (hi : 0 < Γ.maxInessential i) :
    (fun k => (bettiConf F Γ i k : ℝ) - ∑ S ∈ Γ.essentialSets i,
      (∏ w ∈ S, ((Γ.degree w : ℝ) - 2)) * bettiConf F (Γ.explode S) 0 k) =o[atTop] fun k =>
        (k : ℝ) ^ (Γ.maxInessential i - 1) * k ! :=
  isLittleO_bettiConf_sub_sum_explode_of_mapWordCount F
    (isLittleO_bettiConf_sub_mapWordCount F Γ hc i hi) hc

/-- **The leading term of the Betti numbers in all degrees**, Theorem 1.2 of arXiv:2510.00201. Let
`Γ` be a connected finite graph that is not a circle, and let `Λ^i > 0`. Then the `i`-th Betti
number of `F_k(Γ)` is asymptotically equivalent to
`(∑_S e ^ (E^S) / (Λ^i - 1)! * ∏_{w ∈ S} (d(w) - 2)) * k ^ (Λ^i - 1) * k!`, where the sum is over
the sets `S` of `i` vertices of degree at least three with `Λ^S = Λ^i`. For the number `i` of all
vertices of degree at least three, this is `isEquivalent_bettiConf_sum_essentialSets`. -/
theorem isEquivalent_bettiConf [Fintype V] [Finite E] (Γ : Multigraph V E)
    [ConnectedSpace Γ.Realization] [Nonempty E] (hc : ∃ v, Γ.degree v ≠ 2) (i : ℕ)
    (hi : 0 < Γ.maxInessential i) :
    (fun k => (bettiConf F Γ i k : ℝ)) ~[atTop] fun k =>
      (∑ S ∈ (Γ.essentialSets i).filter fun S : Finset V =>
          Γ.numInessential S = Γ.maxInessential i,
        Real.exp (Γ.numEssential S) / (Γ.maxInessential i - 1).factorial *
          ∏ w ∈ S, ((Γ.degree w : ℝ) - 2)) *
        ((k : ℝ) ^ (Γ.maxInessential i - 1) * k.factorial) :=
  isEquivalent_bettiConf_of_mapWordCount F (isLittleO_bettiConf_sub_mapWordCount F Γ hc i hi) hi

end TopComb.Multigraph
