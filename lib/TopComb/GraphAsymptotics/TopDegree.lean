module

public import TopComb.GraphAsymptotics.PatternBetti
public import TopComb.GraphBraid.ExplodeCount
public import TopComb.GraphBraid.LabelledConfigurations
public import TopComb.GraphConfiguration.IntervalCircle

/-!
# The top Betti number of the ordered configuration spaces of a graph

Let `Γ` be a connected finite graph with a vertex of degree at least three, `W` the set of all
vertices of degree at least three, and `N` the number of these vertices. The homology of the space
`F_k(Γ)` of `k` ordered points on `Γ` vanishes above the degree `N`. The leading term of the
Betti number in the degree `N` for `k → ∞` is `∏_{w ∈ W} (d(w) - 2) / (Λ - 1)! * k ^ (Λ - 1) * k!`.
Here `d(w)` is the degree of `w`, and `Λ = Λ^W` is the number of components of the graph that arises
from `Γ` if each vertex in `W` is replaced by one leaf for each end of an edge.

The proof is by induction on the sets of vertices at which the ends of edges are used, with the
exact sequence of a vertex expansion in each step. The cokernels in these sequences are bounded by
Betti numbers for two ends of different edges at one vertex.

## Main definitions

* `TopComb.Multigraph.bettiConf F Γ i k`: the `i`-th Betti number of `F_k(Γ)` over the field `F`.

## Main results

* `TopComb.Multigraph.patternBetti_endsAt`: the Betti numbers of the posets of patterns if the ends
  at the vertices of a set `R` are used, up to `O(k ^ (m - 2) * k!)`.
* `TopComb.Multigraph.isEquivalent_bettiConf_card_essentialVertices`: **the leading term of the
  Betti number in the degree `N`.**
* `TopComb.Multigraph.isEquivalent_bettiConf_sum_essentialSets`: the same with a sum over the sets
  of `N` vertices of degree at least three, as in Theorem 1.2 of arXiv:2510.00201.
* `TopComb.Multigraph.isBigO_bettiConf_of_lt`: the Betti numbers in the degrees below `N` lie in
  `O(k ^ (Λ - 2) * k!)`.

## References

* L. Hainaut, B. Knudsen, N. Wawrykow, *Representation asymptotics in the homology of pure graph
  braid groups*, arXiv:2510.00201.
-/

@[expose] public section

noncomputable section

open Set Module Filter Asymptotics TopComb.GraphAsymptotics
open TopComb.InverseBundle
open scoped Nat

universe u

namespace TopComb.Multigraph

variable {V E : Type u}

/-! ### The induction over the vertices -/

section Pattern

variable [Fintype V] [Fintype E] {F : Type u} [Field F] {Γ : Multigraph V E}

/-- **The Betti numbers if the ends at the vertices of a set `R` are used.** All vertices of `R`
have degree at least three, and `m` is the number of edges. The Betti numbers vanish above the
degree `|R|`, they lie in `O(k ^ (m - 2) * k!)` below the degree `|R|`, and in the degree `|R|` the
Betti number agrees up to `O(k ^ (m - 2) * k!)` with the product of the operators
`f ↦ (k ↦ (d(w) - 1) * k * f (k - 1) - f k)` for `w ∈ R`, applied to the number of `m`-tuples of
words. -/
theorem patternBetti_endsAt [Nonempty E] (R : Finset V) (hR : ∀ w ∈ R, 3 ≤ Γ.degree w) :
    (∀ j, R.card < j → ∀ k, patternBetti F Γ (Γ.endsAt R) j k = 0) ∧
      (∀ j < R.card, (fun k => (patternBetti F Γ (Γ.endsAt R) j k : ℝ)) =O[atTop]
        growthScale (Fintype.card E - 2)) ∧
      ((fun k => (patternBetti F Γ (Γ.endsAt R) R.card k : ℝ)) -
        shiftFactors (fun w => (Γ.degree w : ℝ) - 1) R
          fun k => (wordTupleCount (Fintype.card E) k : ℝ)) =O[atTop]
        growthScale (Fintype.card E - 2) := by
  classical
  induction R using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty, endsAt_empty]
    refine ⟨fun j hj k => ?_, fun j hj => absurd hj (Nat.not_lt_zero j), ?_⟩
    · rw [patternBetti_empty, ite_eq_right (Finset.card_empty ▸ hj).ne']
    · simp only [patternBetti_empty, Finset.card_empty, ite_true, shiftFactors_empty, sub_self]
      exact isBigO_zero _ _
  | insert w R hw ih =>
    obtain ⟨h1, h2, h3⟩ := ih fun v hv => hR v (Finset.mem_insert_of_mem hv)
    have hd := hR w (Finset.mem_insert_self w R)
    obtain ⟨a, b, hab, ha, hb⟩ := exists_ends_ne hd
    have hne : (Γ.endsAt {w}).Nonempty := ⟨a, ha⟩
    obtain ⟨c, h4, h5, h6, h7⟩ := exists_corank (F := F) (isFreeAt_endsAt (Γ := Γ) hw)
      (H := Γ.endsAt {w}) (fun _ h => h) hne
    -- The cokernels are bounded by the Betti numbers for two ends at the vertex `w`.
    have hc : ∀ i, (fun k => (c i k : ℝ)) =O[atTop] growthScale (Fintype.card E - 2) := fun i =>
      isBigO_natCast_of_le (h7 {a, b} (by rintro _ (rfl | rfl); exacts [ha, hb])
        ⟨a, Or.inl rfl⟩ i) (isBigO_patternBetti_pair_union hab ha hb R hw i)
    rw [card_endsAt_singleton] at h5
    rw [Finset.coe_insert, endsAt_insert, Finset.card_insert_of_notMem hw]
    refine ⟨fun j hj k => ?_, fun j hj => ?_, ?_⟩
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      have h8 := h5 i k
      have h9 := h6 i k
      have h10 := h6 (i + 1) k
      rw [h1 i (by omega), h1 i (by omega)] at h8 h9
      rw [h1 (i + 1) (by omega), h1 (i + 1) (by omega)] at h10
      simp only [mul_zero, add_zero] at h8 h9 h10
      omega
    · cases j with
      | zero => simpa only [h4] using hc 0
      | succ i =>
        have hi := h2 i (by omega)
        refine isBigO_natCast_of_le (fun k => (Nat.le_add_right _ _).trans (h5 i k).le) ?_
        simp only [Nat.cast_add, Nat.cast_mul (Γ.degree w - 1)]
        refine ((hc _).add (hc _)).add (IsBigO.const_mul_left ?_ _)
        rw [← pointShift_natCast]
        exact isBigO_pointShift hi
    · convert isBigO_sub_shiftFactors_insert (fun w => (Γ.degree w : ℝ) - 1) R hw h3
        ((hc (R.card + 1)).add (hc R.card)) using 2
      ext k
      have h8 := congrArg (Nat.cast (R := ℝ)) (h5 R.card k)
      push_cast [Nat.cast_sub (show 1 ≤ Γ.degree w by omega)] at h8
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, pointShift_apply, smul_eq_mul]
      linear_combination h8

end Pattern

/-! ### Betti numbers of configuration spaces -/

section Betti

variable (F : Type u) [Field F]

/-- The `i`-th Betti number over the field `F` of the space of `k` ordered points on the graph `Γ`,
for singular homology. -/
def bettiConf (Γ : Multigraph V E) (i k : ℕ) : ℕ :=
  finrank F (((AlgebraicTopology.singularHomologyFunctor.{u} (ModuleCat.{u} F) i).obj
    (ModuleCat.of F F)).obj (TopCat.of (OrderedConfiguration Γ.Realization k)))

/-- The Betti numbers agree for graphs with homeomorphic realizations. -/
theorem bettiConf_congr {V' E' : Type u} {Γ : Multigraph V E} {Γ' : Multigraph V' E'}
    (f : Γ.Realization ≃ₜ Γ'.Realization) (i k : ℕ) : bettiConf F Γ i k = bettiConf F Γ' i k :=
  (((AlgebraicTopology.singularHomologyFunctor.{u} (ModuleCat.{u} F) i).obj
    (ModuleCat.of F F)).mapIso
      (TopCat.isoOfHomeo (configurationCongr f k))).toLinearEquiv.finrank_eq

variable {F} {Γ : Multigraph V E}

/-- The Betti numbers of the configuration spaces are the Betti numbers of the posets of patterns
without states at the leaves. -/
theorem bettiConf_eq [Fintype V] [Fintype E] (hΓ : ∀ v, Γ.degree v ≠ 0) (i k : ℕ) :
    bettiConf F Γ i k = patternBetti F Γ Γ.nonleafEnds i k :=
  (orderedHomologyEquiv hΓ F i k).finrank_eq

/-- Without vertices of degree two, the ends that do not lie at a leaf are the ends at the vertices
of degree at least three. -/
theorem nonleafEnds_eq [Fintype V] (h0 : ∀ v, Γ.degree v ≠ 0) (h2 : ∀ v, Γ.degree v ≠ 2) :
    Γ.nonleafEnds = Γ.endsAt Γ.essentialVertices := by
  ext h
  have h3 := h0 (Γ.ends h.1 h.2)
  have h4 := h2 (Γ.ends h.1 h.2)
  simp only [nonleafEnds, endsAt, mem_ofPred_eq, Finset.mem_coe, mem_essentialVertices]
  omega

variable (F)

/-- The Betti numbers for a graph without vertices of degree two. -/
theorem bettiConf_of_degree_ne_two [Fintype V] [Fintype E] [ConnectedSpace Γ.Realization]
    (hw : ∃ w, 3 ≤ Γ.degree w) (h2 : ∀ v, Γ.degree v ≠ 2) :
    (∀ j < Γ.essentialVertices.card, (fun k => (bettiConf F Γ j k : ℝ)) =O[atTop]
        growthScale (Fintype.card E - 2)) ∧
      (fun k => (bettiConf F Γ Γ.essentialVertices.card k : ℝ)) ~[atTop] fun k =>
        (∏ w ∈ Γ.essentialVertices, ((Γ.degree w : ℝ) - 2)) / (Fintype.card E - 1)! *
          growthScale (Fintype.card E - 1) k := by
  obtain ⟨w, hw⟩ := hw
  have : Nonempty E := nonempty_edges_of_degree (by omega : 0 < Γ.degree w)
  have h0 := fun v => Γ.degree_ne_zero v
  have hE : 2 ≤ Fintype.card E := Nat.card_eq_fintype_card (α := E) ▸ two_le_card_edges hw
  obtain ⟨-, h3, h4⟩ := patternBetti_endsAt (F := F) Γ.essentialVertices
    fun _ => mem_essentialVertices.1
  simp only [bettiConf_eq h0, nonleafEnds_eq h0 h2]
  refine ⟨h3, (isEquivalent_of_isBigO_sub_shiftFactors _ _ (fun w hw h => ?_) hE h4).congr_right
    (Eventually.of_forall fun k => ?_)⟩
  · have h5 : (3 : ℝ) ≤ Γ.degree w := by exact_mod_cast mem_essentialVertices.1 hw
    linarith
  · simp only [sub_sub]
    norm_num

variable [Fintype V] [Finite E] (Γ) [ConnectedSpace Γ.Realization]

/-- The graph that arises if every vertex of degree at least three is replaced by leaves has at
least two components. -/
theorem two_le_numInessential_essentialVertices (hw : ∃ w, 3 ≤ Γ.degree w) :
    2 ≤ Γ.numInessential Γ.essentialVertices := by
  obtain ⟨V', E', _, _, Γ', g, hg, f, -⟩ := Γ.exists_isSmoothing hw
  obtain ⟨w, hw⟩ := hw
  have := f.surjective.connectedSpace f.continuous
  obtain ⟨w', rfl⟩ : w ∈ range g := hg.range_eq ▸ (show Γ.degree w ≠ 2 by omega)
  rw [hg.degree_eq] at hw
  have : Nonempty E' := nonempty_edges_of_degree (by omega : 0 < Γ'.degree w')
  rw [coe_essentialVertices, hg.numInessential_setOf_degree]
  exact two_le_card_edges hw

/-- The number `Λ^N` is positive if `N ≥ 1` is the number of vertices of degree at least three. -/
theorem maxInessential_card_pos (hw : ∃ w, 3 ≤ Γ.degree w) :
    0 < Γ.maxInessential Γ.essentialVertices.card := by
  rw [maxInessential_card]
  exact zero_lt_two.trans_le (Γ.two_le_numInessential_essentialVertices hw)

/-- The Betti numbers for a graph that may have vertices of degree two. -/
theorem bettiConf_asymptotics (hw : ∃ w, 3 ≤ Γ.degree w) :
    (∀ j < Γ.essentialVertices.card, (fun k => (bettiConf F Γ j k : ℝ)) =O[atTop]
        growthScale (Γ.numInessential Γ.essentialVertices - 2)) ∧
      (fun k => (bettiConf F Γ Γ.essentialVertices.card k : ℝ)) ~[atTop] fun k =>
        (∏ w ∈ Γ.essentialVertices, ((Γ.degree w : ℝ) - 2)) /
          (Γ.numInessential Γ.essentialVertices - 1)! *
          growthScale (Γ.numInessential Γ.essentialVertices - 1) k := by
  obtain ⟨V', E', _, _, Γ', g, hg, f, -⟩ := Γ.exists_isSmoothing hw
  obtain ⟨w, hw⟩ := hw
  have := f.surjective.connectedSpace f.continuous
  let := Fintype.ofFinite V'
  let := Fintype.ofFinite E'
  obtain ⟨w', rfl⟩ : w ∈ range g := hg.range_eq ▸ (show Γ.degree w ≠ 2 by omega)
  rw [hg.degree_eq] at hw
  have : Nonempty E' := nonempty_edges_of_degree (by omega : 0 < Γ'.degree w')
  have h1 := bettiConf_of_degree_ne_two F ⟨w', hw⟩ hg.degree_ne_two
  rw [coe_essentialVertices, hg.numInessential_setOf_degree, Nat.card_eq_fintype_card,
    hg.card_essentialVertices_eq, hg.essentialVertices_eq, Finset.prod_map]
  simpa only [bettiConf_congr F f, hg.degree_eq] using h1

/-- **The leading term of the top Betti number of the ordered configuration spaces of a graph.** Let
`Γ` be a connected finite graph with a vertex of degree at least three, let `W` be the set of these
vertices, and let `Λ` be the number of components of the graph that arises if each vertex in `W` is
replaced by one leaf for each end of an edge. Then the Betti number of the space of `k` ordered
points in the degree `|W|`, over every field, is asymptotic to
`∏_{w ∈ W} (d(w) - 2) / (Λ - 1)! * (k ^ (Λ - 1) * k!)`. This is Theorem 1.2 of arXiv:2510.00201 for
`i = |W|`. Loops, multiple edges, leaves and vertices of degree two are allowed. -/
theorem isEquivalent_bettiConf_card_essentialVertices (hw : ∃ w, 3 ≤ Γ.degree w) :
    (fun k => (bettiConf F Γ Γ.essentialVertices.card k : ℝ)) ~[atTop] fun k =>
      (∏ w ∈ Γ.essentialVertices, ((Γ.degree w : ℝ) - 2)) /
          (Γ.numInessential Γ.essentialVertices - 1)! *
        ((k : ℝ) ^ (Γ.numInessential Γ.essentialVertices - 1) * k !) :=
  (bettiConf_asymptotics F Γ hw).2

/-- **The leading term of the top Betti number, with a sum over sets of vertices.** This is the
formula of Theorem 1.2 of arXiv:2510.00201 for `i = N`, the number of vertices of degree at least
three: the sum is over the sets `S` of `i` such vertices with `Λ^S = Λ^i`. The set of all such
vertices is the only summand, and `E^S = 0`. The condition `Λ^i > 0` holds by
`TopComb.Multigraph.maxInessential_card_pos`. -/
theorem isEquivalent_bettiConf_sum_essentialSets (hw : ∃ w, 3 ≤ Γ.degree w) :
    (fun k => (bettiConf F Γ Γ.essentialVertices.card k : ℝ)) ~[atTop] fun k =>
      (∑ S ∈ (Γ.essentialSets Γ.essentialVertices.card).filter fun S : Finset V =>
          Γ.numInessential S = Γ.maxInessential Γ.essentialVertices.card,
        Real.exp (Γ.numEssential S) / (Γ.maxInessential Γ.essentialVertices.card - 1).factorial *
          ∏ w ∈ S, ((Γ.degree w : ℝ) - 2)) *
        ((k : ℝ) ^ (Γ.maxInessential Γ.essentialVertices.card - 1) * k.factorial) := by
  convert isEquivalent_bettiConf_card_essentialVertices F Γ hw using 3 with k
  · rw [essentialSets_card, maxInessential_card, Finset.filter_singleton, ite_eq_left rfl,
      Finset.sum_singleton, coe_essentialVertices, numEssential_setOf_degree, Nat.cast_zero,
      Real.exp_zero, one_div_mul_eq_div]
  · rw [maxInessential_card]

/-- The Betti numbers in the degrees below the number `N` of vertices of degree at least three lie
in `O(k ^ (Λ - 2) * k!)`, where `Λ` is as in
`TopComb.Multigraph.isEquivalent_bettiConf_card_essentialVertices`. -/
theorem isBigO_bettiConf_of_lt (hw : ∃ w, 3 ≤ Γ.degree w) {j : ℕ}
    (hj : j < Γ.essentialVertices.card) : (fun k => (bettiConf F Γ j k : ℝ)) =O[atTop] fun k =>
      (k : ℝ) ^ (Γ.numInessential Γ.essentialVertices - 2) * k ! :=
  (bettiConf_asymptotics F Γ hw).1 j hj

end Betti

end TopComb.Multigraph
