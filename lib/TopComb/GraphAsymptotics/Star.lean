module

public import TopComb.GraphAsymptotics.TopDegree
public import TopComb.GraphBraid.OneVertex
public import TauCeti.AlgebraicTopology.Singular.Reduced

/-!
# Betti numbers of ordered configuration spaces of stars

Let `Γ` be a connected finite graph with `m` edges and exactly one vertex `w` that is not a leaf, of
degree `d ≥ 3`. Loops at `w` are allowed. The first Betti number of the space `F_k(Γ)` of `k`
ordered points on `Γ` over a field is
`1 + (d - 1) * k * a(k - 1) - a(k)` with `a(k) = k! * binom(k + m - 1, m - 1)`. For the star with
three legs the values for `k = 2, 3, 4` are `1`, `13`, `121`.

The formula agrees with the exact sequence of Proposition 3.8 of arXiv:2510.00201 for the homology
of the configuration spaces of stars.

## Main results

* `TopComb.Multigraph.bettiConf_zero`: the space `F_k(Γ)` has the Betti number `1` in degree `0`,
  for every connected finite graph with a vertex of degree at least three.
* `TopComb.Multigraph.bettiConf_one_add`: **the first Betti number for a graph with one vertex of
  degree at least three and leaves.**
* `TopComb.Multigraph.bettiConf_starGraph_one_add`: the first Betti number for a star.
* `TopComb.Multigraph.bettiConf_starGraph_three`: the values for the star with three legs.

## References

* L. Hainaut, B. Knudsen, N. Wawrykow, *Representation asymptotics in the homology of pure graph
  braid groups*, arXiv:2510.00201, Section 3.
-/

@[expose] public section

noncomputable section

open Set Module TopComb.GraphAsymptotics
open TopComb.InverseBundle
open scoped Nat

universe u

namespace TopComb.Multigraph

variable {V E : Type u} (F : Type u) [Field F] (Γ : Multigraph V E)

/-- The space of ordered points on a connected finite graph with a vertex of degree at least three
has the Betti number `1` in degree `0`. -/
theorem bettiConf_zero [Finite V] [Finite E] [ConnectedSpace Γ.Realization]
    (hw : ∃ w, 3 ≤ Γ.degree w) (k : ℕ) : bettiConf F Γ 0 k = 1 := by
  have := pathConnectedSpace_orderedPoints (Γ := Γ) hw k
  have : PathConnectedSpace (TopCat.of (OrderedConfiguration Γ.Realization k)) := this
  exact ((CategoryTheory.asIso ((TopCat.of (OrderedConfiguration Γ.Realization
    k)).singularHomology₀ε (ModuleCat.of F F))).toLinearEquiv.finrank_eq).trans (finrank_self F)

variable {Γ} {w : V}

/-- **The first Betti number of the ordered configuration spaces of a graph with one vertex of
degree at least three and leaves.** The vertex `w` has the degree `d ≥ 3`, all other vertices are
leaves, and `m` is the number of edges; loops at `w` are allowed. With
`a(k) = k! * binom(k + m - 1, m - 1)` the first Betti number is `1 + (d - 1) * k * a(k - 1) - a(k)`,
over every field and for every `k`. For stars this is the count of dimensions in the exact sequence
of Proposition 3.8 of arXiv:2510.00201. -/
theorem bettiConf_one_add [Finite V] [Finite E] [ConnectedSpace Γ.Realization]
    (hw : 3 ≤ Γ.degree w) (h1 : ∀ v ≠ w, Γ.degree v = 1) (k : ℕ) :
    bettiConf F Γ 1 k + k ! * (k + Nat.card E - 1).choose (Nat.card E - 1) =
      1 + (Γ.degree w - 1) *
        (k * ((k - 1)! * (k - 1 + Nat.card E - 1).choose (Nat.card E - 1))) := by
  let := Fintype.ofFinite V
  let := Fintype.ofFinite E
  have : Nonempty E := nonempty_edges_of_degree (by omega : 0 < Γ.degree w)
  have h0 := fun v => Γ.degree_ne_zero v
  have h2 : Γ.nonleafEnds = ∅ ∪ Γ.endsAt {w} := by
    ext h
    rw [empty_union]
    refine ⟨fun hh => by_contra fun hn => hh (h1 _ hn), fun hh h3 => ?_⟩
    rw [show Γ.ends h.1 h.2 = w from hh] at h3
    omega
  obtain ⟨a, b, -, ha, -⟩ := exists_ends_ne hw
  obtain ⟨c, h3, h4, h5, -⟩ := exists_corank (F := F) (isFreeAt_empty (Γ := Γ) w)
    (H := Γ.endsAt {w}) (fun _ h => h) ⟨a, ha⟩
  have h6 := bettiConf_zero F Γ ⟨w, hw⟩ k
  have h7 := h4 0 k
  have h8 := h5 1 k
  rw [bettiConf_eq h0, h2, h3] at h6
  simp only [patternBetti_empty, one_ne_zero, ite_false, mul_zero, add_zero, ite_true, zero_add,
    card_endsAt_singleton] at h7 h8
  rw [bettiConf_eq h0, h2, Nat.card_eq_fintype_card, ← wordTupleCount_eq Fintype.card_pos,
    ← wordTupleCount_eq Fintype.card_pos, h7, h6, Nat.le_zero.1 h8, zero_add]

/-- The Betti numbers in the degrees above `1` are zero for a graph with one vertex of degree at
least three and leaves. -/
theorem bettiConf_add_two [Finite V] [Finite E] [ConnectedSpace Γ.Realization]
    (hw : 3 ≤ Γ.degree w) (h1 : ∀ v ≠ w, Γ.degree v = 1) (i k : ℕ) :
    bettiConf F Γ (i + 2) k = 0 := by
  let := Fintype.ofFinite V
  let := Fintype.ofFinite E
  have : Nonempty E := nonempty_edges_of_degree (by omega : 0 < Γ.degree w)
  have h2 : Γ.essentialVertices = {w} := by
    ext v
    rw [mem_essentialVertices, Finset.mem_singleton]
    exact ⟨fun hv => by_contra fun hn => by rw [h1 v hn] at hv; omega, fun hv => hv ▸ hw⟩
  rw [bettiConf_eq fun v => Γ.degree_ne_zero v, nonleafEnds_eq (fun v => Γ.degree_ne_zero v)
    fun v hv => ?_]
  · exact (patternBetti_endsAt Γ.essentialVertices fun _ => mem_essentialVertices.1).1 _
      (by rw [h2, Finset.card_singleton]; omega) k
  · by_cases h : v = w
    · rw [h] at hv
      omega
    · rw [h1 v h] at hv
      omega

/-! ### Stars -/

/-- **The first Betti number of the space of `k` ordered points on the star with `d ≥ 3` legs**,
over every field of the universe of the star, is `1 + (d - 1) * k * a(k - 1) - a(k)` with
`a(k) = k! * binom(k + d - 1, d - 1)`. This is the count of dimensions in Proposition 3.8 of
arXiv:2510.00201. -/
theorem bettiConf_starGraph_one_add (F : Type) [Field F] {d : ℕ} (hd : 3 ≤ d) (k : ℕ) :
    bettiConf F (starGraph d) 1 k + k ! * (k + d - 1).choose (d - 1) =
      1 + (d - 1) * (k * ((k - 1)! * (k - 1 + d - 1).choose (d - 1))) := by
  have : NeZero d := ⟨by omega⟩
  have h := bettiConf_one_add F (Γ := starGraph d) (w := none)
    (hd.trans_eq degree_starGraph_none.symm) (fun v hv => ?_) k
  · rwa [Nat.card_fin, degree_starGraph_none] at h
  · obtain ⟨i, rfl⟩ := Option.ne_none_iff_exists'.1 hv
    exact degree_starGraph_some i

/-- The first Betti numbers of the spaces of `2`, `3` and `4` ordered points on the star with three
legs are `1`, `13` and `121`, over every field. -/
theorem bettiConf_starGraph_three (F : Type) [Field F] :
    bettiConf F (starGraph 3) 1 2 = 1 ∧ bettiConf F (starGraph 3) 1 3 = 13 ∧
      bettiConf F (starGraph 3) 1 4 = 121 := by
  have h := fun k => bettiConf_starGraph_one_add F (d := 3) le_rfl k
  refine ⟨?_, ?_, ?_⟩
  · have h1 := h 2
    simp [Nat.factorial, Nat.choose] at h1
    omega
  · have h1 := h 3
    simp [Nat.factorial, Nat.choose] at h1
    omega
  · have h1 := h 4
    simp [Nat.factorial, Nat.choose] at h1
    omega

end TopComb.Multigraph
