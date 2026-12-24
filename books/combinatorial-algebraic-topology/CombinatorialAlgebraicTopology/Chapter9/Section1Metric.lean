module

public import PaperLib.AlgebraicTopology.SimplicialComplex.CliqueComplex
public import TopComb.Examples.BallComplexes
public import TopComb.Examples.WitnessComplex
public import TopComb.MetricThickening.Complex

/-!
# Chapter 9, Section 1: geometric complexes in metric spaces

D. N. Kozlov, *Combinatorial Algebraic Topology*, Subsection 9.1.6, pp. 134–137: Definitions 9.12,
9.13 and 9.14, and the text about the dual complex of a collection of balls.

* The Rips complex `R_t(S)` of a set `S` of points is `vietorisRipsLe S t`, for `S` with the
  restricted metric.
* The closed ball `(c, r²)` of the book is `squaredBall c (r ^ 2)`, with the squared radius as a
  parameter, which can be negative. A collection of balls is given by the centres `c i` and the
  squared radii `w i`; `sd(x, B)` is `squaredDist`, the region `V_{B_i}` is `ballRegion c w i`, the
  dual complex `D(B)` is `ballDualComplex c w`, and the alpha complex `D_α(B)` is
  `alphaComplex c w α`.
* The witness complex `W(A, B)` is `witnessComplex A B`.

The simplices are nonempty finite sets.
-/

@[expose] public section

open AbstractSimplicialComplex PreAbstractSimplicialComplex TopComb Filter
open scoped ContinuousMap Topology

namespace CombinatorialAlgebraicTopology

/-! ### Rips complexes -/

section Rips

variable {M : Type*} [MetricSpace M] (S : Set M)

/-- **Definition 9.12** (p. 135). The Rips complex `R_t(S)` for `t ≥ 0`: the set of vertices is `S`,
and a nonempty finite set `σ ⊆ S` is a simplex if and only if the distance between any two points of
`σ` does not exceed `t`. -/
theorem definition_9_12 {t : ℝ} (ht : 0 ≤ t) :
    (∀ x : S, {x} ∈ vietorisRipsLe S t) ∧ ∀ σ : Finset S,
      σ ∈ vietorisRipsLe S t ↔ σ.Nonempty ∧ ∀ x ∈ σ, ∀ y ∈ σ, dist (x : M) y ≤ t :=
  ⟨singleton_mem_vietorisRipsLe ht, fun _ => mem_vietorisRipsLe⟩

/-- The text after **Definition 9.12** (p. 135): the Rips complex is the flag complex `Cl(G)` of the
graph with the set of vertices `S` whose edges are the pairs of different points with distance at
most `t`. -/
theorem definition_9_12_flag {t : ℝ} (ht : 0 ≤ t) :
    vietorisRipsLeComplex S ht =
        (SimpleGraph.fromRel fun x y : S => dist (x : M) y ≤ t).cliqueComplex ∧
      (vietorisRipsLeComplex S ht).IsFlag ∧
      ∀ x y : S, (SimpleGraph.fromRel fun x y : S => dist (x : M) y ≤ t).Adj x y ↔
        x ≠ y ∧ dist (x : M) y ≤ t := by
  have hadj : ∀ x y : S, (SimpleGraph.fromRel fun x y : S => dist (x : M) y ≤ t).Adj x y ↔
      x ≠ y ∧ dist (x : M) y ≤ t := fun x y => by
    rw [SimpleGraph.fromRel_adj, dist_comm (y : M) x, or_self]
  have h : vietorisRipsLeComplex S ht =
      (SimpleGraph.fromRel fun x y : S => dist (x : M) y ≤ t).cliqueComplex := by
    refine SetLike.ext fun σ => ?_
    rw [mem_vietorisRipsLeComplex, mem_vietorisRipsLe, SimpleGraph.mem_cliqueComplex_iff]
    refine and_congr_right' ⟨fun h x hx y hy hxy => (hadj x y).2 ⟨hxy, h x hx y hy⟩,
      fun h x hx y hy => ?_⟩
    rcases eq_or_ne x y with rfl | hxy
    · rwa [dist_self]
    · exact ((hadj x y).1 (h hx hy hxy)).2
  exact ⟨h, h ▸ SimpleGraph.isFlag_cliqueComplex _, hadj⟩

/-- The text after **Definition 9.12** (p. 135): the complexes `R_t(S)` form a filtration of the
full simplex with the set of vertices `S`. They increase with `t`, for `t = 0` only the points of
`S` are simplices, and every nonempty finite subset of `S` is a simplex for all large `t`. -/
theorem definition_9_12_filtration :
    Monotone (fun t : ℝ => vietorisRipsLe S t) ∧
    (∀ σ : Finset S, σ ∈ vietorisRipsLe S 0 ↔ ∃ x, σ = {x}) ∧
    ∀ σ : Finset S, σ.Nonempty → ∀ᶠ t : ℝ in atTop, σ ∈ vietorisRipsLe S t := by
  refine ⟨fun s t hst σ hσ => ⟨hσ.1, fun x hx y hy => (hσ.2 x hx y hy).trans hst⟩,
    fun σ => ⟨fun ⟨⟨x, hx⟩, h⟩ => ⟨x, ?_⟩, ?_⟩, fun σ hσ => ?_⟩
  · exact Finset.eq_singleton_iff_unique_mem.2
      ⟨hx, fun y hy => dist_le_zero.1 (h y hy x hx)⟩
  · rintro ⟨x, rfl⟩
    exact singleton_mem_vietorisRipsLe le_rfl x
  · have h : ∀ᶠ t : ℝ in atTop, ∀ x ∈ σ, ∀ y ∈ σ, dist x y ≤ t := by
      rw [eventually_all_finset]
      intro x _
      rw [eventually_all_finset]
      exact fun y _ => eventually_ge_atTop _
    exact h.mono fun t ht => ⟨hσ, ht⟩

/-- **The variation of the Rips complex** (p. 135): the complex on the set of vertices `S` whose
simplices are the nonempty finite subsets of `S` that are contained in a closed ball with radius
`t`. The centre of the ball is any point of the space `M`. -/
def closedBallComplex (t : ℝ) : PreAbstractSimplicialComplex S where
  faces := {σ | σ.Nonempty ∧ ∃ z : M, ∀ x ∈ σ, (x : M) ∈ Metric.closedBall z t}
  isRelLowerSet_faces := fun _ hσ => ⟨hσ.1, fun _ hτσ hτ =>
    ⟨hτ, hσ.2.imp fun _ hz x hx => hz x (hτσ hx)⟩⟩

/-- The simplices of the variation of the Rips complex (p. 135). For `t ≥ 0` it contains `R_t(S)`
and is contained in `R_{2t}(S)`. -/
theorem definition_9_12_variation (t : ℝ) :
    (∀ σ : Finset S, σ ∈ closedBallComplex S t ↔
      σ.Nonempty ∧ ∃ z : M, ∀ x ∈ σ, (x : M) ∈ Metric.closedBall z t) ∧
    vietorisRipsLe S t ≤ closedBallComplex S t ∧
    closedBallComplex S t ≤ vietorisRipsLe S (2 * t) := by
  refine ⟨fun _ => Iff.rfl, fun σ ⟨⟨x, hx⟩, h⟩ => ⟨⟨x, hx⟩, x, fun y hy => h y hy x hx⟩,
    fun σ ⟨hσ, z, hz⟩ => ⟨hσ, fun x hx y hy => ?_⟩⟩
  have h₁ := Metric.mem_closedBall.1 (hz x hx)
  have h₂ := Metric.mem_closedBall'.1 (hz y hy)
  have := dist_triangle (x : M) z y
  change dist (x : M) y ≤ _
  linarith

end Rips

/-! ### Collections of balls and alpha complexes -/

section Balls

variable {M : Type*} [MetricSpace M] {n : ℕ} (c : Fin n → M) (w : Fin n → ℝ)

/-- **Balls and the weighted square distance** (p. 135): for `r ≥ 0` the ball `(a, r²)` is the
closed ball with centre `a` and radius `r`, and `sd(x, B) = d(x, a)² - r²`. The region of the ball
`B_i` consists of the points `x ∈ B_i` with `sd(x, B_i) ≤ sd(x, B_j)` for all `j`. -/
theorem definition_9_13_regions :
    (∀ (a : M) (r : ℝ), 0 ≤ r → squaredBall a (r ^ 2) = Metric.closedBall a r) ∧
    (∀ (x a : M) (s : ℝ), squaredDist x a s = dist x a ^ 2 - s) ∧
    ∀ i, ballRegion c w i = squaredBall (c i) (w i) ∩
      {x | ∀ j, squaredDist x (c i) (w i) ≤ squaredDist x (c j) (w j)} :=
  ⟨fun a _ hr => squaredBall_sq a hr, fun _ _ _ => rfl, fun _ => rfl⟩

/-- **The dual complex** `D(B)` (p. 135): the regions are closed and cover the union of the balls,
and `D(B)` is the nerve of this covering: a nonempty set of indices is a simplex if and only if the
corresponding regions have a common point. -/
theorem definition_9_13_dualComplex :
    (∀ i, IsClosed (ballRegion c w i)) ∧
    ⋃ i, ballRegion c w i = ⋃ i, squaredBall (c i) (w i) ∧
    ∀ σ : Finset (Fin n), σ ∈ ballDualComplex c w ↔
      σ.Nonempty ∧ (⋂ i ∈ σ, ballRegion c w i).Nonempty :=
  ⟨isClosed_ballRegion, iUnion_ballRegion, fun σ => mem_ballDualComplex.trans
    (and_congr_right' (exists_congr fun x => by simp))⟩

/-- **The Delaunay triangulation** (p. 135): for equal and large radii, the dual complex is the
nerve of the Voronoi regions of the centres, that is, of the sets of the points `x` with
`d(x, c i) ≤ d(x, c j)` for all `j`. -/
theorem definition_9_13_delaunay :
    (∀ᶠ r : ℝ in atTop, ballDualComplex c (fun _ => r ^ 2) = delaunayComplex c) ∧
    ∀ σ : Finset (Fin n), σ ∈ delaunayComplex c ↔
      σ.Nonempty ∧ ∃ x, ∀ i ∈ σ, ∀ j, dist x (c i) ≤ dist x (c j) :=
  ⟨eventually_ballDualComplex_const_eq c, fun _ => mem_delaunayComplex⟩

/-- The text before **Definition 9.13** (p. 135): in Euclidean space the regions of the balls and
all their nonempty intersections are contractible, and the dual complex is homotopy equivalent to
the union of the balls. -/
theorem definition_9_13_euclidean {d : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin d)) (w : Fin n → ℝ) :
    (∀ σ : Finset (Fin n), (⋂ i ∈ σ, ballRegion c w i).Nonempty →
      ContractibleSpace ↥(⋂ i ∈ σ, ballRegion c w i)) ∧
    Nonempty (↥(⋃ i, squaredBall (c i) (w i)) ≃ₕ Nerve.Poly (ballDualComplex c w)) :=
  ⟨fun σ h => contractibleSpace_iInter_ballRegion (σ := (σ : Set (Fin n))) h,
    nonempty_homotopyEquiv_ballDualComplex c w⟩

/-- **Definition 9.13** (p. 135). The alpha complex `D_α(B)` is the dual complex of the collection
of the balls `(c_i, r_i² + α)`. A nonempty set `σ` is a simplex if and only if some point `x`
satisfies `d(x, c_i)² ≤ r_i² + α` and `sd(x, B_i) ≤ sd(x, B_j)` for all `i ∈ σ` and all `j`. -/
theorem definition_9_13 (α : ℝ) :
    alphaComplex c w α = ballDualComplex c (fun i => w i + α) ∧
    ∀ σ : Finset (Fin n), σ ∈ alphaComplex c w α ↔ σ.Nonempty ∧ ∃ x, ∀ i ∈ σ,
      dist x (c i) ^ 2 ≤ w i + α ∧
        ∀ j, squaredDist x (c i) (w i) ≤ squaredDist x (c j) (w j) :=
  ⟨rfl, fun _ => mem_alphaComplex⟩

/-- The text after **Definition 9.13** (pp. 135–136): the alpha complexes increase with `α`, they
are empty for all small `α`, for `α = 0` the alpha complex is the dual complex, and for all large
`α` it is the nerve of the sets of the points `x` with `sd(x, B_i) ≤ sd(x, B_j)` for all `j`, the
weighted Delaunay complex. If the radii are equal, this is the Delaunay triangulation of the
centres. -/
theorem definition_9_13_filtration :
    Monotone (alphaComplex c w) ∧ (∀ᶠ α in atBot, alphaComplex c w α = ⊥) ∧
    alphaComplex c w 0 = ballDualComplex c w ∧
    (∀ᶠ α in atTop, alphaComplex c w α = powerComplex c w) ∧
    ∀ s : ℝ, ∀ᶠ α in atTop, alphaComplex c (fun _ => s) α = delaunayComplex c :=
  ⟨alphaComplex_mono c w, eventually_alphaComplex_eq_bot c w, alphaComplex_zero c w,
    eventually_alphaComplex_eq_powerComplex c w, eventually_alphaComplex_const_eq c⟩

/-- The text after **Definition 9.13** (p. 135), an example with different radii: for the centres
`0, 1, 2` on the line and suitable positive radii, the alpha complexes for all large `α` are not
the Delaunay triangulation of the centres. -/
theorem definition_9_13_weighted :
    ∃ (c : Fin 3 → ℝ) (r : Fin 3 → ℝ), (∀ i, 0 < r i) ∧ Function.Injective c ∧
      ∀ᶠ α in atTop, alphaComplex c (fun i => r i ^ 2) α ≠ delaunayComplex c :=
  exists_powerComplex_ne_delaunayComplex

/-- For balls in Euclidean space, the alpha complex is homotopy equivalent to the union of the balls
`(c_i, r_i² + α)`; see the text before **Definition 9.13** (p. 135). -/
theorem definition_9_13_homotopyEquiv {d : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin d))
    (w : Fin n → ℝ) (α : ℝ) :
    Nonempty (↥(⋃ i, squaredBall (c i) (w i + α)) ≃ₕ Nerve.Poly (alphaComplex c w α)) :=
  nonempty_homotopyEquiv_alphaComplex c w α

end Balls

/-! ### Witness complexes -/

section Witness

variable {M : Type*} [MetricSpace M] (A B : Set M)

/-- **Definition 9.14** (p. 136). The witness complex `W(A, B)` of the data points `A` and the
landmark points `B`: a nonempty finite set `σ ⊆ B` is a simplex if and only if every `τ ⊆ σ` has a
witness `w ∈ A`, that is, every point of `τ` is closer to `w` than every point of `B ∖ τ`. (For
`τ = ∅` the condition is that `A` is nonempty, which follows from the condition for `τ = σ`.) -/
theorem definition_9_14 (σ : Finset M) :
    σ ∈ witnessComplex A B ↔ σ.Nonempty ∧ (σ : Set M) ⊆ B ∧
      ∀ τ ⊆ σ, ∃ w ∈ A, ∀ y ∈ τ, ∀ z ∈ B, z ∉ τ → dist w y < dist w z :=
  mem_witnessComplex_iff_forall_subset

/-- The text after **Definition 9.14** (p. 136): the path of a data point. If the distances of the
data point `w` from the finitely many landmark points are different, then `w` witnesses exactly one
set of `k` landmark points for every `k ≤ N`, the set of the `k` nearest ones; and any two sets that
`w` witnesses are comparable. -/
theorem definition_9_14_path (B : Finset M) {w : M} (hw : Set.InjOn (dist w) (B : Set M)) :
    (∀ k ≤ B.card, ∃! τ : Finset M, τ ⊆ B ∧ τ.card = k ∧ Witnesses (B : Set M) w τ) ∧
    ∀ σ ⊆ B, ∀ τ ⊆ B, Witnesses (B : Set M) w σ → Witnesses (B : Set M) w τ → σ ⊆ τ ∨ τ ⊆ σ :=
  ⟨fun _ hk => existsUnique_witnesses_card_eq hw hk, fun _ hσ _ hτ h h' =>
    h.subset_or_subset h' (Finset.coe_subset.2 hσ) (Finset.coe_subset.2 hτ)⟩

/-- The text after **Definition 9.14** (p. 136): `W(A, B)` is the largest simplicial complex whose
simplices are contained in the union of the paths, that is, whose simplices are subsets of `B` with
a witness in `A`. -/
theorem definition_9_14_greatest :
    IsGreatest {K : PreAbstractSimplicialComplex M |
      ∀ σ ∈ K, (σ : Set M) ⊆ B ∧ ∃ w ∈ A, Witnesses B w σ} (witnessComplex A B) :=
  isGreatest_witnessComplex A B

end Witness

end CombinatorialAlgebraicTopology
