module

public import RandomInvolution.Connectivity
public import RandomInvolution.Homotopy
public import RandomInvolution.BorsukUlam

@[expose] public section

/-!
# Theorem 9 (1), Theorem 1 (1)–(2), Theorem 3 and Corollary 5 for a fixed graph

The deterministic part of the proof of Theorem 9 (1) of arXiv:2210.11316 (§4, after Lemma 16) and
of its consequences, for a fixed finite graph `G`. The proof in the paper shows that with high
probability `G` has the property `CommonNbhdConn G d`:

* every set of at most `2d + 1` vertices of `Z̃(G)` without an antipodal pair has a common
  neighbour (Lemma 16 for `|S| = 2d + 1`, extended to smaller sets);
* for every set `S` of `2d` vertices of `Z̃(G)` without an antipodal pair, the graph induced on the
  common neighbours of `S` is connected (Lemma 16 for `|S| = 2d`),

and then applies Lemma 12. Here, for a graph with this property and at least `d + 2` vertices:

* `theorem_9_1_of_commonNbhdConn`: `|Z̃(G)|` is `d`-connected (Theorem 9 (1));
* `theorem_1_1_of_commonNbhdConn`: for `d ≥ 1`, `π₁(Z(G)) ≅ ℤ/2` (Theorem 1 (1));
* `theorem_1_2_of_commonNbhdConn`: `π_k(Z(G)) = 0` for `2 ≤ k ≤ d` (Theorem 1 (2));
* `theorem_3_of_commonNbhdConn`: every map `|Z̃(G)| → ℝ^{d+1}` identifies some `x` with `ι(x)`
  (Theorem 3);
* `corollary_5_of_commonNbhdConn`: the conclusion of Corollary 5 for maps `V → ℝ^d`.

The probabilistic step, that `G(n, n^{-α})` has `CommonNbhdConn G d` with high probability for
`α < 1/d` (Lemma 16), is not part of this file.
-/

noncomputable section
open Finset TopComb TopComb.NerveConn TopComb.CliqueConn TopologicalSpace
open scoped Topology

namespace RandomInvolution

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

/-- The common neighbourhood property of `G` that the proof of Theorem 9 (1) derives from
Lemma 16 and feeds into Lemma 12: admissible sets of at most `2d + 1` signed vertices have a
common neighbour in `Z̃(G)`, and admissible sets of `2d` signed vertices have a connected common
neighbourhood graph. -/
def CommonNbhdConn (d : ℕ) : Prop :=
  (∀ S : Finset (Signed.Label V), Adm antipodal S → S.card ≤ 2 * d + 1 →
      ∃ x, ∀ s ∈ S, (ztGraph G).Adj x s) ∧
    ∀ S : Finset (Signed.Label V), Adm antipodal S → S.card = 2 * d →
      ((ztGraph G).induce ↑(commonNbhd (ztGraph G) univ S)).Connected

variable {G}

/-- **Theorem 9 (1)** of arXiv:2210.11316, deterministic part: a graph on at least `d + 2`
vertices with the common neighbourhood property `CommonNbhdConn G d` has `d`-connected
`|Z̃(G)|`. -/
theorem theorem_9_1_of_commonNbhdConn {d : ℕ} (hV : d + 2 ≤ Fintype.card V)
    (h : CommonNbhdConn G d) : IsNConnected d (Ztilde G) :=
  isNConnected_Ztilde_of_connected G d (by simp only [Fintype.card_sum]; omega) h.1 h.2

/-- **Theorem 1 (2)** of arXiv:2210.11316, deterministic step: if `|Z̃(G)|` is `d`-connected, then
`π_k(Z(G))` is trivial for `2 ≤ k ≤ d`, at every basepoint. -/
theorem theorem_1_2_of_isNConnected [DecidableRel G.Adj] {d : ℕ} (h : IsNConnected d (Ztilde G))
    {k : ℕ} (hk : 2 ≤ k) (hkd : k ≤ d) (y : Zpoints G) : Subsingleton (π_ k (Zpoints G) y) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  obtain ⟨x, rfl⟩ := proj_surjective G y
  obtain ⟨e⟩ := homotopyGroup_Z_equiv G j x
  have := h.subsingleton_homotopyGroup hkd x
  exact e.symm.toEquiv.subsingleton

/-- **Theorem 1 (1)** of arXiv:2210.11316, deterministic part: for `d ≥ 1`, a graph on at least
`d + 2` vertices with `CommonNbhdConn G d` has `π₁(Z(G)) ≅ ℤ/2` at every basepoint. -/
theorem theorem_1_1_of_commonNbhdConn [DecidableRel G.Adj] {d : ℕ} (hd : 1 ≤ d)
    (hV : d + 2 ≤ Fintype.card V) (h : CommonNbhdConn G d) (y : Zpoints G) :
    Nonempty (FundamentalGroup (Zpoints G) y ≃* Multiplicative (ZMod 2)) := by
  have : SimplyConnectedSpace (Ztilde G) := isNConnected_one_iff_simplyConnectedSpace.1
    ((theorem_9_1_of_commonNbhdConn hV h).mono hd)
  exact pi_one_Z_of_simplyConnected G y

/-- **Theorem 1 (2)** of arXiv:2210.11316, deterministic part: a graph on at least `d + 2`
vertices with `CommonNbhdConn G d` has `π_k(Z(G)) = 0` for `2 ≤ k ≤ d`. -/
theorem theorem_1_2_of_commonNbhdConn [DecidableRel G.Adj] {d : ℕ}
    (hV : d + 2 ≤ Fintype.card V) (h : CommonNbhdConn G d) {k : ℕ} (hk : 2 ≤ k) (hkd : k ≤ d)
    (y : Zpoints G) : Subsingleton (π_ k (Zpoints G) y) :=
  theorem_1_2_of_isNConnected (theorem_9_1_of_commonNbhdConn hV h) hk hkd y

/-- **Theorem 3** of arXiv:2210.11316, deterministic part: for a graph on at least `d + 2`
vertices with `CommonNbhdConn G d`, every map `|Z̃(G)| → ℝ^{d+1}` identifies some point `x` with
`ι(x)`. -/
theorem theorem_3_of_commonNbhdConn {d : ℕ} (hV : d + 2 ≤ Fintype.card V)
    (h : CommonNbhdConn G d) (f : C(Ztilde G, EuclideanSpace ℝ (Fin (d + 1)))) :
    ∃ x, f x = f (iota G x) :=
  theorem_3_of_isNConnected G (theorem_9_1_of_commonNbhdConn hV h) f

/-- **Corollary 5** of arXiv:2210.11316, deterministic part: for a graph on at least `d + 2`
vertices with `CommonNbhdConn G d` and every `f : V → ℝ^d`, there are two nonempty, disjoint
cliques `C₁`, `C₂` of `G` with no edge between them such that the convex hulls of `f(C₁)` and
`f(C₂)` intersect. -/
theorem corollary_5_of_commonNbhdConn {d : ℕ} (hV : d + 2 ≤ Fintype.card V)
    (h : CommonNbhdConn G d) (f : V → EuclideanSpace ℝ (Fin d)) :
    ∃ C₁ C₂ : Finset V, C₁.Nonempty ∧ C₂.Nonempty ∧ Disjoint C₁ C₂ ∧
      G.IsClique (C₁ : Set V) ∧ G.IsClique (C₂ : Set V) ∧ (∀ v ∈ C₁, ∀ w ∈ C₂, ¬ G.Adj v w) ∧
      (convexHull ℝ (f '' C₁) ∩ convexHull ℝ (f '' C₂)).Nonempty :=
  corollary_5_of_isNConnected G (theorem_9_1_of_commonNbhdConn hV h) f

end RandomInvolution
