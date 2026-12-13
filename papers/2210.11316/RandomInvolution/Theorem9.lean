module

public import RandomInvolution.Consequences
public import RandomInvolution.CommonLink

@[expose] public section

/-!
# Theorem 9 (1), Theorem 1 (1)–(2), Theorem 3 and Corollary 5 with high probability

The probabilistic statements of Theorem 9 of arXiv:2210.11316 and their consequences, for
`G ∼ G(n, n^{-α})` with `d ≥ 1` and `0 < α < 1/d`:

* `theorem_9_1`: with overwhelming probability `|Z̃(G)|` is `d`-connected (Theorem 9 (1));
* `theorem_1_1`: with high probability `|Z(G)|` is path-connected and `π₁(Z(G)) ≅ ℤ/2` at every
  basepoint (Theorem 1 (1));
* `theorem_1_2`: with high probability `π_k(Z(G)) = 0` for `2 ≤ k ≤ d` (Theorem 1 (2));
* `theorem_3`: with high probability every map `|Z̃(G)| → ℝ^{d+1}` identifies some `x` with
  `ι(x)` (Theorem 3);
* `corollary_5`: with high probability every `f : V(G) → ℝ^d` maps two nonempty, disjoint cliques
  of `G` with no edge between them to point sets with intersecting convex hulls (Corollary 5).

The proof is the paper's: the hypotheses of Lemma 12 hold with overwhelming probability
(`wop_commonNbr_nonempty`, `wop_commonLink_connected`, from Lemma 16), so `CommonNbhdConn G d`
does, and the deterministic results of `Consequences.lean` apply. This file translates between
the encodings of the common neighbourhoods in `CommonLink.lean` (`commonNbr`, `commonLink`,
`NoAntipodal`) and in `Connectivity.lean` (`commonNbhd (ztGraph G)`, `Adm antipodal`).
-/

noncomputable section

open Finset TopComb TopComb.NerveConn TopComb.CliqueConn TopComb.RandomGraph TopologicalSpace
open Filter
open scoped Topology

namespace RandomInvolution

section Bridge

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

omit [Fintype V] [DecidableEq V] in
/-- The graph `sepGraph G` of `CommonLink.lean` is `ztGraph G`. -/
theorem sepGraph_eq_ztGraph : sepGraph G = ztGraph G := by
  ext a b
  simp only [sepGraph, SimpleGraph.fromRel_adj, ztGraph]
  exact and_congr_right fun _ => ⟨fun h => h.elim id ((sepData G).symm _ _), Or.inl⟩

omit [Fintype V] [DecidableEq V] in
/-- `NoAntipodal` is `Adm antipodal`. -/
theorem noAntipodal_iff_adm (ω : Finset (Signed.Label V)) : NoAntipodal ω ↔ Adm antipodal ω := by
  rw [NoAntipodal, Finset.disjoint_left]
  constructor
  · intro h a ha b hb hab
    rw [antipodal] at hab
    subst hab
    rcases a with a | a
    · exact h (Finset.mem_toLeft.2 ha) (Finset.mem_toRight.2 hb)
    · exact h (Finset.mem_toLeft.2 hb) (Finset.mem_toRight.2 ha)
  · intro h v hl hr
    exact h _ (Finset.mem_toLeft.1 hl) _ (Finset.mem_toRight.1 hr) rfl

omit [DecidableEq V] in
/-- The common neighbours `commonNbr G ω` of `CommonLink.lean` are
`commonNbhd (ztGraph G) univ ω`. -/
theorem coe_commonNbhd_ztGraph (ω : Finset (Signed.Label V)) :
    ((commonNbhd (ztGraph G) univ ω : Finset _) : Set (Signed.Label V)) = commonNbr G ω := by
  ext x
  simp only [Finset.mem_coe, mem_commonNbhd, Finset.mem_univ, true_and, commonNbr,
    Set.mem_ofPred_eq, ztGraph]
  constructor
  · intro h
    exact ⟨fun hx => (h x hx).1 rfl, fun y hy => (sepData G).symm _ _ (h y hy).2⟩
  · rintro ⟨hx, h⟩ y hy
    exact ⟨fun e => hx (e ▸ hy), (sepData G).symm _ _ (h y hy)⟩

/-- The hypotheses of Lemma 12 in the form of `CommonLink.lean` give `CommonNbhdConn G d`, when
`G` has at least `2d + 1` vertices. -/
theorem commonNbhdConn_of_commonNbr {d : ℕ} (hV : 2 * d + 1 ≤ Fintype.card V)
    (hN : ∀ ω : Finset (Signed.Label V), ω.card = 2 * d + 1 → NoAntipodal ω →
      (commonNbr G ω).Nonempty)
    (hC : ∀ ω : Finset (Signed.Label V), ω.card = 2 * d → NoAntipodal ω →
      (commonLink G ω).Connected) :
    CommonNbhdConn G d := by
  refine ⟨fun S hS hSc => ?_, fun S hS hSc => ?_⟩
  · obtain ⟨T, hST, hT, hTc⟩ := exists_adm_superset hS hSc hV
    obtain ⟨x, hx⟩ := hN T hTc ((noAntipodal_iff_adm T).2 hT)
    rw [← coe_commonNbhd_ztGraph, Finset.mem_coe, mem_commonNbhd] at hx
    exact ⟨x, fun s hs => hx.2 s (hST hs)⟩
  · have h := hC S hSc ((noAntipodal_iff_adm S).2 hS)
    rw [commonLink, sepGraph_eq_ztGraph, ← coe_commonNbhd_ztGraph] at h
    exact h

end Bridge

/-- A condition on `n` alone that holds for all large `n` holds with overwhelming probability. -/
theorem wop_le_card (p : ℕ → unitInterval) (N : ℕ) :
    WOP p fun n (_ : SimpleGraph (Fin n)) => N ≤ n :=
  SuperPolySmall.of_nonpos (by
    filter_upwards [eventually_ge_atTop N] with n hn
    simp [hn])

variable {d : ℕ} {α : ℝ}

/-- With overwhelming probability, `G ∼ G(n, n^{-α})` has the common neighbourhood property
`CommonNbhdConn G d` of the proof of Theorem 9 (1), for `d ≥ 1` and `0 < α < 1/d`. -/
theorem wop_commonNbhdConn (hd : 1 ≤ d) (hα0 : 0 < α) (hα : α < 1 / d) :
    WOP (pw α) fun n G => d + 2 ≤ n ∧ CommonNbhdConn G d := by
  refine (((wop_le_card (pw α) (2 * d + 1)).and (wop_commonNbr_nonempty hd hα0 hα)).and
    (wop_commonLink_connected hd hα0 hα)).mono fun _ G h => ⟨by omega, ?_⟩
  obtain ⟨⟨hn, hN⟩, hC⟩ := h
  exact commonNbhdConn_of_commonNbr G (by simpa using hn) hN hC

/-- **Theorem 9 (1)** of arXiv:2210.11316: for `d ≥ 1` and `0 < α < 1/d`, with overwhelming
probability `|Z̃(G)|` is `d`-connected for `G ∼ G(n, n^{-α})`. -/
theorem theorem_9_1 (hd : 1 ≤ d) (hα0 : 0 < α) (hα : α < 1 / d) :
    WOP (pw α) fun _ G => IsNConnected d (Ztilde G) :=
  (wop_commonNbhdConn hd hα0 hα).mono fun _ G h =>
    theorem_9_1_of_commonNbhdConn (by simpa using h.1) h.2

open scoped Classical in
/-- **Theorem 1 (1)** of arXiv:2210.11316: for `d ≥ 1` and `0 < α < 1/d`, with high probability
`|Z(G)|` is path-connected and `π₁(Z(G)) ≅ ℤ/2` at every basepoint, for `G ∼ G(n, n^{-α})`. -/
theorem theorem_1_1 (hd : 1 ≤ d) (hα0 : 0 < α) (hα : α < 1 / d) :
    WHP (pw α) fun _ G => PathConnectedSpace (Zpoints G) ∧ ∀ y : Zpoints G,
      Nonempty (FundamentalGroup (Zpoints G) y ≃* Multiplicative (ZMod 2)) :=
  (wop_commonNbhdConn hd hα0 hα).whp.mono fun _ G h => by
    have : SimplyConnectedSpace (Ztilde G) := isNConnected_one_iff_simplyConnectedSpace.1
      ((theorem_9_1_of_commonNbhdConn (by simpa using h.1) h.2).mono hd)
    exact ⟨(proj_surjective G).pathConnectedSpace (proj G).continuous,
      fun y => theorem_1_1_of_commonNbhdConn hd (by simpa using h.1) h.2 y⟩

open scoped Classical in
/-- **Theorem 1 (2)** of arXiv:2210.11316: for `d ≥ 1` and `0 < α < 1/d`, with high probability
`π_k(Z(G)) = 0` for `2 ≤ k ≤ d` at every basepoint, for `G ∼ G(n, n^{-α})`. -/
theorem theorem_1_2 (hd : 1 ≤ d) (hα0 : 0 < α) (hα : α < 1 / d) :
    WHP (pw α) fun _ G => ∀ k, 2 ≤ k → k ≤ d → ∀ y : Zpoints G,
      Subsingleton (π_ k (Zpoints G) y) :=
  (theorem_9_1 hd hα0 hα).whp.mono fun _ _ h _ hk hkd y =>
    theorem_1_2_of_isNConnected h hk hkd y

/-- **Theorem 3** of arXiv:2210.11316: for `d ≥ 1` and `0 < α < 1/d`, with high probability every
map `f : |Z̃(G)| → ℝ^{d+1}` has a point `x` with `f(x) = f(ι(x))`, for `G ∼ G(n, n^{-α})`. -/
theorem theorem_3 (hd : 1 ≤ d) (hα0 : 0 < α) (hα : α < 1 / d) :
    WHP (pw α) fun _ G => ∀ f : C(Ztilde G, EuclideanSpace ℝ (Fin (d + 1))),
      ∃ x, f x = f (iota G x) :=
  (theorem_9_1 hd hα0 hα).whp.mono fun _ G h f => theorem_3_of_isNConnected G h f

/-- **Corollary 5** of arXiv:2210.11316: for `d ≥ 1` and `0 < α < 1/d`, with high probability, for
`G ∼ G(n, n^{-α})` and every `f : V(G) → ℝ^d`, there are two nonempty, disjoint cliques `C₁`, `C₂`
of `G` with no edge between them such that the convex hulls of `f(C₁)` and `f(C₂)` intersect. -/
theorem corollary_5 (hd : 1 ≤ d) (hα0 : 0 < α) (hα : α < 1 / d) :
    WHP (pw α) fun n G => ∀ f : Fin n → EuclideanSpace ℝ (Fin d),
      ∃ C₁ C₂ : Finset (Fin n), C₁.Nonempty ∧ C₂.Nonempty ∧ Disjoint C₁ C₂ ∧
        G.IsClique (C₁ : Set (Fin n)) ∧ G.IsClique (C₂ : Set (Fin n)) ∧
        (∀ v ∈ C₁, ∀ w ∈ C₂, ¬ G.Adj v w) ∧
        (convexHull ℝ (f '' C₁) ∩ convexHull ℝ (f '' C₂)).Nonempty :=
  (theorem_9_1 hd hα0 hα).whp.mono fun _ G h f => corollary_5_of_isNConnected G h f

end RandomInvolution
