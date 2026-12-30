module

public import TopComb.CliquePersistence.Uniform
public import TopComb.Simplicial.Homology.FlagVanishing

/-!
# Dense vanishing for the random clique complex

The common neighborhood gives the vertices of a link. The unused vertices in the
ambient graph of the link are isolated, so a spectral gap transfers from the induced
graph. Uniform extension and gap estimates then give Garland's hypotheses.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Filter Topology SimpleGraph
open scoped Classical

namespace TopComb.CliquePersistence
open RandomGraph SetChain

namespace Dense

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} {A : Finset V}

theorem extend (hA : A ∈ cliqueFaces G univ) {u : V} (hu : u ∈ pool A G) :
    insert u A ∈ cliqueFaces G univ := by
  refine ⟨subset_univ _, ?_⟩
  rw [coe_insert]
  exact IsClique.insert hA.2 fun a ha _ => (mem_pool.mp hu).2 a ha

theorem link_mem {u v : V} (h : (linkGraph (cliqueFaces G univ) A).Adj u v) :
    u ∈ pool A G ∧ G.Adj u v := by
  obtain ⟨hne, hu, _, _, h⟩ := h
  rw [coe_insert, isClique_insert] at h
  refine ⟨mem_pool.mpr ⟨hu, fun a ha => h.2 _ (mem_insert_of_mem ha) ?_⟩,
    h.2 _ (mem_insert_self _ _) hne⟩
  exact fun e => hu (e ▸ ha)

/-- The gap of the common-neighborhood graph transfers to the link of a clique. -/
theorem link_gap (hA : A ∈ cliqueFaces G univ) {μ : ℝ}
    (h : Spectral.HasGap (G.induce (pool A G : Set V)) μ) :
    Spectral.HasGap (linkGraph (cliqueFaces G univ) A) μ := by
  apply Spectral.hasGap_of_induce _ (pool A G) (fun _ _ huv => (link_mem huv).1)
  have he : (linkGraph (cliqueFaces G univ) A).induce (pool A G : Set V) =
      G.induce (pool A G : Set V) := by
    ext u v
    change (linkGraph (cliqueFaces G univ) A).Adj u.val v.val ↔ G.Adj u.val v.val
    refine ⟨fun huv => (link_mem huv).2, fun huv => ?_⟩
    have hu := mem_pool.mp u.property
    have hv := mem_pool.mp v.property
    refine ⟨huv.ne, hu.1, hv.1, subset_univ _, ?_⟩
    rw [coe_insert, isClique_insert]
    refine ⟨(extend hA v.property).2, fun a ha _ => ?_⟩
    rcases mem_insert.mp ha with rfl | ha
    · exact huv
    · exact hu.2 a ha
  rwa [he]

end Dense

open TopComb.CliquePersistence.Dense

/-- Fixed-time dense regime in the upper bound of arXiv:2209.05713v1, Theorem 4.1. -/
theorem whp_dense_vanishing {k : ℕ} (hk : 1 ≤ k) {α : ℝ} (ha : 0 ≤ α)
    (hlt : α * (k + 1) < 1) :
    WHP (pw α) fun _ G => HZero ℚ (cliqueFaces G univ) k := by
  let ε := 1 / ((k + 1 : ℕ) : ℝ) / 2
  have he : 0 < ε := by unfold ε; positivity
  have he1 : ε < 1 := by
    unfold ε
    push_cast
    field_simp
    linarith
  have hc : 0 < (1 - α * (k + 1)) / 2 := by linarith
  have hs := sizes (k + 1) 0 ha hc (by push_cast; ring)
  refine (hs.and (gaps k ha hlt he he1)).whp.mono fun n G h => ?_
  refine garland _ (cliqueFaces_down G univ) (k + 1) (by omega) ?_ ?_
  · intro A hA hcard
    have hz := h.1 A hcard
    rw [pow_zero, mul_one] at hz
    have hp : 0 < #(pool A G) := by
      exact_mod_cast (lt_of_le_of_lt (Real.rpow_nonneg (by positivity) _) hz)
    obtain ⟨u, hu⟩ := card_pos.mp hp
    exact ⟨insert u A, extend hA hu, subset_insert _ _,
      by rw [card_insert_of_notMem (mem_pool.mp hu).1, hcard]⟩
  · intro A hA hcard
    refine ⟨1 - ε, ?_, link_gap hA (h.2 A hcard)⟩
    unfold ε at *
    linarith

end TopComb.CliquePersistence
