module

public import TopComb.Convex.MomentRadon
public import TopComb.Index.BoxComplexRadon
public import TopComb.Index.Use

@[expose] public section

/-!
# Complete bipartite subgraphs with alternating colors

Let `G` be a finite graph whose box complex `B₀(G)` has coindex at least `t`. In every proper
coloring of `G` with colors from a linearly ordered set there are `t + 1` vertices with different
colors such that the vertices whose colors are in even places in the order of these colors are
adjacent to those whose colors are in odd places
(`TopComb.exists_alternating_colors_of_coindexGE`). This is the zig-zag theorem of G. Simonyi and
G. Tardos (*Local chromatic number, Ky Fan's theorem, and circular colorings*, Combinatorica 26
(2006), 587–626, arXiv:math/0407075).

For the proof put a vertex at the point of the moment curve in `ℝ^{t-1}` whose parameter is the
place of its color in the order. By the topological Radon theorem for the box complex there are two
sets of vertices, completely joined to each other, whose convex hulls meet, and the parameters of a
Radon pair on the moment curve alternate.
-/

noncomputable section

open Finset

namespace TopComb

/-- **The zig-zag theorem** of Simonyi and Tardos (arXiv:math/0407075): if `coind B₀(G) ≥ t`, every
proper coloring of `G` with linearly ordered colors has `t + 1` vertices of increasing colors such
that the vertices in even places are adjacent to those in odd places. -/
theorem exists_alternating_colors_of_coindexGE {V C : Type*} [Fintype V] [LinearOrder C]
    {G : SimpleGraph V} {t : ℕ} (h : CoindexGE (BoxComplex.involution G) t) (c : G.Coloring C) :
    ∃ u : Fin (t + 1) → V, StrictMono (fun k => c (u k)) ∧
      ∀ k l : Fin (t + 1), Even k.val → ¬ Even l.val → G.Adj (u k) (u l) := by
  classical
  rcases t with _ | e
  · have hV : Nonempty V := by
      by_contra hV
      rw [not_nonempty_iff] at hV
      exact not_isEmpty_iff.2 h.nonempty (BoxComplex.isEmpty_points_of_colorable_zero G
        (G.colorable_zero_iff.2 hV))
    refine ⟨fun _ => hV.some, fun a b hab => absurd hab (by omega), fun k l _ hl => ?_⟩
    exact absurd (by rw [show l.val = 0 by omega]; exact Even.zero) hl
  -- the place of a color
  let θ (v : V) : ℝ := ((univ.image c).filter (· < c v)).card
  have hθ {v w : V} (hvw : c v < c w) : θ v < θ w := by
    refine Nat.cast_lt.2 (card_lt_card ⟨fun x hx => ?_, fun hsub => ?_⟩)
    · exact mem_filter.2 ⟨(mem_filter.1 hx).1, (mem_filter.1 hx).2.trans hvw⟩
    · exact lt_irrefl _ (mem_filter.1 (hsub (mem_filter.2
        ⟨mem_image_of_mem _ (mem_univ v), hvw⟩))).2
  have hθ' {v w : V} (hvw : θ v < θ w) : c v < c w := by
    rcases lt_trichotomy (c v) (c w) with h1 | h1 | h1
    · exact h1
    · simp only [θ, h1] at hvw
      exact absurd hvw (lt_irrefl _)
    · exact absurd (hθ h1) hvw.not_gt
  obtain ⟨σ, τ, hadj, hmeet⟩ :=
    BoxComplex.exists_complete_convexHull_meet G h fun v => MomentCurve.point e (θ v)
  have hdisj : Disjoint (σ.image θ) (τ.image θ) := disjoint_left.2 fun a ha hb => by
    obtain ⟨u, hu, rfl⟩ := mem_image.1 ha
    obtain ⟨w, hw, hwu⟩ := mem_image.1 hb
    rcases lt_or_gt_of_ne (c.valid (hadj u hu w hw)) with h1 | h1
    · exact (hθ h1).ne' hwu
    · exact (hθ h1).ne hwu
  obtain ⟨t, ht, halt, -⟩ := MomentCurve.exists_strictMono_alternating (d := e) hdisj (by
    simpa only [coe_image, Set.image_image] using hmeet)
  have key {σ τ : Finset V} (hadj : ∀ u ∈ σ, ∀ w ∈ τ, G.Adj u w)
      (h1 : ∀ k : Fin (e + 2), Even k.val → t k ∈ σ.image θ)
      (h2 : ∀ k : Fin (e + 2), ¬ Even k.val → t k ∈ τ.image θ) :
      ∃ u : Fin (e + 2) → V, StrictMono (fun k => c (u k)) ∧
        ∀ k l : Fin (e + 2), Even k.val → ¬ Even l.val → G.Adj (u k) (u l) := by
    have h3 (k) : ∃ v, θ v = t k ∧ (Even k.val → v ∈ σ) ∧ (¬ Even k.val → v ∈ τ) := by
      by_cases hk : Even k.val
      · obtain ⟨v, hv, hvk⟩ := mem_image.1 (h1 k hk)
        exact ⟨v, hvk, fun _ => hv, fun h => absurd hk h⟩
      · obtain ⟨v, hv, hvk⟩ := mem_image.1 (h2 k hk)
        exact ⟨v, hvk, fun h => absurd h hk, fun _ => hv⟩
    choose u hu huσ huτ using h3
    exact ⟨u, fun a b hab => hθ' (by rw [hu, hu]; exact ht hab),
      fun k l hk hl => hadj _ (huσ k hk) _ (huτ l hl)⟩
  rcases halt with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact key hadj h1 h2
  · exact key (fun u hu w hw => (hadj w hw u hu).symm) h1 h2

end TopComb
