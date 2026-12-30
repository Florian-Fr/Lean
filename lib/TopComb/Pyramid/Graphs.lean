module

public import TopComb.Pyramid.Union
public import TopComb.GraphDiagrams.Theorems

/-!
# Extended and level-set diagrams of metric graphs

For every point of a finite connected metric multigraph one choice
of regular sweep works for all fields. The extended intervals in
degrees zero and one together account for all occurrences of the
level-set diagram in degree zero. See §4 of arXiv:1903.08298.
-/

@[expose] public section

noncomputable section

open Module
open scoped Classical

universe u

namespace TopComb.Pyramid

open TopComb.GraphDiagrams TopComb.ZigzagDistance TopComb.BandDiamonds TopComb.ThinBands

namespace Graph

variable (G : Network.{u}) (v : G.Space) {n : ℕ} {s : ℕ → ℝ}

/-- Distance to the basepoint, bounded above by the last cut. -/
def radialHeight (hn : G.height < s n) : Height G.Space (s n) :=
  ⟨fun x => dist x v,fun x => (G.bound x v).trans hn.le⟩

/-- Bijection for any elementary sweep with regular cuts and empty exterior levels. -/
theorem graph_diagrams (hm : StrictMono s) (h₀ : s 0 < 0) (hn : G.height < s n)
    (hr : ∀ i, i ≤ n → Regular (fun x => dist x v) (s i))
    (ht : ∀ i < n, (G.exceptional v ∩ Set.Icc (s i) (s (i+1))).Subsingleton)
    (k : Type u) [Field k] (D : Diagrams k (fun x => dist x v) hm.monotone n) :
    UnionDiagram (radialHeight G v hn) hm.monotone D := by
  let F := radialHeight G v hn
  have he := regular_tiles (f := F) k (continuous_id.dist continuous_const) hm hr
  have hlo : ∀ x, s 0 < F.val x := fun x => h₀.trans_le dist_nonneg
  have hhi : ∀ x, F.val x < s n := fun x => (G.bound x v).trans_lt hn
  exact union_diagram (f := F) D (fun z => degree_zero ht (D z.1) z.2)
    (correspondence (f := F) D hlo hhi he)

/-- The sampled form of the identification in §4. The regular cuts,
the level-set barcodes and the extended decompositions all exist. -/
theorem metric_graph :
    ∃ (n : ℕ) (s : ℕ → ℝ) (hm : StrictMono s) (_ : s 0 < 0) (hn : G.height < s n),
      (∀ i, i ≤ n → Regular (fun x => dist x v) (s i)) ∧
      (∀ i < n, (G.exceptional v ∩ Set.Icc (s i) (s (i+1))).Subsingleton) ∧
      ∀ (k : Type u) [Field k],
        UnionDiagram (radialHeight G v hn) hm.monotone
          (diagrams (fun p => G.sweep_finite k v p n hm.monotone)) := by
  obtain ⟨S,hS,hr⟩ := graph_regular G v
  obtain ⟨n,s,hm,h₀,hn,hdis,ht⟩ := graph_sweep G v hS
  have reg (i) (hi : i ≤ n) := hr (s i) fun h => hdis i hi (.inr h)
  exact ⟨n,s,hm,h₀,hn,reg,ht,fun k _ => graph_diagrams G v hm h₀ hn reg ht k _⟩

end Graph

end TopComb.Pyramid
