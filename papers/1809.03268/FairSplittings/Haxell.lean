module

public import FairSplittings.Defs
public import TopComb.Index.TopologicalHall
public import TopComb.Connectivity.CliqueDegree
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Haxell's independent transversals

Theorem 5.4 of arXiv:1809.03268 (Haxell, cited): if every part of a vertex partition of a graph
`G` has at least `2Δ(G)` vertices, some independent set meets every part. The independence
complex of `G` is the clique complex of the complement graph. On the union of any `k` parts it is
`(k - 2)`-connected (`TopComb.isConnBelow_cliqueCx_of_nonAdj_card_le`), which is the hypothesis
of the topological Hall theorem (`TopComb.TopologicalHall.exists_image_eq_univ`).
-/

@[expose] public section

noncomputable section

open Finset TopComb

namespace FairSplittings

variable {V : Type} [Fintype V] [DecidableEq V] {m : ℕ}

/-- The independence complex of a graph on a finite type, as an abstract simplicial complex: the
clique complex of the complement graph. -/
def indASC (G : SimpleGraph V) : AbstractSimplicialComplex V :=
  PreAbstractSimplicialComplex.toAbstractSimplicialComplex V (CliqueConn.cliqueCx Gᶜ Set.univ)
    (fun v => ⟨singleton_nonempty v, Set.subset_univ _, by simp⟩)

omit [Fintype V] [DecidableEq V] in
/-- The full subcomplex of the clique complex on a set of vertices is the clique complex of the
induced subgraph. -/
theorem fullSub_cliqueCx_univ (Γ : SimpleGraph V) (s : Set V) :
    Nerve.fullSub (CliqueConn.cliqueCx Γ Set.univ) s = CliqueConn.cliqueCx Γ s := by
  apply SetLike.ext
  intro σ
  rw [Nerve.mem_fullSub, CliqueConn.mem_cliqueCx, CliqueConn.mem_cliqueCx]
  constructor
  · rintro ⟨⟨hne, -, hcl⟩, hs⟩
    exact ⟨hne, hs, hcl⟩
  · rintro ⟨hne, hs, hcl⟩
    exact ⟨⟨hne, Set.subset_univ _, hcl⟩, hs⟩

/-- Non-neighbours in the complement graph are neighbours in `G`. -/
theorem card_nonAdjIn_compl_le (G : SimpleGraph V) [DecidableRel G.Adj] (W : Finset V) (v : V) :
    (nonAdjIn Gᶜ W v).card ≤ G.maxDegree := by
  classical
  calc (nonAdjIn Gᶜ W v).card ≤ (G.neighborFinset v).card := by
        apply card_le_card
        intro w hw
        rw [mem_nonAdjIn] at hw
        obtain ⟨hwv, -, hadj⟩ := hw
        rw [SimpleGraph.mem_neighborFinset]
        by_contra h
        exact hadj ((SimpleGraph.compl_adj G v w).mpr ⟨fun h' => hwv h'.symm, h⟩)
    _ = G.degree v := SimpleGraph.card_neighborFinset_eq_degree G v
    _ ≤ G.maxDegree := G.degree_le_maxDegree v

/-- **Theorem 5.4 of arXiv:1809.03268** (Haxell, cited): if every part of a partition of the
vertex set of a graph `G` has at least `2Δ(G)` vertices, there is an independent set that meets
every part. -/
theorem theorem_5_4 (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Fin m)
    (hne : ∀ j, (part c j).Nonempty) (hV : ∀ j, 2 * G.maxDegree ≤ (part c j).card) :
    ∃ S : Finset V, IsIndep G S ∧ ∀ j, (S ∩ part c j).Nonempty := by
  classical
  rcases m with _ | e
  · exact ⟨∅, by simp [IsIndep], fun j => j.elim0⟩
  have hall : TopologicalHall.HallCondition (indASC G) c := by
    intro A hA
    let W : Finset V := univ.filter fun v => c v ∈ A
    have hW : c ⁻¹' (A : Set (Fin (e + 1))) = (W : Set V) := by
      ext v
      simp [W]
    change TopologicalSpace.IsConnBelow _
      (Nerve.Poly (Nerve.fullSub (CliqueConn.cliqueCx Gᶜ Set.univ) _))
    rw [hW, fullSub_cliqueCx_univ]
    refine isConnBelow_cliqueCx_of_nonAdj_card_le (Δ := G.maxDegree) _ W
      (fun v _ => card_nonAdjIn_compl_le G W v) ?_
    have hWcard : W.card = ∑ j ∈ A, (part c j).card := by
      have hWeq : W = A.biUnion (part c) := by
        ext v
        simp [W]
      rw [hWeq, card_biUnion]
      intro i _ j _ hij
      exact disjoint_part c hij
    obtain ⟨j₀, hj₀⟩ := hA
    rw [hWcard, ← add_sum_erase A _ hj₀]
    have hrest : 2 * G.maxDegree * (A.erase j₀).card ≤ ∑ j ∈ A.erase j₀, (part c j).card := by
      calc 2 * G.maxDegree * (A.erase j₀).card = ∑ _j ∈ A.erase j₀, 2 * G.maxDegree := by
            rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ j ∈ A.erase j₀, (part c j).card := sum_le_sum fun j _ => hV j
    have hpos := (hne j₀).card_pos
    rw [card_erase_of_mem hj₀] at hrest
    omega
  obtain ⟨σ, hσ, himg⟩ := TopologicalHall.exists_image_eq_univ (indASC G) c hall
  have hcl : Gᶜ.IsClique (σ : Set V) := hσ.2.2
  refine ⟨σ, fun v hv w hw hadj => ?_, fun j => ?_⟩
  · have hvw : v ≠ w := G.ne_of_adj hadj
    have hc := hcl (mem_coe.mpr hv) (mem_coe.mpr hw) hvw
    exact ((SimpleGraph.compl_adj G v w).mp hc).2 hadj
  · have hj : j ∈ σ.image c := by rw [himg]; exact mem_univ j
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hj
    exact ⟨v, mem_inter.mpr ⟨hv, mem_part.mpr rfl⟩⟩

end FairSplittings
