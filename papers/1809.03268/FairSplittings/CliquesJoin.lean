module

public import FairSplittings.Cliques
public import TopComb.Necklace.Colored

/-!
# Theorem 5.2 on the deleted join

The obstruction of Blagojević, Matschke, and Ziegler in the deleted-join form printed as
Theorem 5.2 of arXiv:1809.03268. The library proves it on the rainbow deleted join of the
standard BMZ coloring (`TopComb.Necklace.exists_zero_of_isSrMap_bmzJoin`). A vertex permutation
sends the disjoint cliques of the graph into the color classes, so it maps that rainbow deleted
join into the deleted join of the independence complex.
-/

@[expose] public section

noncomputable section

open Finset TopComb

namespace FairSplittings

variable {q n : ℕ}

/-- A vertex embedding that sends graph edges into BMZ color classes maps the rainbow deleted
join of the BMZ coloring into the deleted join of the independence complex. -/
theorem mapsTo_pushJ_rainbowJoin {d N : ℕ} (G : SimpleGraph (Fin (N + 1)))
    (e : Fin ((q - 1) * (d + 1) + 1) ↪ Fin (N + 1))
    (he : ∀ v w, G.Adj (e v) (e w) → bmzCol q d v = bmzCol q d w) :
    Set.MapsTo (pushJ e) (Necklace.rainbowJoin q (bmzCol q d)) (deletedJoin q (indCx G)) := by
  intro z hz
  refine mem_deletedJoin.mpr ⟨pushJ_mem_J e hz.1, fun i hi => ?_⟩
  change supp (pushVert e (z i)) ∈ (indCx G).faces
  change (supp (pushVert e (z i))).Nonempty at hi
  rw [mem_indCx]
  refine ⟨hi, ?_⟩
  rw [supp_pushVert]
  intro v hv w hw hadj
  obtain ⟨v', hv', rfl⟩ := mem_map.mp hv
  obtain ⟨w', hw', rfl⟩ := mem_map.mp hw
  have hvw : v' = w' := hz.2 i (by simpa using hv') (by simpa using hw') (he v' w' hadj)
  exact G.ne_of_adj hadj (congrArg e hvw)

/-- With no cliques, the deleted join of the one-vertex complex is nonempty and the sphere
`S(W_q^{⊕0})` is empty. -/
theorem not_exists_srMap_deletedJoin_zero (hq : 1 ≤ q) {N : ℕ} (G : SimpleGraph (Fin (N + 1))) :
    ¬ ∃ F, IsSrMap tupAct tupAct (deletedJoin q (indCx G)) (SW q 0) F := by
  classical
  rintro ⟨F, hF⟩
  let i₀ : Fin q := ⟨0, hq⟩
  let z : Fin q → Fin (N + 1) → ℝ := fun i => if i = i₀ then vertex 0 else 0
  have hsupp (i : Fin q) : supp (z i) = if i = i₀ then {0} else ∅ := by
    by_cases hi : i = i₀
    · simp [z, hi, supp_vertex]
    · simp [z, hi, supp]
  have hz : z ∈ deletedJoin q (indCx G) := by
    refine mem_deletedJoin.mpr ⟨⟨fun i v => ?_, ?_, fun i j hij => ?_⟩, fun i hi => ?_⟩
    · by_cases h : i = i₀
      · simpa [z, h] using (vertex_mem_Simplex (0 : Fin (N + 1))).1 v
      · simp [z, h]
    · rw [sum_eq_single i₀ (fun i _ hi => by simp [z, hi]) (by simp)]
      simpa [z] using (vertex_mem_Simplex (0 : Fin (N + 1))).2
    · rw [hsupp, hsupp]
      by_cases h : i = i₀
      · have h' : j ≠ i₀ := fun h' => hij (h.trans h'.symm)
        simp [h']
      · simp [h]
    · rw [hsupp] at hi ⊢
      by_cases h : i = i₀
      · simp only [h, ↓reduceIte]
        refine mem_indCx.mpr ⟨singleton_nonempty _, ?_⟩
        intro v hv w hw hadj
        rw [mem_singleton.mp hv, mem_singleton.mp hw] at hadj
        exact G.irrefl hadj
      · simp [h] at hi
  have h := (hF.2.1 hz).2
  simp at h

/-- **Theorem 5.2 of arXiv:1809.03268** (Blagojević, Matschke, and Ziegler, cited): for a prime
`q` and a graph `G` on `(q - 1)n + 1` vertices that is the disjoint union of `n` cliques of size
`q - 1` and an isolated vertex, there is no `𝔖_q`-map from the deleted join of `Ind(G)` to
`S(W_q^{⊕n})`. -/
theorem theorem_5_2 (hq : q.Prime) (G : SimpleGraph (Fin ((q - 1) * n + 1)))
    (hG : IsCliqueUnion G q n) :
    ¬ ∃ F, IsSrMap tupAct tupAct (deletedJoin q (indCx G)) (SW q n) F := by
  rcases n with _ | d
  · exact not_exists_srMap_deletedJoin_zero hq.one_lt.le G
  rintro ⟨F, hF⟩
  obtain ⟨C, hcard, hdisj, hedges, -⟩ := hG
  obtain ⟨e, he⟩ := exists_bmz_permutation_of_cliques G C hcard hdisj
    (fun v w h => ((hedges v w).mp h).2) le_rfl
  have hmaps := mapsTo_pushJ_rainbowJoin G e.toEmbedding he
  have hg : IsSrMap tupAct tupAct (Necklace.rainbowJoin q (bmzCol q d)) (W q (d + 1))
      (F ∘ pushJ e.toEmbedding) := by
    refine ⟨hF.1.comp (continuous_pushJ _).continuousOn hmaps,
      fun z hz => (hF.2.1 (hmaps hz)).1, fun π z hz => ?_⟩
    simp only [Function.comp_apply, pushJ_tupAct]
    exact hF.2.2 π _ (hmaps hz)
  obtain ⟨z, hz, h0⟩ := Necklace.exists_zero_of_isSrMap_bmzJoin hq d _ hg
  have h1 := (hF.2.1 (hmaps hz)).2
  rw [show F (pushJ e.toEmbedding z) = 0 from h0] at h1
  simp at h1

end FairSplittings
