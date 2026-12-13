module

public import TopComb.Kneser.SchrijverCritical
public import TopComb.Kneser.Schrijver

/-!
# Schrijver's vertex-criticality

The second half of Theorem 5.1 of arXiv:1607.01003 (Schrijver): every proper induced subgraph of
the stable Kneser graph `KG'(n, 2n + k)` is `(k + 1)`-colorable. The vertices of `KG'(n, 2n + k)`
are the `n`-subsets of `Fin (2n + k)` without two cyclically consecutive elements
(`IsStable 2`); the induced subgraph on a set `G` of vertices is `kneserGraph G`.

* `theorem_5_1_critical`: deleting one vertex leaves a `(k + 1)`-colorable family;
* `theorem_5_1_critical_graph`: every proper induced subgraph is `(k + 1)`-colorable;
* `theorem_5_1_vertexCritical`: with Schrijver's lower bound (`not_familyColorable_two_stable`),
  `KG'(n, 2n + k)` is not `(k + 1)`-colorable while all its proper induced subgraphs are.

The proof (`TopComb.familyColorable_stable_ne`) is an explicit coloring after deleting a vertex
`S`, not the paper's derivation from Theorem 5.3.
-/

@[expose] public section

noncomputable section

open Finset TopComb

namespace IntersectionPatterns

variable {n k : ℕ}

/-- **Theorem 5.1 of arXiv:1607.01003** (Schrijver), vertex-criticality in family form: deleting
any vertex `S` of `KG'(n, 2n + k)` leaves a `(k + 1)`-colorable family. -/
theorem theorem_5_1_critical (hn : 1 ≤ n) {S : Finset (Fin (2 * n + k))}
    (hS : S ∈ kSets (2 * n + k) n) (hSst : IsStable 2 S) :
    FamilyColorable 2 (k + 1) {σ | σ ∈ kSets (2 * n + k) n ∧ IsStable 2 σ ∧ σ ≠ S} :=
  familyColorable_stable_ne hn hS hSst

/-- **Theorem 5.1 of arXiv:1607.01003** (Schrijver), second half: every proper induced subgraph
of `KG'(n, 2n + k)` is `(k + 1)`-colorable. -/
theorem theorem_5_1_critical_graph (hn : 1 ≤ n) {G : Set (Finset (Fin (2 * n + k)))}
    (hG : G ⊂ {σ | σ ∈ kSets (2 * n + k) n ∧ IsStable 2 σ}) :
    (kneserGraph G).Colorable (k + 1) := by
  obtain ⟨S, hS, hSG⟩ := Set.exists_of_ssubset hG
  have hcol : FamilyColorable 2 (k + 1) G := (theorem_5_1_critical hn hS.1 hS.2).mono
    fun σ hσ => ⟨(hG.subset hσ).1, (hG.subset hσ).2, fun h => hSG (h ▸ hσ)⟩
  refine (familyColorable_two_iff fun h0 => ?_).1 hcol
  have := (hG.subset h0).1
  simp only [mem_kSets, card_empty] at this
  omega

/-- **Theorem 5.1 of arXiv:1607.01003** (Schrijver): `KG'(n, 2n + k)` is vertex-critical, it is
not `(k + 1)`-colorable, and every proper induced subgraph is. -/
theorem theorem_5_1_vertexCritical (hn : 1 ≤ n) :
    ¬ (kneserGraph {σ : Finset (Fin (2 * n + k)) | σ ∈ kSets (2 * n + k) n ∧
        IsStable 2 σ}).Colorable (k + 1) ∧
      ∀ G ⊂ {σ : Finset (Fin (2 * n + k)) | σ ∈ kSets (2 * n + k) n ∧ IsStable 2 σ},
        (kneserGraph G).Colorable (k + 1) := by
  refine ⟨fun h => ?_, fun G hG => theorem_5_1_critical_graph hn hG⟩
  have hne : (∅ : Finset (Fin (2 * n + k))) ∉
      {σ : Finset (Fin (2 * n + k)) | σ ∈ kSets (2 * n + k) n ∧ IsStable 2 σ} := by
    rintro ⟨h0, -⟩
    simp only [mem_kSets, card_empty] at h0
    omega
  apply not_familyColorable_two_stable hn (show 2 * n ≤ 2 * n + k by omega)
  rw [show 2 * n + k - 2 * n + 1 = k + 1 by omega]
  exact (familyColorable_two_iff hne).2 h

end IntersectionPatterns
