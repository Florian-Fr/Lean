module

public import TopComb.Index.LovaszComplex

/-!
# Section 5.9: the box complex and the chromatic number

Statements of Section 5.9 of J. Matoušek, *Using the Borsuk–Ulam Theorem* (pp. 128–132). The
complexes are those of the library (`TopComb/Index/BoxComplexB.lean`,
`TopComb/Index/LovaszComplex.lean`):

* `TopComb.Lovasz.boxComplex G`: the box complex `B(G)` of Definition 5.9.1, on two copies of the
  non-isolated vertices, with the exchange of the copies as the action of `ℤˣ`;
* `TopComb.neighborhoodPre G`: the neighborhood complex `N(G)`, with polyhedron
  `TopComb.Nerve.Poly (neighborhoodPre G)`;
* `TopComb.Lovasz.lovaszComplex G`: the complex `L(G)` of the proof of Lemma 5.9.5, the order
  complex of the closed sets, with `CN` as the action of `ℤˣ`.

The `ℤ₂`-index is `TopComb.Z2.ind : WithBot ℕ∞`, with `⊥` for the index `-1` of the empty space;
inequalities are stated additively through `WithBot.succ`, which sends `-1` to `0`.
-/

@[expose] public section

namespace UsingBorsukUlam

open TopComb TopComb.Lovasz

/-- **Lemma 5.9.2**, J. Matoušek, *Using the Borsuk–Ulam Theorem*, p. 129: `ind_{ℤ₂} B(Kₘ) ≤ m - 2`,
for `m ≥ 1`, in the form `(ind B(Kₘ) + 1) + 1 ≤ m`. -/
theorem lemma_5_9_2 (m : ℕ) (hm : 1 ≤ m) :
    WithBot.succ (Z2.ind (boxComplex (⊤ : SimpleGraph (Fin m))).Realization) + 1 ≤ m :=
  succ_ind_boxComplex_top_add_one_le hm

/-- **Theorem 5.9.3**, J. Matoušek, *Using the Borsuk–Ulam Theorem*, p. 130:
`χ(G) ≥ ind_{ℤ₂} B(G) + 2` for every graph with at least one vertex, in the form
`(ind B(G) + 1) + 1 ≤ χ(G)`. -/
theorem theorem_5_9_3 {V : Type*} [Nonempty V] (G : SimpleGraph V) :
    WithBot.succ (Z2.ind (boxComplex G).Realization) + 1 ≤ G.chromaticNumber :=
  succ_ind_boxComplex_add_one_le_chromaticNumber

/-- **Theorem 5.9.3**, J. Matoušek, *Using the Borsuk–Ulam Theorem*, p. 130, second part: if
`ind_{ℤ₂} B(G) > ind_{ℤ₂} B(H)`, there is no homomorphism `G → H`. -/
theorem theorem_5_9_3_hom {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (h : Z2.ind (boxComplex H).Realization < Z2.ind (boxComplex G).Realization) :
    IsEmpty (G →g H) :=
  isEmpty_hom_of_ind_lt h

/-- **Theorem 5.9.4** (Lovász's bound), J. Matoušek, *Using the Borsuk–Ulam Theorem*, p. 130: if the
neighborhood complex `N(G)` is `k`-connected (`k ≥ -1`, Definition 4.3.1), then `χ(G) ≥ k + 3`. The
proof is the library's `TopComb.NeighborhoodComplex.natCast_le_chromaticNumber`, which goes through
the box complex `B₀(G)` and the fiber lemma. -/
theorem theorem_5_9_4 {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℤ) (hk : -1 ≤ k)
    (h : ConnGE (Nerve.Poly (neighborhoodPre G)) k) :
    (((k + 3).toNat : ℕ) : ℕ∞) ≤ G.chromaticNumber := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = (m : ℤ) - 1 := ⟨(k + 1).toNat, by omega⟩
  have hm : ((m : ℤ) - 1 + 3).toNat = m + 2 := by omega
  rw [hm]
  exact NeighborhoodComplex.natCast_le_chromaticNumber G h

/-- **Lemma 5.9.5(i)**, J. Matoušek, *Using the Borsuk–Ulam Theorem*, p. 130: `L(G)` is a
deformation retract of `N(G)`. The inclusion `i : |L(G)| → |N(G)|` (through `|sd N(G)| ≅ |N(G)|`) is
an embedding with a retraction `r`, and `i ∘ r` is homotopic to the identity of `|N(G)|` relative to
the image of `i`. -/
theorem lemma_5_9_5_i {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∃ (i : C((lovaszComplex G).Realization, Nerve.Poly (neighborhoodPre G)))
      (r : C(Nerve.Poly (neighborhoodPre G), (lovaszComplex G).Realization)),
      Topology.IsEmbedding i ∧ Function.LeftInverse r i ∧
        (ContinuousMap.id _).HomotopicRel (i.comp r) (Set.range i) :=
  exists_deformationRetraction_neighborhoodPre G

/-- **Lemma 5.9.5(ii)**, J. Matoušek, *Using the Borsuk–Ulam Theorem*, p. 130: there is a `ℤ₂`-map
`L(G) → B(G)`. -/
theorem lemma_5_9_5_ii {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    Nonempty (EquivariantMap ℤˣ (lovaszComplex G).Realization (boxComplex G).Realization) :=
  ⟨lovaszBoxMap G⟩

end UsingBorsukUlam
