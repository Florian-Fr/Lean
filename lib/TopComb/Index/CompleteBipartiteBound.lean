module

public import TopComb.Index.BoxComplexRetraction
public import TopComb.Index.SchrijverBoxComplex
public import Mathlib.Combinatorics.SimpleGraph.Copy

/-!
# The index of the box complex of a graph without `K_{ℓ,m}`

P. Csorba, C. Lange, I. Schurr and A. Wassmer, *Box complexes, neighborhood complexes, and the
chromatic number* (2004), arXiv:math/0310339, Section 4: if a graph `G` contains no complete
bipartite graph `K_{ℓ,m}` as a subgraph, then `ind B(G) ≤ ℓ + m - 3`, and the bound is attained by
the complete graph `K_{ℓ+m-1}`. For `ℓ = m = 2` the lower bound `ind B(G) + 2` for the chromatic
number is at most `3` (J. W. Walker, *From graphs to ortholattices and equivariant maps*, 1983).

* `succ_ind_boxComplex_add_two_le_of_free`: the bound, in the form `(ind B(G) + 1) + 2 ≤ ℓ + m`,
  with `ind ∅ = -1`.
* `ind_boxComplex_top`: `ind B(K_{d+2}) = d`.
* `free_completeBipartiteGraph_top`: `K_{ℓ+m-1}` contains no `K_{ℓ,m}`.

The box complex maps equivariantly to the Lovász complex `L(G)`. In a chain of closed sets of
vertices, the sets with less than `ℓ` elements and the sets with less than `m` common neighbors
number at most `ℓ - 1` and `m - 1`. A set with at least `ℓ` elements and at least `m` common
neighbors gives a copy of `K_{ℓ,m}`, so the dimension of `L(G)` is at most `ℓ + m - 3`.
-/

@[expose] public section

open Finset AbstractSimplicialComplex TauCeti.AbstractSimplicialComplex

namespace TopComb.Lovasz

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A set of `ℓ` vertices with `m` common neighbors gives a copy of `K_{ℓ,m}`. -/
theorem isContained_completeBipartiteGraph {ℓ m : ℕ} {A : Finset (Vert G)} (hA : ℓ ≤ A.card)
    (hB : m ≤ (cn G A).card) : (completeBipartiteGraph (Fin ℓ) (Fin m)).IsContained G := by
  obtain ⟨f, hf⟩ : ∃ f : Fin ℓ → A, Function.Injective f :=
    ⟨fun i => A.equivFin.symm (Fin.castLE hA i),
      A.equivFin.symm.injective.comp (Fin.castLE_injective hA)⟩
  obtain ⟨g, hg⟩ : ∃ g : Fin m → cn G A, Function.Injective g :=
    ⟨fun i => (cn G A).equivFin.symm (Fin.castLE hB i),
      (cn G A).equivFin.symm.injective.comp (Fin.castLE_injective hB)⟩
  have hadj : ∀ i j, G.Adj (f i).1.1 (g j).1.1 := fun i j =>
    mem_cn.mp (g j).2 (f i).1 (f i).2
  refine ⟨⟨⟨Sum.elim (fun i => (f i).1.1) fun j => (g j).1.1, ?_⟩, ?_⟩⟩
  · rintro (i | i) (j | j) h
    · simp [completeBipartiteGraph] at h
    · exact hadj i j
    · exact (hadj j i).symm
    · simp [completeBipartiteGraph] at h
  · rintro (i | i) (j | j) h
    · exact congrArg Sum.inl (hf (Subtype.ext (Subtype.ext h)))
    · exact absurd h (hadj i j).ne
    · exact absurd h (hadj j i).ne'
    · exact congrArg Sum.inr (hg (Subtype.ext (Subtype.ext h)))

/-- A chain of closed sets of vertices of a graph without `K_{ℓ,m}` has at most `ℓ + m - 2`
members. -/
theorem card_chain_add_two_le_of_free {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m)
    (h : (completeBipartiteGraph (Fin ℓ) (Fin m)).Free G) {c : Finset (Closed G)}
    (hc : IsChain (· ≤ ·) (c : Set (Closed G))) : c.card + 2 ≤ ℓ + m := by
  classical
  have h1 : c ⊆ (c.filter fun C => C.1.card < ℓ) ∪ c.filter fun C => (cn G C.1).card < m := by
    intro C hC
    by_contra hcon
    rw [mem_union, mem_filter, mem_filter] at hcon
    push Not at hcon
    exact h (isContained_completeBipartiteGraph (hcon.1 hC) (hcon.2 hC))
  have hinj : Set.InjOn (fun C : Closed G => C.1.card) (c : Set (Closed G)) := by
    intro C hC D hD hCD
    rcases hc.total hC hD with h' | h'
    · exact Subtype.ext (eq_of_subset_of_card_le h' hCD.ge)
    · exact (Subtype.ext (eq_of_subset_of_card_le h' hCD.le)).symm
  have hinj' : Set.InjOn (fun C : Closed G => (cn G C.1).card) (c : Set (Closed G)) := by
    intro C hC D hD hCD
    have key : cnClosed C = cnClosed D := by
      rcases hc.total hC hD with h' | h'
      · exact (Subtype.ext (eq_of_subset_of_card_le (cn_anti h') hCD.le)).symm
      · exact Subtype.ext (eq_of_subset_of_card_le (cn_anti h') hCD.ge)
    exact cnClosed_involutive.injective key
  have h2 : (c.filter fun C => C.1.card < ℓ).card ≤ (Finset.Ico 1 ℓ).card :=
    card_le_card_of_injOn (fun C => C.1.card)
      (fun C hC => by
        have h3 := C.2.1.card_pos
        simp only [coe_filter, Set.mem_ofPred_eq] at hC
        simp only [coe_Ico, Set.mem_Ico]
        exact ⟨h3, hC.2⟩)
      (hinj.mono fun C hC => (mem_filter.mp hC).1)
  have h3 : (c.filter fun C => (cn G C.1).card < m).card ≤ (Finset.Ico 1 m).card :=
    card_le_card_of_injOn (fun C => (cn G C.1).card)
      (fun C hC => by
        have h3 := C.2.2.1.card_pos
        simp only [coe_filter, Set.mem_ofPred_eq] at hC
        simp only [coe_Ico, Set.mem_Ico]
        exact ⟨h3, hC.2⟩)
      (hinj'.mono fun C hC => (mem_filter.mp hC).1)
  rw [Nat.card_Ico] at h2 h3
  have h4 := (card_le_card h1).trans (card_union_le _ _)
  omega

/-- If the chains of closed sets have at most `d + 1` members, then `|L(G)|` has an equivariant map
to the sphere `S^d`. -/
theorem indexLE_lovaszComplex_of_chain {d : ℕ}
    (h : ∀ c : Finset (Closed G), IsChain (· ≤ ·) (c : Set (Closed G)) → c.card ≤ d + 1) :
    Z2.IndexLE (lovaszComplex G).Realization d := by
  obtain ⟨f, hf⟩ := indexLE_realizationMap_of_free
    ((lovaszComplex G).smulSimplicialMap (-1 : ℤˣ))
    (fun C => by
      rw [smulSimplicialMap_apply, smulSimplicialMap_apply, smul_smul, Int.units_mul_self,
        one_smul])
    (fun σ hσ C hC hC' => by
      rw [smulSimplicialMap_apply, closed_neg_one_smul] at hC'
      rcases le_or_le_of_mem_orderComplex hσ hC hC' with h' | h'
      · exact not_le_cnClosed C h'
      · exact not_cnClosed_le C h')
    (fun σ hσ => h σ (mem_orderComplex_iff.1 hσ).2)
  exact ⟨f, hf.1, fun x => (congrArg f (smul_eq_realizationMap (-1 : ℤˣ) x)).trans (hf.2 x)⟩

/-- **The index of the box complex of a graph without `K_{ℓ,m}`** (P. Csorba, C. Lange, I. Schurr
and A. Wassmer, *Box complexes, neighborhood complexes, and the chromatic number* (2004),
arXiv:math/0310339, Section 4). If `G` contains no `K_{ℓ,m}` as a subgraph, then
`ind B(G) ≤ ℓ + m - 3`, in the form `(ind B(G) + 1) + 2 ≤ ℓ + m` with `ind ∅ = -1`. -/
theorem succ_ind_boxComplex_add_two_le_of_free {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m)
    (h : (completeBipartiteGraph (Fin ℓ) (Fin m)).Free G) :
    WithBot.succ (Z2.ind (boxComplex G).Realization) + 2 ≤ ((ℓ + m : ℕ) : ℕ∞) := by
  have hchain := fun (c : Finset (Closed G)) (hc : IsChain (· ≤ ·) (c : Set (Closed G))) =>
    card_chain_add_two_le_of_free hℓ hm h hc
  rw [ind_boxComplex_eq_ind_lovaszComplex]
  obtain hd | ⟨d, hd⟩ : ℓ + m = 2 ∨ ∃ d, ℓ + m = d + 3 := by
    rcases Nat.lt_or_ge (ℓ + m) 3 with h' | h'
    · exact Or.inl (by omega)
    · exact Or.inr ⟨ℓ + m - 3, by omega⟩
  · have : IsEmpty (Closed G) := ⟨fun C => by
      have := hchain {C} (by simp)
      rw [card_singleton] at this
      omega⟩
    have := isEmpty_realization_of_isEmpty (lovaszComplex G)
    rw [Z2.ind_eq_bot_iff.2 this, WithBot.succ_bot, hd]
    simp
  · have h1 := Z2.withBotSucc_le_natCast_succ_iff.2 (Z2.ind_le_iff.2
      (indexLE_lovaszComplex_of_chain (G := G) (d := d) fun c hc => by
        have := hchain c hc
        omega))
    calc WithBot.succ (Z2.ind (lovaszComplex G).Realization) + 2
        ≤ ((d + 1 : ℕ) : ℕ∞) + 2 := add_le_add_left h1 2
      _ = ((ℓ + m : ℕ) : ℕ∞) := by
        rw [hd]
        push_cast
        ring

/-- **The index of the box complex of a complete graph**: `ind B(K_{d+2}) = d`. -/
theorem ind_boxComplex_top (d : ℕ) :
    Z2.ind (boxComplex (⊤ : SimpleGraph (Fin (d + 2)))).Realization = d := by
  refine le_antisymm (Z2.ind_le_iff.2 (indexLE_boxComplex_top d)) ?_
  have h1 := (coindexGE_boxComplex_kneserGraph (d := d) (k := 1) le_rfl).le_coind.trans
    Z2.coind_le_ind
  have h2 : (SimpleGraph.kneserGraph (Fin (d + 2 * 1)) 1).Colorable (d + 2) :=
    (SimpleGraph.colorable_kneserGraph_fin le_rfl (by omega)).mono (by omega)
  exact h1.trans (ind_boxComplex_le_of_hom h2.some)

/-- The complete graph on `ℓ + m - 1` vertices contains no `K_{ℓ,m}`. -/
theorem free_completeBipartiteGraph_top {ℓ m n : ℕ} (h : n < ℓ + m) :
    (completeBipartiteGraph (Fin ℓ) (Fin m)).Free (⊤ : SimpleGraph (Fin n)) := by
  rintro ⟨f⟩
  have := Fintype.card_le_of_injective f f.injective
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin] at this
  omega

end TopComb.Lovasz
