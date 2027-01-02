import HananiTutteGenusThree.Corollary2

/-!
# The embedding–rotation principle and the two cited inputs

This module states a single topological principle, `EmbeddingRotationPrinciple`, and derives from
it the cited proposition `HeffterEdmondsYoungs` and the topological lower bounds for `K` and
`K_k` (so that the last part of `Corollary2` no longer needs `BattleHararyKodamaYoungs`).

**The principle.** Let a finite loopless multigraph of minimum degree at least two (darts `D`,
a fixed-point-free reversal, initial vertices and edges) embed topologically in the closed
orientable surface of genus `g`. If its vertices are coloured by `Fin c` so that all `c` colours
occur and the two ends of every edge have the same colour (for example, if the graph has at
least `c` connected components), then the graph has a rotation system whose capped ribbon
surface has Euler characteristic at least `2c - 2g` (`HasRotationOfGenusLEWith c`).

For `c = 1` this is `HeffterEdmondsYoungs`, without its connectivity hypothesis
(`heffterEdmondsYoungs_of_principle`). For `K_k`, coloured by the copy, it gives `4k ≤ g` for
every embedding of `K_k` in the surface of genus `g` (`kk_embeds_genus_ge_of_principle`), which
is the only use of `BattleHararyKodamaYoungs` in the package.

`BattleHararyKodamaYoungs` itself is a statement about arbitrary finite graphs `Gᵢ` (given only
by `vertex` and `edge` maps, possibly with vertices of degree one) and its conclusion bounds their
*topological* genera from above: it also needs the converse direction (a rotation system of genus
`h` yields a topological embedding in the surface of genus `h`), which is not part of the
principle. It is not proved in Lean, and no unconditional result of the package uses it.
-/

namespace HananiTutteGenusThree.Embedding

open HananiTutteGenusThree.Grid HananiTutteGenusThree.Upper HananiTutteGenusThree.Corollary

/-- **The embedding–rotation principle** (see the module docstring). It is proved as
`embeddingRotationPrinciple` in the module `EmbeddingApprox`. -/
def EmbeddingRotationPrinciple : Prop :=
  ∀ (D V E : Type) [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] (rev : D → D) (vertex : D → V) (edge : D → E),
    (∀ d, rev (rev d) = d) → (∀ d, vertex (rev d) ≠ vertex d) →
    (∀ d a, edge a = edge d ↔ a = d ∨ a = rev d) → Function.Surjective edge →
    (∀ v, 2 ≤ Fintype.card {d // vertex d = v}) →
    ∀ (c : ℕ) (κ : V → Fin c), Function.Surjective κ →
      (∀ d, κ (vertex (rev d)) = κ (vertex d)) →
    ∀ g : ℕ, EmbedsInOrientable vertex edge g →
      HasRotationOfGenusLEWith c D V E rev vertex edge g

/-! ### Consequences: `HeffterEdmondsYoungs` and the topological genera of `K` and `K_k` -/

/-- **`HeffterEdmondsYoungs` follows from the principle**, with one colour. -/
theorem heffterEdmondsYoungs_of_principle (h : EmbeddingRotationPrinciple) :
    HeffterEdmondsYoungs := by
  intro D V E _ _ _ _ _ _ _ rev vertex edge hrr hloop hfib hsurj hdeg _ g hemb
  have hκ : Function.Surjective (fun _ : V => (0 : Fin 1)) :=
    fun i => ⟨Classical.arbitrary V, Subsingleton.elim _ _⟩
  exact (hasRotationOfGenusLEWith_one D V E rev vertex edge g).1
    (h D V E rev vertex edge hrr hloop hfib hsurj hdeg 1 (fun _ => 0) hκ (fun _ => rfl) g hemb)

/-- The topological orientable genus of `K` is four, from the principle alone. -/
theorem K_topologicalGenus_eq_four_of_principle (h : EmbeddingRotationPrinciple) :
    topologicalGenus (tail : Dart → KVertex) (Prod.fst : Dart → KEdge) = 4 := by
  refine le_antisymm ?_ (four_le_K_topologicalGenus (heffterEdmondsYoungs_of_principle h))
  exact iInf₂_le 4 K_embedsInOrientable_four

/-! ### `K_k` satisfies the hypotheses of the principle -/

theorem kk_rev_rev {k : ℕ} (d : KkDart k) : kkRev (kkRev d) = d :=
  Prod.ext rfl (K_rev_rev d.2)

theorem kk_tail_rev_ne {k : ℕ} (d : KkDart k) : kkTail (kkRev d) ≠ kkTail d :=
  fun h => K_tail_rev_ne d.2 (congrArg Prod.snd h)

theorem kk_edge_fibre {k : ℕ} (d a : KkDart k) : kkEdge a = kkEdge d ↔ a = d ∨ a = kkRev d := by
  constructor
  · intro h
    have h1 : (kkEdge a).1 = (kkEdge d).1 := congrArg Prod.fst h
    have h3 : (kkEdge a).2 = (kkEdge d).2 := congrArg Prod.snd h
    rcases (K_edge_fibre d.2 a.2).1 h3 with h2 | h2
    · exact Or.inl (Prod.ext h1 h2)
    · exact Or.inr (Prod.ext h1 h2)
  · rintro (rfl | rfl) <;> rfl

theorem kk_edge_surj {k : ℕ} : Function.Surjective (kkEdge : KkDart k → KkEdge k) :=
  fun e => ⟨(e.1, (e.2, false)), rfl⟩

theorem kk_min_degree {k : ℕ} (v : KkVertex k) :
    2 ≤ Fintype.card {d : KkDart k // kkTail d = v} := by
  obtain ⟨d, d', hne, h1, h2⟩ := K_two_darts v.2
  have hv : ∀ x : Dart, tail x = v.2 → kkTail (v.1, x) = v := fun x hx => Prod.ext rfl hx
  have := (Fintype.one_lt_card_iff (α := {d : KkDart k // kkTail d = v})).2
    ⟨⟨(v.1, d), hv d h1⟩, ⟨(v.1, d'), hv d' h2⟩,
      fun h => hne (congrArg (fun x : {d : KkDart k // kkTail d = v} => x.1.2) h)⟩
  omega

/-- The copy index colours the vertices of `K_k`, with `k` colours. -/
theorem kk_copy_surjective (k : ℕ) : Function.Surjective (Prod.fst : KkVertex k → Fin k) :=
  fun i => ⟨(i, Sum.inr 0), rfl⟩

/-! ### The lower bound for `K_k` without `BattleHararyKodamaYoungs` -/

/-- **Topological lower bound for `K_k` from the principle.** If `K_k` embeds in the closed
orientable surface of genus `g`, then `g ≥ 4k`. -/
theorem kk_embeds_genus_ge_of_principle (h : EmbeddingRotationPrinciple) (k g : ℕ)
    (hemb : EmbedsInOrientable (kkTail : KkDart k → KkVertex k) (kkEdge : KkDart k → KkEdge k)
      g) : 4 * k ≤ g :=
  kk_rotation_genus_le_imp k g (h (KkDart k) (KkVertex k) (KkEdge k) kkRev kkTail kkEdge
    kk_rev_rev kk_tail_rev_ne kk_edge_fibre kk_edge_surj kk_min_degree k Prod.fst
    (kk_copy_surjective k) (fun _ => rfl) g hemb)

/-- The topological orientable genus of `K_k` is at least `4k`, from the principle alone. -/
theorem four_mul_le_KkTopologicalGenus_of_principle (h : EmbeddingRotationPrinciple) (k : ℕ) :
    ((4 * k : ℕ) : ℕ∞) ≤ KkTopologicalGenus k := by
  unfold KkTopologicalGenus topologicalGenus
  refine le_iInf₂ fun g hg => ?_
  exact_mod_cast kk_embeds_genus_ge_of_principle h k g hg

/-- **The topological orientable genus of `K_k` is `4k`** (`k ≥ 1`), from the principle alone. -/
theorem KkTopologicalGenus_eq_of_principle (h : EmbeddingRotationPrinciple) (k : ℕ)
    (hk : 1 ≤ k) : KkTopologicalGenus k = ((4 * k : ℕ) : ℕ∞) :=
  le_antisymm (KkTopologicalGenus_le k hk) (four_mul_le_KkTopologicalGenus_of_principle h k)

end HananiTutteGenusThree.Embedding
