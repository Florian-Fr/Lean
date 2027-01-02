import HananiTutteGenusThree.CorollaryRotationGenus

/-!
# The topological genus of `K_k`: the cited additivity theorem and the lower bound

The genus of a disconnected graph is the least genus of a closed connected orientable surface
containing it (`topologicalGenus`, with `EmbedsInOrientable` from `LowerGenus`). We state the
theorem of Battle, Harary, Kodama and Youngs in its component form as a single cited proposition,
`BattleHararyKodamaYoungs`, and derive from it and the cited `HeffterEdmondsYoungs` that `K_k`
does not embed in a closed orientable surface of genus less than `4k`.

The topological realization of `K_k` (darts `Fin k × Dart`) is related to that of the disjoint
union `Σ i : Fin k, K` by relabelling the vertices of the graph complex (`graphComplex_map`,
`embedsInOrientable_of_relabel`).
-/

namespace HananiTutteGenusThree.Corollary

open HananiTutteGenusThree.Grid HananiTutteGenusThree.Upper
open TopComb.Nerve

/-! ### Relabelling graph complexes -/

/-- Relabelling the vertices of a graph complex along maps compatible with a surjection of
darts gives the graph complex of the relabelled graph. -/
theorem graphComplex_map {D V E D' V' E' : Type} [DecidableEq V] [DecidableEq E]
    [DecidableEq V'] [DecidableEq E'] (vertex : D → V) (edge : D → E) (vertex' : D' → V')
    (edge' : D' → E') (fV : V → V') (fE : E → E') (eD : D → D')
    (hsurj : Function.Surjective eD) (hv : ∀ d, vertex' (eD d) = fV (vertex d))
    (he : ∀ d, edge' (eD d) = fE (edge d)) :
    (graphComplex vertex edge).map (Sum.map fV fE) = graphComplex vertex' edge' := by
  ext τ
  show τ ∈ (graphComplex vertex edge).map (Sum.map fV fE) ↔ τ ∈ graphComplex vertex' edge'
  rw [PreAbstractSimplicialComplex.mem_map_iff]
  unfold graphComplex
  simp only [mem_generated, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨σ, ⟨hne, _, ⟨d, rfl⟩, hsub⟩, rfl⟩
    refine ⟨hne.image _, _, ⟨eD d, rfl⟩, ?_⟩
    intro x hx
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hx
    have := hsub hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
    rcases this with rfl | rfl
    · left; simp [hv]
    · right; simp [he]
  · rintro ⟨hne, _, ⟨d', rfl⟩, hsub⟩
    obtain ⟨d, rfl⟩ := hsurj d'
    let A : Finset (V ⊕ E) := {Sum.inl (vertex d), Sum.inr (edge d)}
    refine ⟨A.filter (fun w => Sum.map fV fE w ∈ τ), ⟨?_, A, ⟨d, rfl⟩,
      Finset.filter_subset _ _⟩, ?_⟩
    · obtain ⟨x, hx⟩ := hne
      have := hsub hx
      simp only [Finset.mem_insert, Finset.mem_singleton, hv, he] at this
      rcases this with rfl | rfl
      · exact ⟨Sum.inl (vertex d), Finset.mem_filter.2 ⟨by simp [A], hx⟩⟩
      · exact ⟨Sum.inr (edge d), Finset.mem_filter.2 ⟨by simp [A], hx⟩⟩
    · ext x
      simp only [Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨w, ⟨-, hw⟩, rfl⟩
        exact hw
      · intro hx
        have := hsub hx
        simp only [Finset.mem_insert, Finset.mem_singleton, hv, he] at this
        rcases this with rfl | rfl
        · exact ⟨Sum.inl (vertex d), ⟨by simp [A], hx⟩, rfl⟩
        · exact ⟨Sum.inr (edge d), ⟨by simp [A], hx⟩, rfl⟩

/-- Embeddings transfer along a relabelling of graphs by injective maps of vertices and edges
compatible with a surjection of darts. -/
theorem embedsInOrientable_of_relabel {D V E D' V' E' : Type} [DecidableEq V] [DecidableEq E]
    [DecidableEq V'] [DecidableEq E'] (vertex : D → V) (edge : D → E) (vertex' : D' → V')
    (edge' : D' → E') (fV : V → V') (fE : E → E') (hfV : Function.Injective fV)
    (hfE : Function.Injective fE) (eD : D → D') (hsurj : Function.Surjective eD)
    (hv : ∀ d, vertex' (eD d) = fV (vertex d)) (he : ∀ d, edge' (eD d) = fE (edge d)) (g : ℕ)
    (h : EmbedsInOrientable vertex' edge' g) : EmbedsInOrientable vertex edge g := by
  obtain ⟨F, hc, hi⟩ := h
  let f : V ⊕ E ↪ V' ⊕ E' := ⟨Sum.map fV fE, hfV.sumMap hfE⟩
  let φ : Poly (graphComplex vertex edge) ≃ₜ Poly (graphComplex vertex' edge') :=
    (relabelHomeomorph _ f).trans
      (congrHomeomorph (graphComplex_map vertex edge vertex' edge' fV fE eD hsurj hv he))
  exact ⟨F ∘ φ, hc.comp φ.continuous, hi.comp φ.injective⟩

/-! ### The cited additivity theorem -/

/-- **Cited: the theorem of Battle, Harary, Kodama and Youngs (component form).**

Let `G` be the disjoint union of finitely many finite graphs `Gᵢ` (`i : ι`), each given by darts
`D i`, initial vertices `vertex i` and edges `edge i`, with topological realization
`graphComplex`. If `G` embeds in the closed orientable surface of genus `g`, then the sum of the
topological orientable genera of the `Gᵢ` is at most `g`. (The reverse inequality, obtained by
connected sums, is not needed.)

Battle, Harary, Kodama and Youngs (*Additivity of the genus of a graph*, Bull. Amer. Math. Soc.
68 (1962) 565–568) prove that the genus of a graph is the sum of the genera of its blocks; the
blocks of a disjoint union are the blocks of its components, so the genus of a disjoint union is
the sum of the genera of the components. Here the genus of a possibly disconnected graph is the
least genus of a closed connected orientable surface containing it, as in the manuscript. A
topological embedding of a finite graph in a surface may be taken piecewise linear (Epstein,
*Curves on 2-manifolds and isotopies*, Acta Math. 115 (1966) 83–107), and the genus is invariant
under subdivision, so the statement holds for the realizations `graphComplex`. See also
Mohar–Thomassen, *Graphs on Surfaces* (2001), and Gross–Tucker, *Topological Graph Theory*
(1987).

The statement is consistent: if `G` has no embedding in genus `g` it holds vacuously, and for
`G = K_k` and `g = 4k` its hypothesis holds and its conclusion `4k ≤ 4k` is true
(`Corollary2`). This proposition is not proved in Lean. It is an explicit hypothesis of the
conditional results of this module and of `Corollary2`, and is no longer used by the
unconditional results: the topological lower bound for `K_k` is proved in the modules
`Embedding*` (`Embedding.KkTopologicalGenus_eq`) without it. -/
def BattleHararyKodamaYoungs : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (D V E : ι → Type) [∀ i, Fintype (D i)]
    [∀ i, DecidableEq (V i)] [∀ i, DecidableEq (E i)] (vertex : ∀ i, D i → V i)
    (edge : ∀ i, D i → E i) (g : ℕ),
    EmbedsInOrientable (fun x : (Σ i, D i) => (⟨x.1, vertex x.1 x.2⟩ : Σ i, V i))
      (fun x : (Σ i, D i) => (⟨x.1, edge x.1 x.2⟩ : Σ i, E i)) g →
    ∑ i, topologicalGenus (vertex i) (edge i) ≤ (g : ℕ∞)

/-! ### The lower bound for `K_k` -/

/-- The topological orientable genus of `K_k`. -/
noncomputable def KkTopologicalGenus (k : ℕ) : ℕ∞ :=
  topologicalGenus (kkTail : KkDart k → KkVertex k) (kkEdge : KkDart k → KkEdge k)

/-- An embedding of `K_k` is an embedding of the disjoint union `Σ i : Fin k, K`. -/
theorem kk_embeds_sigma (k g : ℕ)
    (h : EmbedsInOrientable (kkTail : KkDart k → KkVertex k) (kkEdge : KkDart k → KkEdge k) g) :
    EmbedsInOrientable (fun x : (Σ _ : Fin k, Dart) => (⟨x.1, tail x.2⟩ : Σ _ : Fin k, KVertex))
      (fun x : (Σ _ : Fin k, Dart) => (⟨x.1, x.2.1⟩ : Σ _ : Fin k, KEdge)) g :=
  embedsInOrientable_of_relabel _ _ _ _ (Equiv.sigmaEquivProd _ _)
    (Equiv.sigmaEquivProd _ _) (Equiv.injective _) (Equiv.injective _)
    (Equiv.sigmaEquivProd _ _) (Equiv.surjective _) (fun _ => rfl) (fun _ => rfl) g h

/-- **Topological lower bound, from the two cited theorems.** If `K_k` embeds in the closed
orientable surface of genus `g`, then `g ≥ 4k`. -/
theorem kk_embeds_genus_ge (hHEY : HeffterEdmondsYoungs) (hBHKY : BattleHararyKodamaYoungs)
    (k g : ℕ)
    (h : EmbedsInOrientable (kkTail : KkDart k → KkVertex k) (kkEdge : KkDart k → KkEdge k) g) :
    4 * k ≤ g := by
  have hsum := hBHKY (Fin k) (fun _ => Dart) (fun _ => KVertex) (fun _ => KEdge)
    (fun _ => tail) (fun _ => Prod.fst) g (kk_embeds_sigma k g h)
  have h4 : ∑ _i : Fin k, (4 : ℕ∞) ≤
      ∑ _i : Fin k, topologicalGenus tail (Prod.fst : Dart → KEdge) :=
    Finset.sum_le_sum fun _ _ => four_le_K_topologicalGenus hHEY
  have : ((4 * k : ℕ) : ℕ∞) ≤ g := by
    refine le_trans (le_of_eq ?_) (h4.trans hsum)
    simp [mul_comm]
  exact_mod_cast this

/-- **The topological orientable genus of `K_k` is at least `4k`**, assuming the two cited
theorems. -/
theorem four_mul_le_KkTopologicalGenus (hHEY : HeffterEdmondsYoungs)
    (hBHKY : BattleHararyKodamaYoungs) (k : ℕ) : ((4 * k : ℕ) : ℕ∞) ≤ KkTopologicalGenus k := by
  unfold KkTopologicalGenus topologicalGenus
  refine le_iInf₂ fun g hg => ?_
  exact_mod_cast kk_embeds_genus_ge hHEY hBHKY k g hg

end HananiTutteGenusThree.Corollary
