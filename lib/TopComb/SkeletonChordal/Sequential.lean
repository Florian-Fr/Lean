module

public import TopComb.SkeletonChordal.Shelling
public import TopComb.MonomialIdeals.Froberg
public import TopComb.BoundedIndependence.Chordal
public import Mathlib.Data.List.TFAE
import Mathlib.Tactic.TFAE

/-!
# Cohen–Macaulay dual skeleta and the graph of a complex

Theorem 134 of Benedetti and Pavelka, arXiv:2607.21166. Only the layer
of faces of codimension two is needed. Its generators are the complements
of missing edges. Apply Eagon–Reiner and Fröberg to the edge ideal of
the complement graph.
-/

@[expose] public section

open Finset TopComb.Leray PreAbstractSimplicialComplex TauCeti.SetLike
open TopComb.MonomialIdeals TopComb.SetChain TopComb.FaceRing
open TopComb.ShellabilityObstructions (face_nonempty)
open TopComb.FlagObstructions (layer Sequential shellable_layer_of_top cm_layer_of_shellable)

namespace TopComb.SkeletonChordal

variable {V : Type} [LinearOrder V] {K : Set (Finset V)}

/-- The graph formed by the two-element faces of a complex. -/
def graph (K : Set (Finset V)) : SimpleGraph V where
  Adj x y := x ≠ y ∧ ({x, y} : Finset V) ∈ K
  symm := ⟨fun x y h => ⟨h.1.symm, by rw [pair_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem clique_of_graph_chordal (hK : IsLowerSet K) (hc : IsChordal (graph K))
    (S : Finset V) : Chordal .clique K S := by
  rw [chordal_iff]
  intro T _ ht
  obtain ⟨v, hv, hs⟩ := BoundedIndependence.exists_isClique_filter_adj hc ht
  refine ⟨v, hv, GraphSimplicial.clique ?_ hK⟩
  intro x hx ex y hy ey hxy
  by_cases hvx : v = x
  · rwa [← hvx]
  by_cases hvy : v = y
  · rwa [← hvy, pair_comm]
  exact (hs (show x ∈ {a | a ∈ T ∧ (graph K).Adj v a} from ⟨hx, hvx, ex⟩)
    (show y ∈ {a | a ∈ T ∧ (graph K).Adj v a} from ⟨hy, hvy, ey⟩) hxy).2

variable [Fintype V]

/-- Alexander dual on the whole finite ground set, with the empty face implicit. -/
def dual (K : Set (Finset V)) (hK : IsLowerSet K) :=
  nonemptyFaces (dualOn univ K) (isLowerSet_dualOn univ hK)

theorem mem_dual (hK : IsLowerSet K) {t : Finset V} :
    t ∈ dual K hK ↔ t.Nonempty ∧ tᶜ ∉ K := by
  rw [dual, mem_nonemptyFaces, mem_dualOn, ← compl_eq_univ_sdiff,
    and_iff_right (subset_univ t)]

/-- The pure skeleton of codimension two is dual to the clique complex
when at least one edge is missing. -/
theorem layer_dual [Nonempty V] (hK : IsLowerSet K)
    (hm : univ ∉ independentSets (graph K)ᶜ) (hn : 2 ≤ Fintype.card V) :
    layer (dual K hK) (Fintype.card V - 2) =
      (independentSets (graph K)ᶜ).alexanderDual := by
  refine SetLike.ext fun s => ?_
  rcases s.eq_empty_or_nonempty with he|hs
  · exact iff_of_false (fun h => (face_nonempty h).ne_empty he)
      (fun h => (face_nonempty h).ne_empty he)
  rw [← mem_augFaces_of_nonempty hs, ← mem_augFaces_of_nonempty hs,
    mem_alexanderDual_iff_compl hm, mem_augFaces_independentSets, compl_compl,
    mem_augFaces_of_nonempty hs]
  constructor
  · rintro ⟨_, t, ht, hc, hst⟩ hcl
    have h₂ : #(tᶜ) = 2 := by rw [card_compl, hc]; omega
    obtain ⟨x, y, hxy, he⟩ := card_eq_two.mp h₂
    have hx : x ∈ sᶜ := compl_le_compl hst (show x ∈ tᶜ by rw [he]; simp)
    have hy : y ∈ sᶜ := compl_le_compl hst (show y ∈ tᶜ by rw [he]; simp)
    apply ((mem_dual hK).mp ht).2
    rw [he]
    exact (hcl hx hy hxy).2
  · intro h
    have h' : ¬ ∀ x ∈ sᶜ, ∀ y ∈ sᶜ, x ≠ y → (graph K).Adj x y :=
      fun e => h (fun {_} hx {_} hy he => e _ hx _ hy he)
    push Not at h'
    obtain ⟨x, hx, y, hy, hxy, hn⟩ := h'
    have hsub : ({x, y} : Finset V) ⊆ sᶜ := insert_subset hx (singleton_subset_iff.mpr hy)
    have hst : s ⊆ ({x, y} : Finset V)ᶜ := by
      simpa only [compl_compl] using compl_le_compl hsub
    refine ⟨hs, _, (mem_dual hK).mpr ⟨hs.mono hst, ?_⟩, ?_, hst⟩
    · rw [compl_compl]
      exact fun h => hn ⟨hxy, h⟩
    · rw [card_compl, card_pair hxy]

variable {k : Type*} [Field k]

/-- Theorem 134 of arXiv:2607.21166, using just the relevant pure skeleton. -/
theorem clique_of_layer_cm (hK : IsLowerSet K)
    (h : IsCohenMacaulay k (layer (dual K hK) (Fintype.card V - 2))) :
    Chordal .clique K univ := by
  by_cases hne : (graph K)ᶜ = ⊥
  · have hc : Clique K univ := by
      intro x _ y _ hxy
      by_contra hmiss
      have hadj : (graph K)ᶜ.Adj x y := ⟨hxy, fun he => hmiss he.2⟩
      rw [hne] at hadj
      exact hadj
    rw [chordal_iff]
    rintro T ht ⟨v, hv⟩
    exact ⟨v, hv, ((hc.restrict ht).simplicial v).clique hK⟩
  obtain ⟨x, y, hxy⟩ := SimpleGraph.ne_bot_iff_exists_adj.mp hne
  have : Nonempty V := ⟨x⟩
  have hn := card_le_univ ({x, y} : Finset V)
  rw [card_pair hxy.ne] at hn
  have hm : univ ∉ independentSets (graph K)ᶜ := by
    intro hu
    have hc := mem_augFaces_independentSets.mp
      ((mem_augFaces_of_nonempty univ_nonempty).mpr hu)
    rw [compl_compl] at hc
    exact hxy.2 (hc (mem_univ x) (mem_univ y) hxy.ne)
  rw [layer_dual hK hm hn, ← hasLinearResolution_faceIdeal_iff hm,
    ← edgeIdeal_eq_faceIdeal] at h
  obtain ⟨d, hd⟩ := h
  have he := HasLinearResolution.eq_two k (graph K)ᶜ hne hd
  rw [he, hasLinearResolution_edgeIdeal_iff, compl_compl] at hd
  exact clique_of_graph_chordal hK hd _

/-- Theorem 134 of arXiv:2607.21166. -/
theorem clique_of_sequential (hK : IsLowerSet K) (h : Sequential k (dual K hK)) :
    Chordal .clique K univ :=
  clique_of_layer_cm hK (h _)

/-- Shellability also suffices because the faces of codimension two
generate the top layer whenever a pair is missing. -/
theorem clique_of_shellable (hK : IsLowerSet K) (hall : ∀ x : V, {x} ∈ K)
    (h : IsNonpureShellable (dual K hK)) : Chordal .clique K univ := by
  apply clique_of_layer_cm (k := ℚ) hK
  apply cm_layer_of_shellable
  apply shellable_layer_of_top h
  intro s hs
  have hn := ((mem_dual hK).mp hs).2
  have hb := card_le_univ s
  by_contra! he
  have hc : #(sᶜ) ≤ 1 := by rw [card_compl]; omega
  obtain ⟨x, _⟩ := (mem_dual hK).mp hs |>.1
  rcases sᶜ.eq_empty_or_nonempty with ha|ha
  · exact hn (ha.symm ▸ hK (empty_subset _) (hall x))
  obtain ⟨y, hy⟩ := ha
  have hsub := eq_of_subset_of_card_le (singleton_subset_iff.mpr hy)
    (show #(sᶜ) ≤ #({y} : Finset V) by simpa using hc)
  exact hn (hsub ▸ hall y)

/-- **Corollary 135 of arXiv:2607.21166.** For subflag complexes the
six conditions on the complex and its dual are equivalent. -/
theorem Subflag.tfae (hs : Subflag K univ) (hK : IsLowerSet K)
    (hall : ∀ x : V, {x} ∈ K) :
    List.TFAE [Chordal .clique K univ, Chordal .emtander K univ,
      Decomposable (dualOn univ K), IsNonpureShellable (dual K hK),
      (∀ (k : Type) [Field k], Sequential k (dual K hK)),
      (∃ (k : Type) (_ : Field k), Sequential k (dual K hK))] := by
  tfae_have 1 → 2 := (hs.chordal_iff hK .emtander).mpr
  tfae_have 2 → 3 := fun h => h.decomposable hK
  tfae_have 3 → 4 := fun h => (h.shellings (isLowerSet_dualOn _ hK)).1
  tfae_have 4 → 1 := clique_of_shellable hK hall
  tfae_have 3 → 5 := fun h k _ => h.sequential (isLowerSet_dualOn _ hK) k
  tfae_have 5 → 6 := fun h => ⟨ℚ, inferInstance, h ℚ⟩
  tfae_have 6 → 1 := fun ⟨_, _, h⟩ => clique_of_sequential hK h
  tfae_finish

end TopComb.SkeletonChordal
