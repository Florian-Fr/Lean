module

public import Mathlib.Order.Extension.Linear
public import TopComb.Polytopes.BlindMani
public import TopComb.Polytopes.FaceLattice

/-!
# Lecture 3: the graph of a simple polytope determines the polytope

G. M. Ziegler, *Lectures on Polytopes*, Section 3.4, pp. 93–95.

`TopComb.Polytopes.IsSimple P` says that every vertex of `P` has exactly `dim P` neighbors in the
graph `TopComb.Polytopes.graph P`. An orientation of a graph is a relation `O` such that every edge
has exactly one direction, and it is acyclic if no directed path returns to its starting vertex.
-/

@[expose] public section

open Set Convex TopComb.Polytopes

namespace LecturesOnPolytopes

/-- An acyclic orientation of a graph: `O u v` means that there is an edge directed from `u` to
`v` (Section 3.2, p. 80). -/
structure IsAcyclicOrientation {V : Type*} (G : SimpleGraph V) (O : V → V → Prop) : Prop where
  /-- Every edge has a direction, and only edges have one. -/
  adj_iff : ∀ u v, G.Adj u v ↔ O u v ∨ O v u
  /-- There are no directed cycles. -/
  acyclic : ∀ v, ¬Relation.TransGen O v v

/-- Every acyclic orientation of a finite graph is induced by an injective labeling. -/
theorem IsAcyclicOrientation.exists_labeling {V : Type*} [Finite V] {G : SimpleGraph V}
    {O : V → V → Prop} (h : IsAcyclicOrientation G O) :
    ∃ l : V → ℝ, Function.Injective l ∧ ∀ u v, O u v → l u < l v := by
  classical
  have := Fintype.ofFinite V
  have : IsPartialOrder V (Relation.ReflTransGen O) :=
    { refl := fun _ => .refl
      trans := fun _ _ _ => .trans
      antisymm := fun a b hab hba => by
        rcases Relation.reflTransGen_iff_eq_or_transGen.1 hab with h' | h'
        · exact h'.symm
        · exact (h.acyclic a (h'.trans_left hba)).elim }
  obtain ⟨s, hs, hOs⟩ := extend_partialOrder (Relation.ReflTransGen O)
  have hlt : ∀ u v, s u v → u ≠ v →
      (Finset.univ.filter fun w => s w u).card < (Finset.univ.filter fun w => s w v).card := by
    intro u v huv hne
    refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun w hw => ?_) |>.2 ⟨v, ?_, ?_⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      exact _root_.trans hw huv
    · simpa using refl_of s v
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact fun h' => hne (antisymm huv h')
  refine ⟨fun v => ((Finset.univ.filter fun w => s w v).card : ℝ), fun u v huv => ?_,
    fun u v huv => ?_⟩
  · by_contra hne
    have huv' : (Finset.univ.filter fun w => s w u).card =
      (Finset.univ.filter fun w => s w v).card := Nat.cast_injective (R := ℝ) huv
    rcases total_of s u v with h' | h'
    · exact (hlt u v h' hne).ne huv'
    · exact (hlt v u h' (Ne.symm hne)).ne huv'.symm
  · have hne : u ≠ v := fun h' => h.acyclic u (.single (h' ▸ huv))
    exact Nat.cast_lt.2 <| hlt u v (hOs _ _ (.single huv)) hne

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']

/-- **Theorem 3.12** (p. 93), the theorem of Blind and Mani. If the graphs of two simple polytopes
are isomorphic, then so are their face lattices. More precisely, every isomorphism of the graphs is
induced by an isomorphism of the face lattices. -/
theorem theorem_3_12 {P : Set E} {Q : Set E'} (hP : IsPolytope P) (hPs : IsSimple P)
    (hQ : IsPolytope Q) (hQs : IsSimple Q) (e : graph P ≃g graph Q) :
    ∃ φ : FaceLattice P ≃o FaceLattice Q,
      ∀ (F : FaceLattice P) (v : P.extremePoints ℝ), (e v : E') ∈ (φ F).1 ↔ (v : E) ∈ F.1 :=
  exists_orderIso_of_graph_iso hP hPs hQ hQs e

/-- **Good orientations** (proof of Theorem 3.12, p. 94). Let `O` be an acyclic orientation of the
graph of a simple polytope `P`. The sum `∑ v, 2 ^ (in-degree of v)`, that is `h₀ + 2 h₁ + 4 h₂ + ⋯`
with the numbers `h_k` of the vertices of in-degree `k`, is at least the number of the nonempty
faces of `P`. Equality holds if and only if the graph of every nonempty face has exactly one sink.
-/
theorem page_94_good_orientations {P : Set E} (hP : IsPolytope P) (hPs : IsSimple P)
    [Fintype (P.extremePoints ℝ)] {O : P.extremePoints ℝ → P.extremePoints ℝ → Prop}
    (hO : IsAcyclicOrientation (graph P) O) :
    {F | IsFace P F ∧ F.Nonempty}.ncard ≤ ∑ v, 2 ^ {w | O w v}.ncard ∧
      ((∑ v, 2 ^ {w | O w v}.ncard = {F | IsFace P F ∧ F.Nonempty}.ncard) ↔
        ∀ F, IsFace P F → F.Nonempty →
          ∃! v : P.extremePoints ℝ, (v : E) ∈ F ∧
            ∀ w : P.extremePoints ℝ, (w : E) ∈ F → ¬O v w) := by
  obtain ⟨l, hl, hOl⟩ := hO.exists_labeling
  have hOiff : ∀ u v, O u v ↔ (graph P).Adj u v ∧ l u < l v := fun u v =>
    ⟨fun h => ⟨(hO.adj_iff u v).2 (Or.inl h), hOl u v h⟩, fun ⟨h, h'⟩ =>
      ((hO.adj_iff u v).1 h).resolve_right fun h'' => (h'.trans (hOl v u h'')).false⟩
  have hsys := isSimpleFaceSystem hP hPs
  have hw : ∑ v, 2 ^ {w | O w v}.ncard = weight (graph P) l := by
    refine Finset.sum_congr rfl fun v _ => ?_
    congr 2
    ext w
    exact (hOiff w v).trans (and_congr_left fun _ => (graph P).adj_comm w v)
  have hcard : {F | IsFace P F ∧ F.Nonempty}.ncard = (faceSystem P).ncard := by
    have himg : faceSystem P = (fun F : Set E => (Subtype.val ⁻¹' F : Set (P.extremePoints ℝ))) ''
        {F | IsFace P F ∧ F.Nonempty} := by
      ext S
      exact ⟨fun ⟨F, hF, hne, hS⟩ => ⟨F, ⟨hF, hne⟩, hS.symm⟩,
        fun ⟨F, ⟨hF, hne⟩, hS⟩ => ⟨F, hF, hne, hS.symm⟩⟩
    rw [himg, InjOn.ncard_image]
    rintro F ⟨hF, -⟩ G ⟨hG, -⟩ hFG
    have hvert : P.extremePoints ℝ ∩ F = P.extremePoints ℝ ∩ G := by
      ext x
      exact and_congr_right fun hx => Set.ext_iff.1 hFG ⟨x, hx⟩
    rw [IsFace.eq_convexHull_extremePoints hP hF, IsFace.eq_convexHull_extremePoints hP hG, hvert]
  rw [hw, hcard]
  refine ⟨ncard_le_weight hsys hl, (isGood_iff hsys hl).symm.trans ?_⟩
  have hsink : ∀ (F : Set E) (v : P.extremePoints ℝ),
      (∀ w ∈ (Subtype.val ⁻¹' F : Set (P.extremePoints ℝ)), (graph P).Adj v w → l w < l v) ↔
        ∀ w : P.extremePoints ℝ, (w : E) ∈ F → ¬O v w := by
    intro F v
    refine forall₂_congr fun w _ => ?_
    rw [hOiff, not_and]
    exact forall_congr' fun h => ⟨fun h' => h'.asymm, fun h' =>
      (not_lt.1 h').lt_of_ne fun h'' => h.ne (hl h'').symm⟩
  constructor
  · intro hgood F hF hne
    have hF' : (Subtype.val ⁻¹' F : Set (P.extremePoints ℝ)) ∈ faceSystem P := ⟨F, hF, hne, rfl⟩
    obtain ⟨v, hv, hmax⟩ :=
      (toFinite (Subtype.val ⁻¹' F : Set (P.extremePoints ℝ))).exists_maximalFor
      l _ (hsys.exists_good _ hF').1
    refine ⟨v, ⟨hv, (hsink F v).1 fun w hw hvw => ?_⟩, fun u hu => ?_⟩
    · rcases lt_or_ge (l w) (l v) with h | h
      · exact h
      · exact (hvw.ne (hl (h.antisymm (hmax hw h)))).elim
    · exact hl (le_antisymm ((le_total (l u) (l v)).elim id fun h => hmax hu.1 h)
        (hgood _ hF' u hu.1 ((hsink F u).2 hu.2) v hv))
  · rintro h _ ⟨F, hF, hne, rfl⟩ v hv hvs w hw
    have hF' : (Subtype.val ⁻¹' F : Set (P.extremePoints ℝ)) ∈ faceSystem P := ⟨F, hF, hne, rfl⟩
    obtain ⟨m, hm, hmax⟩ :=
      (toFinite (Subtype.val ⁻¹' F : Set (P.extremePoints ℝ))).exists_maximalFor
      l _ (hsys.exists_good _ hF').1
    have hmax' : ∀ u : P.extremePoints ℝ, (u : E) ∈ F → l u ≤ l m := fun u hu =>
      (le_total (l u) (l m)).elim id fun h => hmax hu h
    have hvm : v = m := (h F hF hne).unique ⟨hv, (hsink F v).1 hvs⟩
      ⟨hm, (hsink F m).1 fun u hu hmu => (hmax' u hu).lt_of_ne fun h' => hmu.ne (hl h').symm⟩
    exact hvm ▸ hmax' w hw

end LecturesOnPolytopes
