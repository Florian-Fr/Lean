module

public import TopComb.Polytopes.BlindMani

/-!
# The faces of a simple polytope in terms of its graph

Let `P` be a simple polytope. A set `S` of vertices is the vertex set of a face of dimension `k` if
and only if it induces a connected `k`-regular subgraph of the graph of `P` and is an initial set
for a good acyclic orientation. As in `TopComb.Polytopes.SimpleFaceSystem`, a labeling `ℓ : V → ℝ`
with distinct values takes the place of an acyclic orientation: an edge is directed to the end with
the larger value. An initial set is a set without edges that lead into it.

* `TopComb.Polytopes.isGood_iff_existsUnique_sink`: a labeling is good if and only if every member
  of the family has exactly one sink.
* `TopComb.Polytopes.IsSimpleFaceSystem.mem_iff`: the criterion for families of sets of vertices.
* `TopComb.Polytopes.exists_isFace_iff_of_isSimple`: **the criterion for simple polytopes**.

## References

* G. Kalai, *A simple way to tell a simple polytope from its graph*, J. Combin. Theory Ser. A 49
  (1988), 381–383.
* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Section 3.4.
-/

@[expose] public section

open Set Convex

namespace TopComb.Polytopes

section Graph

variable {V : Type*} [Finite V] {G : SimpleGraph V} {𝓕 : Set (Set V)} {l : V → ℝ}

/-- **Good labelings and sinks**: a labeling with distinct values is good for a family of nonempty
sets of vertices if and only if every set of the family contains exactly one sink. -/
theorem isGood_iff_existsUnique_sink (hl : Function.Injective l) (hne : ∀ F ∈ 𝓕, F.Nonempty) :
    IsGood G 𝓕 l ↔ ∀ F ∈ 𝓕, ∃! v, v ∈ F ∧ ∀ w ∈ F, G.Adj v w → ¬l v < l w := by
  have hsink : ∀ v w, G.Adj v w → (l w < l v ↔ ¬l v < l w) := fun v w h =>
    ⟨fun h' => h'.not_gt, fun h' => (not_lt.1 h').lt_of_ne fun h'' => h.ne (hl h'').symm⟩
  constructor
  · intro hg F hF
    obtain ⟨m, hm, hmax⟩ := F.toFinite.exists_maximalFor l F (hne F hF)
    have hmax' : ∀ w ∈ F, l w ≤ l m := fun w hw =>
      (le_total (l w) (l m)).elim id fun h => hmax hw h
    refine ⟨m, ⟨hm, fun w hw _ => (hmax' w hw).not_gt⟩, fun v ⟨hv, hv'⟩ => ?_⟩
    exact hl ((hmax' v hv).antisymm
      (hg F hF v hv (fun w hw h => (hsink v w h).2 (hv' w hw h)) m hm))
  · intro h F hF v hv hv' w hw
    obtain ⟨m, hm, hmax⟩ := F.toFinite.exists_maximalFor l F (hne F hF)
    have hmax' : ∀ w ∈ F, l w ≤ l m := fun w hw =>
      (le_total (l w) (l m)).elim id fun h => hmax hw h
    obtain rfl : v = m := (h F hF).unique ⟨hv, fun w hw h => (hsink v w h).1 (hv' w hw h)⟩
      ⟨hm, fun w hw _ => (hmax' w hw).not_gt⟩
    exact hmax' w hw

/-- **Kalai's criterion for the faces** in terms of families of sets of vertices: a nonempty set `H`
of vertices belongs to the family if and only if it induces a connected regular subgraph and is an
initial set for a good labeling. -/
theorem IsSimpleFaceSystem.mem_iff (h : IsSimpleFaceSystem G 𝓕) {H : Set V} (hne : H.Nonempty) :
    H ∈ 𝓕 ↔ (G.induce H).Preconnected ∧
      (∀ v ∈ H, ∀ w ∈ H, (G.neighborSet v ∩ H).ncard = (G.neighborSet w ∩ H).ncard) ∧
        ∃ l : V → ℝ, Function.Injective l ∧ IsGood G 𝓕 l ∧
          ∀ v ∈ H, ∀ w ∉ H, G.Adj v w → l v < l w := by
  constructor
  · intro hH
    obtain ⟨-, l, hl, hg, hini⟩ := h.exists_good H hH
    exact ⟨h.preconnected H hH, h.regular H hH, l, hl, hg, fun v hv w hw _ => hini v hv w hw⟩
  · rintro ⟨hconn, hreg, l, hl, hg, hini⟩
    obtain ⟨x, hx, hmax⟩ := H.toFinite.exists_maximalFor l H hne
    have hmax' : ∀ w ∈ H, l w ≤ l x := fun w hw =>
      (le_total (l w) (l x)).elim id fun h => hmax hw h
    obtain ⟨F, ⟨hF, hxF, hFT⟩, -⟩ := h.existsUnique x (G.neighborSet x ∩ H) inter_subset_left
    -- `x` is the maximum of `F`
    have hxmax := hg F hF x hxF fun w hw hxw =>
      (hmax' w (hFT ▸ ⟨hxw, hw⟩ : w ∈ G.neighborSet x ∩ H).2).lt_of_ne fun h' =>
        hxw.ne (hl h').symm
    -- from every vertex of `F` an increasing path leads to `x`, so `F` is contained in `H`
    have hsub : ∀ v, v ∈ F → v ∈ H := by
      have hwf : WellFounded fun a b : V => l b < l a := by
        have : IsTrans V fun a b => l b < l a := ⟨fun _ _ _ h h' => h'.trans h⟩
        have : Std.Irrefl fun a b : V => l b < l a := ⟨fun _ => lt_irrefl _⟩
        exact Finite.wellFounded_of_trans_of_irrefl _
      intro v
      induction v using hwf.induction with
      | _ v ih =>
        intro hv
        rcases eq_or_ne v x with rfl | hvx
        · exact hx
        obtain ⟨w, hw, hvw, hlt⟩ : ∃ w ∈ F, G.Adj v w ∧ ¬l w < l v := by
          by_contra! hcon
          exact hvx (hl ((hxmax v hv).antisymm (hg F hF v hv hcon x hxF)))
        have hlt' : l v < l w := (not_lt.1 hlt).lt_of_ne fun h' => hvw.ne (hl h')
        by_contra hvH
        exact (hini w (ih w hlt' hw) v hvH hvw.symm).not_gt hlt'
    have hnbr : ∀ v ∈ F, G.neighborSet v ∩ F = G.neighborSet v ∩ H := fun v hv => by
      refine eq_of_subset_of_ncard_le (inter_subset_inter_right _ hsub) ?_ (toFinite _)
      rw [hreg v (hsub v hv) x hx, ← hFT, h.regular F hF x hxF v hv]
    have hFH : F = H := by
      refine Subset.antisymm hsub fun w hw => ?_
      obtain ⟨p⟩ := hconn ⟨x, hx⟩ ⟨w, hw⟩
      have key : ∀ (a b : H), (G.induce H).Walk a b → a.1 ∈ F → b.1 ∈ F := by
        intro a b p
        induction p with
        | nil => exact id
        | cons hab _ ih =>
          exact fun ha => ih (Set.ext_iff.1 (hnbr _ ha) _ |>.2 ⟨hab, Subtype.property _⟩).2
      exact key _ _ p hxF
    exact hFH ▸ hF

end Graph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {P : Set E}

/-- **The faces of a simple polytope in terms of the graph** (G. Kalai): a nonempty set `S` of
vertices is the vertex set of a face of dimension `k` if and only if it induces a connected
`k`-regular subgraph and is an initial set for a good labeling. -/
theorem exists_isFace_iff_of_isSimple (hP : IsPolytope P) (hs : IsSimple P)
    {S : Set (P.extremePoints ℝ)} (hS : S.Nonempty) (k : ℕ) :
    (∃ F, IsFace P F ∧ affineDim F = k ∧ S = Subtype.val ⁻¹' F) ↔
      ((graph P).induce S).Preconnected ∧ (∀ v ∈ S, ((graph P).neighborSet v ∩ S).ncard = k) ∧
        ∃ l : P.extremePoints ℝ → ℝ, Function.Injective l ∧ IsGood (graph P) (faceSystem P) l ∧
          ∀ v ∈ S, ∀ w ∉ S, (graph P).Adj v w → l v < l w := by
  have hfin : Finite (P.extremePoints ℝ) := hP.extremePoints_finite
  have hsys := isSimpleFaceSystem hP hs
  have hdeg : ∀ F, IsFace P F → ∀ v : P.extremePoints ℝ, (v : E) ∈ F →
      ((graph P).neighborSet v ∩ Subtype.val ⁻¹' F).ncard = affineDim F := by
    intro F hF v hv
    have h1 : (graph P).neighborSet v ∩ Subtype.val ⁻¹' F =
        Subtype.val ⁻¹' (neighbors P v ∩ F) := by
      ext w
      exact and_congr_left fun _ => graph_adj_iff_mem_neighbors
    rw [h1, ncard_preimage_of_injective_subset_range Subtype.val_injective,
      hs.ncard_neighbors_face hP hF v.2 hv]
    rw [Subtype.range_coe]
    exact fun w hw => hw.1.1
  constructor
  · rintro ⟨F, hF, rfl, rfl⟩
    obtain ⟨v, hv⟩ := hS
    obtain ⟨h1, -, h3⟩ := (hsys.mem_iff ⟨v, hv⟩).1 ⟨F, hF, ⟨v, hv⟩, rfl⟩
    exact ⟨h1, hdeg F hF, h3⟩
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨F, hF, -, rfl⟩ := (hsys.mem_iff hS).2
      ⟨h1, fun v hv w hw => (h2 v hv).trans (h2 w hw).symm, h3⟩
    obtain ⟨v, hv⟩ := hS
    exact ⟨F, hF, (hdeg F hF v hv).symm.trans (h2 v hv), rfl⟩

end TopComb.Polytopes
