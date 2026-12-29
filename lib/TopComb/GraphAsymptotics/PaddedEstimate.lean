module

public import TopComb.GraphAsymptotics.IteratedConeEstimate
public import TopComb.GraphAsymptotics.PaddedBaseEstimate

/-!
# The growth of the homology for contents with many equal labels

Let `Γ` be a connected graph without vertices of degree two. The homology of the iterated cone of
`Γ` is a letter module. This file contains the dimensions for the contents `paddedContent k α`, in
which all labels except those in `α` are equal, up to `o(k ^ (|α| + Δ^i - 1))`. They follow from the
estimate for a general growth scale. The bounds for the tuples of words and multisets have the
number `Δ^S` of components of the graph exploded at `S` as the exponent. These numbers satisfy the
same monotonicity as the numbers `Λ^S` that are used for the Betti numbers.

## Main results

* `TopComb.Multigraph.maxComponents_lt_of_lt`: the numbers `Δ^q` for `q < i` are smaller than `Δ^i`.
* `TopComb.Multigraph.exists_not_reachable_explode`: if `Δ^S` is maximal for the sets with `i`
  elements, then each vertex in `S` has two half-edges in different components of the graph exploded
  at `S`.
* `TopComb.Multigraph.numWords_add_numSets_starLinksAt_lt`: a link between two such half-edges
  lowers the number of components.
* `TopComb.Multigraph.hasStarBounds_paddedScale`: the bounds for the tuples of words and multisets.
* `TopComb.Multigraph.exists_isLittleO_letterDim_iteratedCone_sub_partCount`: **the dimension of the
  homology of the iterated cone** for contents with many equal labels, up to small functions.

## References

* L. Hainaut, B. Knudsen, N. Wawrykow, *Representation asymptotics in the homology of pure graph
  braid groups*, arXiv:2510.00201, Section 6.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Module Asymptotics Function
open scoped Classical

universe u

namespace TopComb.GraphAsymptotics

/-- Padded bounded dimensions with an exponent `d ≤ d'` are small for the scale `paddedScale` and
the exponent `d'`. -/
theorem HasPaddedDim.hasSmallDim {X : Type u} [Fintype X] {F : Type u} [Field F]
    {M : LetterModule X ℕ F} {d d' : ℕ} (h : HasPaddedDim d M) (hd : d ≤ d') :
    HasSmallDim paddedScale d' M := (IsPaddedBounded.isSmall h).of_le hd

end TopComb.GraphAsymptotics

namespace TopComb.Multigraph

open GraphAsymptotics

variable {V E : Type u} [Fintype V] [Fintype E] {Γ : Multigraph V E}

/-- **The numbers `Δ^q` for `q < i` are smaller than `Δ^i`**, if `Δ^i > 1` and the graph is
connected. -/
theorem maxComponents_lt_of_lt [ConnectedSpace Γ.Realization] {q i : ℕ}
    (hi : 1 < Γ.maxComponents i) (hq : q < i) : Γ.maxComponents q < Γ.maxComponents i := by
  have h1 : i ≤ Γ.essentialVertices.card := by
    by_contra! h
    rw [maxComponents, essentialSets_eq_empty h, Finset.sup_empty] at hi
    exact absurd hi (Nat.not_lt_zero 1)
  obtain ⟨v, hv⟩ := Finset.card_pos.1 ((Nat.zero_le q).trans_lt (hq.trans_le h1))
  exact lt_of_lt_of_forall_lt_succ (by rwa [maxComponents_zero (mem_essentialVertices.1 hv)]) h1
    (fun _ => maxComponents_lt) hq

/-- **Two half-edges in different components.** If `Δ^S = Δ^i > 1` for a set `S` of `i` vertices of
degree at least three, then each vertex `v ∈ S` has two half-edges in different components of the
graph exploded at `S`. Otherwise the explosion at `v` would not change the number of components. -/
theorem exists_not_reachable_explode [ConnectedSpace Γ.Realization]
    (hV : ∀ v, ∃ e b, Γ.ends e b = v) {i : ℕ} (hi : 1 < Γ.maxComponents i) {S : Finset V}
    (hS : S ∈ Γ.essentialSets i) (hmax : Γ.numComponents S = Γ.maxComponents i) {v : V}
    (hv : v ∈ S) : ∃ h h' : E × Bool, Γ.ends h.1 h.2 = v ∧ Γ.ends h'.1 h'.2 = v ∧
      ¬(Γ.explode S).edgeGraph.Reachable h.1 h'.1 := by
  by_contra! H
  obtain ⟨hS', hc⟩ := mem_essentialSets.1 hS
  have h1 : S.erase v ∈ Γ.essentialSets (i - 1) := mem_essentialSets.2
    ⟨fun u hu => hS' u (Finset.mem_of_mem_erase hu), by rw [Finset.card_erase_of_mem hv, hc]⟩
  have hi' : i - 1 < i := by
    have := Finset.card_pos.2 ⟨v, hv⟩
    omega
  have h2 := (numComponents_le_maxComponents h1).trans_lt (maxComponents_lt_of_lt hi hi')
  rw [← hmax, numComponents_eq hV, numComponents_eq hV] at h2
  -- edges connected after the explosion at `S \ {v}` are connected after the explosion at `S`
  have h3 : ∀ e e', (Γ.explode (S.erase v : Finset V)).edgeGraph.Reachable e e' →
      (Γ.explode S).edgeGraph.Reachable e e' := by
    rintro e e' ⟨w⟩
    induction w with
    | nil => exact .rfl
    | @cons a a' _ h4 _ ih =>
      refine .trans ?_ ih
      obtain ⟨-, b, b', h5, h6⟩ := edgeGraph_explode_adj.1 h4
      by_cases h7 : Γ.ends a b = v
      · exact H (a, b) (a', b') h7 (h5.symm.trans h7)
      · exact reachable_explode h5 fun h8 => h6 (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨h7, h8⟩))
  refine h2.not_ge (Nat.card_le_card_of_surjective
    (Quot.map id fun e e' => h3 e e') ?_)
  rintro ⟨e⟩
  exact ⟨Quot.mk _ e, rfl⟩

/-- **One more link lowers the number of components**: let `Q ⊆ S`, and let `h` and `h'` be
half-edges in different components of the graph exploded at `S`. For the links of the graph exploded
at `Q` and one more link between `h` and `h'` the number of classes is smaller than `Δ^S`. -/
theorem numWords_add_numSets_starLinksAt_lt (h2 : ∀ v, Γ.degree v ≠ 2)
    (hV : ∀ v, ∃ e b, Γ.ends e b = v) {Q S : Set V} (hQ : Q ⊆ S) {h h' : E × Bool} (hne : h ≠ h')
    (hr : ¬(Γ.explode S).edgeGraph.Reachable h.1 h'.1) :
    (Γ.starLinksAt Q h h' hne).numWords + (Γ.starLinksAt Q h h' hne).numSets <
      Γ.numComponents S := by
  let A := Γ.starLinksAt Q h h' hne
  let f : (Γ.explode S).edgeGraph.ConnectedComponent → Quot A.Rel := fun q =>
    (Γ.starLinks Q).addLinkMap _ _ _ _ _
      ((starClassEquiv h2 Q).symm (q.map (.ofLE (Γ.edgeGraph_explode_anti hQ))))
  have hf : Surjective f := by
    refine Surjective.comp ?_ ((starClassEquiv h2 Q).symm.surjective.comp
      (SimpleGraph.ConnectedComponent.surjective_map_ofLE _))
    rintro ⟨k⟩
    exact ⟨(Γ.starLinks Q).classOf k, rfl⟩
  have key (x : E × Bool) : f ((Γ.explode S).edgeGraph.connectedComponentMk x.1) =
      A.classOf (Γ.starEnd Q x false).component :=
    congrArg ((Γ.starLinks Q).addLinkMap _ _ _ _ _)
      ((Equiv.symm_apply_eq _).2 (starClassEquiv_starEnd h2 x false).symm)
  have hf' : f ((Γ.explode S).edgeGraph.connectedComponentMk h.1) =
      f ((Γ.explode S).edgeGraph.connectedComponentMk h'.1) :=
    (key h).trans (.trans (Quot.sound ⟨none, rfl, rfl⟩) (key h').symm)
  have := Finite.of_surjective f hf
  have h3 : A.numWords + A.numSets = Nat.card (Quot A.Rel) := by
    rw [add_comm]
    exact Nat.card_sum.symm.trans (Nat.card_congr (Equiv.sumCompl _))
  change A.numWords + A.numSets < _
  rw [h3, numComponents_eq hV]
  refine lt_of_le_of_ne (Nat.card_le_card_of_surjective f hf) fun h4 => hr ?_
  exact SimpleGraph.ConnectedComponent.eq.1
    (((Nat.bijective_iff_surjective_and_card f).2 ⟨hf, h4.symm⟩).1 hf')

variable (F : Type u) [Field F]

/-- **The bounds for the scale of the contents with many equal labels**, with the exponent
`Δ^i - 1`. -/
theorem hasStarBounds_paddedScale [ConnectedSpace Γ.Realization] (h2 : ∀ v, Γ.degree v ≠ 2)
    (hV : ∀ v, ∃ e b, Γ.ends e b = v) {l : List E} (hl : l.Nodup) (hl' : ∀ e, e ∈ l) {i : ℕ}
    (hi : 1 < Γ.maxComponents i) :
    Γ.HasStarBounds F paddedScale i (Γ.maxComponents i - 1) l where
  hasSmallDim_of_card_lt Q hQ hQ' p :=
    (hasPaddedDim_coneTor_star (F := F) hl hl' h2 hV Q p).hasSmallDim
      (Nat.le_sub_one_of_lt ((numComponents_le_maxComponents
        (mem_essentialSets.2 ⟨hQ, rfl⟩)).trans_lt (maxComponents_lt_of_lt hi hQ')))
  hasSmallDim_or_exists S hS v hv := by
    by_cases hmax : Γ.numComponents S = Γ.maxComponents i
    · obtain ⟨h, h', hh, hh', hr⟩ := exists_not_reachable_explode hV hi hS hmax hv
      have hne : h ≠ h' := fun h1 => hr (h1 ▸ .rfl)
      refine .inr ⟨h, h', hh, hh', fun Q hQ _ p => ?_⟩
      rw [← hmax]
      have h3 := numWords_add_numSets_starLinksAt_lt h2 hV (Finset.coe_subset.2 hQ) hne hr
      exact (hasPaddedDim_coneTor_starLinksAt (F := F) hl hl' (Q : Set V) hne p).hasSmallDim
        (Nat.le_sub_one_of_lt h3)
    · exact .inl fun Q hQ p =>
        (hasPaddedDim_coneTor_star (F := F) hl hl' h2 hV Q p).hasSmallDim
          (Nat.le_sub_one_of_lt ((numComponents_mono hV (Finset.coe_subset.2 hQ)).trans_lt
            (lt_of_le_of_ne (numComponents_le_maxComponents hS) hmax)))

/-- **The homology of the iterated cone for the contents with many equal labels.** Let `Γ` be a
connected graph with a vertex of degree at least three and without vertices of degree two, and let
`Δ^i > 1`. The iterated cone is formed for all vertices of the star subdivision except the leaves.
The dimension of its homology in degree `i` is the sum over the sets `S` of `i` vertices of degree
at least three of the numbers `partCount E^S Λ^S c`, to which the operators `(d(w) - 1) σ - 1` for
`w ∈ S` are applied, up to a function whose values at the contents `paddedContent k α` lie in
`o(k ^ (|α| + Δ^i - 1))`. This is the growth in Section 6 of arXiv:2510.00201. -/
theorem exists_isLittleO_letterDim_iteratedCone_sub_partCount (Γ : Multigraph V E)
    [ConnectedSpace Γ.Realization] (hw : ∃ w, 3 ≤ Γ.degree w) (h2 : ∀ v, Γ.degree v ≠ 2) {i : ℕ}
    (hi : 1 < Γ.maxComponents i) :
    ∃ l : List ((E × Bool) × Bool),
      (l.map fun h => Γ.starSubdivision.ends h.1 h.2).Nodup ∧
      (∀ v, v ∈ Γ.starSubdivision.endVertices l ↔ Γ.starSubdivision.degree v ≠ 1) ∧
      (fun c : Multiset ℕ =>
        (letterDim (((iteratedCone (l.map Γ.starSubdivision.vertexDatum)).obj
          ((ChainComplex.single₀ _).obj (edgeWordModule (E × Bool) ℕ F))).homology i) ⟨c⟩ : ℝ) -
        ∑ S ∈ Γ.essentialSets i, multisetShiftFactors (fun w => (Γ.degree w : ℝ) - 1) S
          (fun c => (partCount (Γ.numEssential S) (Γ.numInessential S) c : ℝ)) c)
        =o[paddedScale.filter] paddedScale.scale (Γ.maxComponents i - 1) := by
  obtain ⟨w₀, hw₀⟩ := id hw
  have : Nonempty E := nonempty_edges_of_degree ((Nat.zero_lt_succ 2).trans_le hw₀)
  convert! exists_isLittleO_letterDim_iteratedCone_sub_of_hasStarBounds Γ F hw h2
    (hasStarBounds_paddedScale F h2 (exists_ends_eq (Γ := Γ)) (Finset.nodup_toList _)
      (fun e => Finset.mem_toList.2 (Finset.mem_univ e)) hi)

end TopComb.Multigraph
