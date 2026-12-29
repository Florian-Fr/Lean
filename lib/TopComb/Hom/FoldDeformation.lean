module

public import TopComb.Hom.Fold
public import TopComb.Hom.FoldCells
public import TopComb.Index.HomSpace

/-!
# Folds of graphs: collapses and strong deformation retractions of Hom complexes

Let `G` and `H` be finite graphs, possibly with loops, and let `v` be a vertex of `G` that folds to
`u ≠ v`, that is `N(v) ⊆ N(u)`. Let `i : G - v → G` be the inclusion and `f : G → G - v` the
homomorphism that sends `v` to `u` and fixes the other vertices.

* `collapsesTo_orderComplex_homCell_of_fold`: the barycentric subdivision of `Hom(G, H)` collapses
  to that of `Hom(G - v, H)`. Here `Hom(G - v, H)` is embedded by `f`; its cells are the cells `η` of
  `Hom(G, H)` with `η v = η u` (`IsFold.range_comapEmbedding_retraction`).
* `reflTransGen_elementaryCellCollapse_homCell_of_fold`: the complex `Hom(H, G)` collapses to
  `Hom(H, G - v)` by elementary collapses of its cells, which are products of simplices.
* `homotopicRel_comap_of_fold`, `homotopicRel_map_of_fold`: the maps `i_H : Hom(G, H) → Hom(G - v, H)`
  and `f^H : Hom(H, G) → Hom(H, G - v)` are strong deformation retractions. In the realizations as
  spaces of families of probability vectors the homotopies move along segments
  (`HomComplex.HomSp.homotopicRel_of_joined`).

The collapses use closure operators; see `TopComb.Nerve.collapsesTo_range_of_descending` for the
theorem that `Δ(P)` collapses to `Δ(φ(P))` for a closure operator `φ` on a finite poset `P`.

## References

* D. N. Kozlov, *A simple proof for folds on both sides in complexes of graph homomorphisms*, Proc.
  Amer. Math. Soc. 134 (2006), 1265–1270, arXiv:math/0408262.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex TauCeti.AbstractSimplicialComplex

namespace TopComb

open Nerve ProductComplex

/-! ### Homotopies along segments relative to a set -/

namespace HomComplex.HomSp

variable {V W : Type} [Fintype W] {r : V → V → Prop} {s : W → W → Prop}

/-- **Homotopies along segments, relative to the set where the maps agree.** Let `f` and `g` be maps
to `Hom(r, s)` such that for every point `x` and all related `a`, `b` the union of the supports of
`f(x)_a` and `g(x)_a` is completely joined to the union of the supports of `f(x)_b` and `g(x)_b`.
Then `f` and `g` are homotopic relative to every set on which they agree. -/
theorem homotopicRel_of_joined {X : Type*} [TopologicalSpace X] (f g : C(X, HomSp r s))
    (h : ∀ x a b, r a b → ∀ u w, ((f x).pt a u ≠ 0 ∨ (g x).pt a u ≠ 0) →
      ((f x).pt b w ≠ 0 ∨ (g x).pt b w ≠ 0) → s u w) {S : Set X} (hS : Set.EqOn f g S) :
    f.HomotopicRel g S := by
  have hsupp (t : unitInterval) (x : X) (v : V) (w : W)
      (hw : (1 - (t : ℝ)) * (f x).pt v w + t * (g x).pt v w ≠ 0) :
      (f x).pt v w ≠ 0 ∨ (g x).pt v w ≠ 0 := by
    by_contra! hc
    exact hw (by simp [hc.1, hc.2])
  refine ⟨⟨⟨⟨fun z => mk (fun v w => (1 - (z.1 : ℝ)) * (f z.2).pt v w + z.1 * (g z.2).pt v w)
    ⟨fun v w => ?_, fun v => ?_, fun a b hab u w hu hw => ?_⟩, ?_⟩, fun x => ?_, fun x => ?_⟩,
      fun t x hx => ?_⟩⟩
  · exact add_nonneg (mul_nonneg (sub_nonneg.mpr z.1.2.2) (pt_nonneg _ _ _))
      (mul_nonneg z.1.2.1 (pt_nonneg _ _ _))
  · rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_pt, sum_pt]
    ring
  · exact h _ _ _ hab _ _ (hsupp _ _ _ _ hu) (hsupp _ _ _ _ hw)
  · refine continuous_of_continuous_pt (continuous_pi fun v => continuous_pi fun w => ?_)
    have ht : Continuous fun z : unitInterval × X => (z.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    have hf : Continuous fun z : unitInterval × X => (f z.2).pt v w :=
      (continuous_apply w).comp ((continuous_pt_apply v).comp (f.continuous.comp continuous_snd))
    have hg : Continuous fun z : unitInterval × X => (g z.2).pt v w :=
      (continuous_apply w).comp ((continuous_pt_apply v).comp (g.continuous.comp continuous_snd))
    exact ((continuous_const.sub ht).mul hf).add (ht.mul hg)
  · exact ext (by funext v w; simp)
  · exact ext (by funext v w; simp)
  · refine ext (funext fun v => funext fun w => ?_)
    change (1 - (t : ℝ)) * (f x).pt v w + t * (g x).pt v w = (f x).pt v w
    rw [← hS hx]
    ring

end HomComplex.HomSp

/-! ### Strong deformation retractions -/

namespace FoldRetraction

open HomComplex

variable {V V' W : Type} {r : V → V → Prop} {r' : V' → V' → Prop} {i : r' →r r} {f : r →r r'}

/-- **The restriction to a fold in the first argument** is a strong deformation retraction: it is a
left inverse of the embedding `Hom(r', s) → Hom(r, s)` induced by `f`, and the composition in the
other order is homotopic to the identity relative to the image of the embedding. -/
theorem homotopicRel_comap [Fintype W] (h : FoldRetraction i f) (s : W → W → Prop) :
    (HomSp.comap (s := s) i).comp (HomSp.comap f) = ContinuousMap.id _ ∧
      (ContinuousMap.id (HomSp r s)).HomotopicRel ((HomSp.comap f).comp (HomSp.comap i))
        (Set.range (HomSp.comap (s := s) f)) := by
  have h₁ (x : HomSp r' s) : HomSp.comap i (HomSp.comap f x) = x :=
    HomSp.ext (funext fun a => congrArg x.pt (h.left_inv a))
  refine ⟨ContinuousMap.ext h₁, HomSp.homotopicRel_of_joined _ _ ?_ ?_⟩
  · rintro x a b hab u w (hu | hu) (hw | hw)
    · exact x.rel hab hu hw
    · exact x.rel (h.rel_right _ _ hab) hu hw
    · exact x.rel (h.rel_left _ _ hab) hu hw
    · exact x.rel (h.rel hab) hu hw
  · rintro _ ⟨x, rfl⟩
    exact (congrArg (HomSp.comap f) (h₁ x)).symm

/-- The support of a vector that is pushed forward is the image of the support. -/
private theorem exists_of_push_ne_zero {W W' : Type} [Fintype W] [DecidableEq W'] {f : W → W'}
    {y : W → ℝ} {w' : W'} (h : HomK.push f y w' ≠ 0) : ∃ w, f w = w' ∧ y w ≠ 0 := by
  obtain ⟨w, hw, hy⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨w, (mem_filter.1 hw).2, hy⟩

/-- Vectors are pushed forward by a composition in two steps. -/
private theorem push_push {W W' W'' : Type} [Fintype W] [Fintype W'] [DecidableEq W']
    [DecidableEq W''] (g : W' → W'') (f : W → W') (y : W → ℝ) :
    HomK.push g (HomK.push f y) = HomK.push (g ∘ f) y := by
  funext w
  simp only [HomK.push]
  rw [← sum_fiberwise_of_maps_to (s := univ.filter fun a => (g ∘ f) a = w)
    (t := univ.filter fun b => g b = w) (g := f) (fun a ha => by simpa using ha)]
  refine sum_congr rfl fun b hb => sum_congr ?_ fun _ _ => rfl
  ext a
  simp only [mem_filter, mem_univ, true_and, Function.comp_apply] at hb ⊢
  exact ⟨fun h => ⟨h ▸ hb, h⟩, fun h => h.2⟩

/-- **The map to a fold in the second argument** is a strong deformation retraction: the map
`Hom(s, r) → Hom(s, r')` induced by `f` is a left inverse of the embedding induced by `i`, and the
composition in the other order is homotopic to the identity relative to the image of the
embedding. -/
theorem homotopicRel_map [Fintype V] [Fintype V'] [DecidableEq V] [DecidableEq V']
    (h : FoldRetraction i f) (s : W → W → Prop) :
    (HomSp.map (r := s) f).comp (HomSp.map i) = ContinuousMap.id _ ∧
      (ContinuousMap.id (HomSp s r)).HomotopicRel ((HomSp.map i).comp (HomSp.map f))
        (Set.range (HomSp.map (r := s) i)) := by
  have h₁ (x : HomSp s r') : HomSp.map f (HomSp.map i x) = x := by
    refine HomSp.ext (funext fun a => ?_)
    rw [HomSp.pt_map, HomSp.pt_map, push_push, show f ∘ i = id from funext h.left_inv]
    funext w
    exact (sum_filter _ _).trans (by simp)
  refine ⟨ContinuousMap.ext h₁, HomSp.homotopicRel_of_joined _ _ ?_ ?_⟩
  · have key (x : HomSp s r) {a : W} {w : V}
        (hw : (HomSp.map i (HomSp.map f x)).pt a w ≠ 0) : ∃ w', i (f w') = w ∧ x.pt a w' ≠ 0 := by
      rw [HomSp.pt_map, HomSp.pt_map, push_push] at hw
      exact exists_of_push_ne_zero hw
    rintro x a b hab u w (hu | hu) (hw | hw)
    · exact x.rel hab hu hw
    · obtain ⟨w', rfl, hw'⟩ := key x hw
      exact h.rel_right _ _ (x.rel hab hu hw')
    · obtain ⟨u', rfl, hu'⟩ := key x hu
      exact h.rel_left _ _ (x.rel hab hu' hw)
    · obtain ⟨w', rfl, hw'⟩ := key x hw
      obtain ⟨u', rfl, hu'⟩ := key x hu
      exact h.rel (x.rel hab hu' hw')
  · rintro _ ⟨x, rfl⟩
    exact (congrArg (HomSp.map i) (h₁ x)).symm

end FoldRetraction

/-! ### The cells of the smaller complexes -/

namespace IsFold

variable {V W : Type*} {r : V → V → Prop} {u v : V}

/-- The retraction of a graph on a fold is surjective. -/
theorem retraction_surjective (h : IsFold r u v) : Function.Surjective h.retraction :=
  h.foldRetraction.surjective

/-- The cells of `Hom(G, H)` that come from cells of `Hom(G - v, H)` are the cells `η` with
`η v = η u`. -/
theorem range_comapEmbedding_retraction (h : IsFold r u v) (s : W → W → Prop) :
    Set.range (HomCell.comapEmbedding h.retraction h.retraction_surjective s) =
      {η | η.1 v = η.1 u} := by
  have hu : (h.retraction u).1 = u := h.coe_retraction_of_ne h.ne
  have hv : (h.retraction v).1 = u := h.coe_retraction_self
  ext η
  constructor
  · rintro ⟨θ, rfl⟩
    exact congrArg θ.1 (Subtype.ext (hv.trans hu.symm))
  · intro hη
    refine ⟨HomCell.comap (inducedRel.val r {v}ᶜ) η, Subtype.ext (funext fun x => ?_)⟩
    change η.1 (h.retraction x).1 = η.1 x
    by_cases hx : x = v
    · subst hx
      rw [hv]
      exact hη.symm
    · rw [h.coe_retraction_of_ne hx]

end IsFold

/-! ### Graphs -/

section Graphs

/-- **Folds in the first argument** (Theorem 3.3 of D. N. Kozlov, arXiv:math/0408262, first part).
Let `G` and `H` be finite graphs, possibly with loops, and let `u ≠ v` be vertices of `G` with
`N(v) ⊆ N(u)`. Then the barycentric subdivision of `Hom(G, H)` collapses to the barycentric
subdivision of `Hom(G - v, H)`, which is embedded in it as the full subcomplex on the cells `η` with
`η v = η u`. -/
theorem collapsesTo_orderComplex_homCell_of_fold {V W : Type*} [Finite V] [Finite W]
    (G : LoopGraph V) (H : LoopGraph W) {u v : V} (huv : u ≠ v)
    (hN : ∀ w, G.Adj v w → G.Adj u w) :
    ∃ e : HomCell (G.induce {v}ᶜ).Adj H.Adj ↪o HomCell G.Adj H.Adj,
      (∀ η, (e η).1 v = η.1 ⟨u, huv⟩ ∧ ∀ x : ({v}ᶜ : Set V), (e η).1 x = η.1 x) ∧
      Set.range e = {η | η.1 v = η.1 u} ∧
      CollapsesTo (orderComplex (HomCell G.Adj H.Adj)).toPreAbstractSimplicialComplex
        (fullSub (orderComplex (HomCell G.Adj H.Adj)).toPreAbstractSimplicialComplex
          (Set.range e)) := by
  have h : IsFold G.Adj u v := isFold_iff_of_symm.2 ⟨huv, hN⟩
  refine ⟨HomCell.comapEmbedding h.retraction h.retraction_surjective H.Adj, fun η => ⟨?_, ?_⟩,
    h.range_comapEmbedding_retraction H.Adj, (h.foldRetraction.closureRetraction_comap
      H.Adj).collapsesTo⟩
  · exact congrArg η.1 (Subtype.ext h.coe_retraction_self)
  · exact fun x => congrArg η.1 (Subtype.ext (h.coe_retraction_of_ne x.2))

/-- **Folds in the second argument** (Theorem 3.3 of D. N. Kozlov, arXiv:math/0408262, second part).
Let `G` and `H` be finite graphs, possibly with loops, and let `u ≠ v` be vertices of `G` with
`N(v) ⊆ N(u)`. Then the complex `Hom(H, G)` of products of simplices collapses, by elementary
collapses of cells, to the subcomplex `Hom(H, G - v)`. -/
theorem reflTransGen_elementaryCellCollapse_homCell_of_fold {V W : Type*} [Finite V] [Finite W]
    [DecidableEq V] (G : LoopGraph V) (H : LoopGraph W) {u v : V} (huv : u ≠ v)
    (hN : ∀ w, G.Adj v w → G.Adj u w) :
    Relation.ReflTransGen ElementaryCellCollapse
      (homCells H.Adj G.Adj : Set (W → NonemptyFinset V))
      (Set.range fun η : HomCell H.Adj (G.induce {v}ᶜ).Adj =>
        (HomCell.map (inducedRel.val G.Adj {v}ᶜ) η).1) := by
  have h : IsFold G.Adj u v := isFold_iff_of_symm.2 ⟨huv, hN⟩
  exact setOf_forall_notMem_homCells H.Adj G.Adj v ▸
    h.reflTransGen_elementaryCellCollapse_homCells H.Adj

variable {V W : Type} (G : LoopGraph V) (H : LoopGraph W) {u v : V}

open HomComplex

/-- **Strong deformation retractions in the first argument** (Theorem 3.3 of D. N. Kozlov,
arXiv:math/0408262, last part). Let `v` fold to `u` in `G`, and let `i : G - v → G` be the inclusion
and `f : G → G - v` the folding homomorphism. The map `i_H : Hom(G, H) → Hom(G - v, H)`, the
restriction, is a strong deformation retraction for the embedding induced by `f`. -/
theorem homotopicRel_comap_of_fold [Fintype W] (h : IsFold G.Adj u v) :
    (HomSp.comap (s := H.Adj) (inducedRel.val G.Adj {v}ᶜ)).comp (HomSp.comap h.retraction) =
        ContinuousMap.id _ ∧
      (ContinuousMap.id (HomSp G.Adj H.Adj)).HomotopicRel
        ((HomSp.comap h.retraction).comp (HomSp.comap (inducedRel.val G.Adj {v}ᶜ)))
        (Set.range (HomSp.comap (s := H.Adj) h.retraction)) :=
  h.foldRetraction.homotopicRel_comap H.Adj

/-- **Strong deformation retractions in the second argument** (Theorem 3.3 of D. N. Kozlov,
arXiv:math/0408262, last part). Let `v` fold to `u` in `G`, and let `i : G - v → G` be the inclusion
and `f : G → G - v` the folding homomorphism. The map `f^H : Hom(H, G) → Hom(H, G - v)` is a strong
deformation retraction for the embedding induced by `i`. -/
theorem homotopicRel_map_of_fold [Fintype V] [DecidableEq V] (h : IsFold G.Adj u v) :
    (HomSp.map (r := H.Adj) h.retraction).comp (HomSp.map (inducedRel.val G.Adj {v}ᶜ)) =
        ContinuousMap.id _ ∧
      (ContinuousMap.id (HomSp H.Adj G.Adj)).HomotopicRel
        ((HomSp.map (inducedRel.val G.Adj {v}ᶜ)).comp (HomSp.map h.retraction))
        (Set.range (HomSp.map (r := H.Adj) (inducedRel.val G.Adj {v}ᶜ))) :=
  h.foldRetraction.homotopicRel_map H.Adj

end Graphs

end TopComb
