module

public import TopComb.Graph.Fold
public import TopComb.Hom.Cells
public import TopComb.Nerve.RetractionCollapse

/-!
# Folds and Hom complexes

Let `i : r' →r r` and `f : r →r r'` be the inclusion and the retraction of a fold, or more generally
a `FoldRetraction`. Then `Hom(r, s)` and `Hom(s, r)` are compared with `Hom(r', s)` and `Hom(s, r')`
by closure operators on the posets of cells, for every relation `s`:

* `FoldRetraction.closureRetraction_comap`: the restriction `Hom(r, s) → Hom(r', s)` is a left
  inverse of the embedding `Hom(r', s) → Hom(r, s)` induced by `f`. The composition is that of the
  ascending operator `η ↦ (x ↦ η x ∪ η (i (f x)))` and a descending one.
* `FoldRetraction.closureRetraction_map`: the map `Hom(s, r) → Hom(s, r')` induced by `f` is a left
  inverse of the embedding induced by `i`. The composition is that of the ascending operator
  `η ↦ (x ↦ η x ∪ i (f (η x)))` and a descending one.

So the order complexes collapse if all sets are finite, and there are homotopy equivalences in
general (`TopComb.Nerve.ClosureRetraction`). The same is stated for sequences of folds
(`FoldsTo.exists_retraction_comap`, `FoldsTo.exists_retraction_map`).

The collapse of `Hom(s, r)` on the level of cells is in `TopComb.Hom.FoldCells`.

**Complements of forests.** For a finite forest `F` with complement `Fᶜ`, the complex `Hom(Fᶜ, s)`
has the simple homotopy type of `Hom(K_m, s)`, where `m` is the maximal size of an independent set
of `F` (`HomCell.sameSimpleHomotopyType_compl_of_isAcyclic`).

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Section 18.5, pp. 323–325.
-/

@[expose] public section

open Finset AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti.AbstractSimplicialComplex
open scoped ContinuousMap

namespace TopComb

open Nerve ProductComplex

variable {V V' W W' : Type*} {r : V → V → Prop} {r' : V' → V' → Prop} {s : W → W → Prop}
  {s' : W' → W' → Prop}

namespace HomCell

/-! ### Embeddings of posets of cells -/

/-- A surjective homomorphism of the first argument induces an embedding of posets of cells. -/
def comapEmbedding (f : r →r r') (hf : Function.Surjective f) (s : W → W → Prop) :
    HomCell r' s ↪o HomCell r s :=
  OrderEmbedding.ofMapLEIff (comap f) fun _ _ =>
    ⟨fun h v => by obtain ⟨x, rfl⟩ := hf v; exact h x, fun h x => h (f x)⟩

@[simp] theorem comapEmbedding_apply (f : r →r r') (hf : Function.Surjective f) (η : HomCell r' s) :
    comapEmbedding f hf s η = comap f η := rfl

/-- An injective homomorphism of the second argument induces an embedding of posets of cells. -/
def mapEmbedding [DecidableEq W'] (r : V → V → Prop) (i : s →r s') (hi : Function.Injective i) :
    HomCell r s ↪o HomCell r s' :=
  OrderEmbedding.ofMapLEIff (map i) fun _ _ =>
    ⟨fun h v => (image_subset_image_iff hi).1 (h v), fun h => (map i).monotone h⟩

theorem mapEmbedding_trans [DecidableEq W'] [DecidableEq V'] {r : V → V → Prop} {t : V' → V' → Prop}
    (g : s →r s') (hg : Function.Injective g) (i : s' →r t) (hi : Function.Injective i) :
    (mapEmbedding r g hg).trans (mapEmbedding r i hi) =
      mapEmbedding r (i.comp g) (hi.comp hg) :=
  DFunLike.ext _ _ fun η => (DFunLike.congr_fun (map_comp i g) η).symm

@[simp] theorem mapEmbedding_apply [DecidableEq W'] (i : s →r s') (hi : Function.Injective i)
    (η : HomCell r s) : mapEmbedding r i hi η = map i η := rfl

end HomCell

/-! ### Retractions on folds -/

namespace FoldRetraction

variable {i : r' →r r} {f : r →r r'}

theorem injective (h : FoldRetraction i f) : Function.Injective i :=
  Function.LeftInverse.injective h.left_inv

theorem surjective (h : FoldRetraction i f) : Function.Surjective f :=
  Function.RightInverse.surjective h.left_inv

theorem rel (h : FoldRetraction i f) {a b : V} (hab : r a b) : r (i (f a)) (i (f b)) :=
  h.rel_right _ _ (h.rel_left _ _ hab)

/-- **Folds in the first argument.** The restriction `Hom(r, s) → Hom(r', s)` is a left inverse of
the embedding induced by the retraction, and the composition in the other order lies below the
ascending closure operator that adds `η (i (f x))` to the set `η x`. -/
theorem closureRetraction_comap (h : FoldRetraction i f) (s : W → W → Prop) :
    ClosureRetraction (HomCell.comapEmbedding f h.surjective s) (HomCell.comap i) := by
  classical
  refine ⟨fun η => Subtype.ext <| funext fun x => congrArg η.1 (h.left_inv x),
    ⟨fun η => ⟨fun x => ⟨(η.1 x).1 ∪ (η.1 (i (f x))).1, (η.1 x).2.mono subset_union_left⟩, ?_⟩,
      fun η θ hηθ x => union_subset_union (hηθ x) (hηθ (i (f x)))⟩,
    fun η x => subset_union_left, fun η => ?_, fun η x => subset_union_right, fun η => ?_⟩
  · intro a b hab u hu w hw
    rcases mem_union.1 hu with hu | hu <;> rcases mem_union.1 hw with hw | hw
    · exact η.2 _ _ hab u hu w hw
    · exact η.2 _ _ (h.rel_right _ _ hab) u hu w hw
    · exact η.2 _ _ (h.rel_left _ _ hab) u hu w hw
    · exact η.2 _ _ (h.rel hab) u hu w hw
  · refine Subtype.ext <| funext fun x => Subtype.ext ?_
    change (_ ∪ _) ∪ ((η.1 (i (f x))).1 ∪ (η.1 (i (f (i (f x))))).1) = _
    rw [h.left_inv, union_self, union_assoc, union_self]
    rfl
  · refine Subtype.ext <| funext fun x => Subtype.ext ?_
    change (η.1 (f x)).1 ∪ (η.1 (f (i (f x)))).1 = (η.1 (f x)).1
    rw [h.left_inv, union_self]

/-- **Folds in the second argument.** The map `Hom(s, r) → Hom(s, r')` induced by the retraction is
a left inverse of the embedding induced by the inclusion, and the composition in the other order
lies below the ascending closure operator that adds the image `i (f (η x))` to the set `η x`. -/
theorem closureRetraction_map [DecidableEq V] [DecidableEq V'] (h : FoldRetraction i f)
    (s : W → W → Prop) :
    ClosureRetraction (HomCell.mapEmbedding s i h.injective) (HomCell.map f) := by
  have himage (A : Finset V') : (A.image i).image f = A := by
    rw [image_image, show f ∘ i = id from funext h.left_inv, image_id]
  refine ⟨fun η => Subtype.ext <| funext fun x => Subtype.ext (himage _),
    ⟨fun η => ⟨fun x => ⟨(η.1 x).1 ∪ ((η.1 x).1.image f).image i,
        (η.1 x).2.mono subset_union_left⟩, ?_⟩,
      fun η θ hηθ x =>
        union_subset_union (hηθ x) (image_subset_image (image_subset_image (hηθ x)))⟩,
    fun η x => subset_union_left, fun η => ?_, fun η x => subset_union_right, fun η => ?_⟩
  · intro a b hab u hu w hw
    have key {c : W} {z : V} (hz : z ∈ ((η.1 c).1.image f).image i) :
        ∃ z' ∈ (η.1 c).1, i (f z') = z := by
      simpa using hz
    rcases mem_union.1 hu with hu | hu <;> rcases mem_union.1 hw with hw | hw
    · exact η.2 _ _ hab u hu w hw
    · obtain ⟨w', hw', rfl⟩ := key hw
      exact h.rel_right _ _ (η.2 _ _ hab u hu w' hw')
    · obtain ⟨u', hu', rfl⟩ := key hu
      exact h.rel_left _ _ (η.2 _ _ hab u' hu' w hw)
    · obtain ⟨w', hw', rfl⟩ := key hw
      obtain ⟨u', hu', rfl⟩ := key hu
      exact h.rel (η.2 _ _ hab u' hu' w' hw')
  · refine Subtype.ext <| funext fun x => Subtype.ext ?_
    change (_ ∪ _) ∪ (((η.1 x).1 ∪ ((η.1 x).1.image f).image i).image f).image i = _
    rw [image_union, himage, union_self, union_assoc, union_self]
    rfl
  · refine Subtype.ext <| funext fun x => Subtype.ext ?_
    change (η.1 x).1.image i ∪ (((η.1 x).1.image i).image f).image i = (η.1 x).1.image i
    rw [himage, union_self]

end FoldRetraction

/-! ### Sequences of folds -/

namespace FoldsTo

variable {S T : Set V}

/-- **Sequences of folds in the first argument.** There is a retraction `f` of the graph induced by
`S` onto that induced by `T` such that the restriction `Hom(r|S, s) → Hom(r|T, s)` and the embedding
induced by `f` are inverse homotopy equivalences of order complexes; if there are finitely many
cells, the order complex of `Hom(r|S, s)` collapses to the embedded copy of that of
`Hom(r|T, s)`. -/
theorem exists_retraction_comap (h : FoldsTo r S T) (s : W → W → Prop) :
    ∃ (f : inducedRel r S →r inducedRel r T) (hf : Function.Surjective f),
      (∀ x, f (inducedRel.incl r h.subset x) = x) ∧
      HomotopyRetraction (HomCell.comapEmbedding f hf s)
        (HomCell.comap (inducedRel.incl r h.subset)) ∧
      (Finite (HomCell (inducedRel r S) s) → CollapseRetraction (HomCell.comapEmbedding f hf s)
        (HomCell.comap (inducedRel.incl r h.subset))) := by
  induction h with
  | refl =>
    exact ⟨RelHom.id _, Function.surjective_id, fun _ => rfl,
      HomotopyRetraction.of_orderIso (OrderIso.refl (HomCell (inducedRel r S) s)),
      fun _ => CollapseRetraction.of_orderIso (OrderIso.refl (HomCell (inducedRel r S) s))⟩
  | tail _ hstep ih =>
    obtain ⟨f, hf, hid, hhom, hcol⟩ := ih
    obtain ⟨g, hg⟩ := hstep.exists_retraction
    refine ⟨g.comp f, hg.surjective.comp hf, fun x => ?_, ?_, fun hfin => ?_⟩
    · exact (congrArg g (hid _)).trans (hg.left_inv x)
    · exact hhom.trans (hg.closureRetraction_comap s).homotopyRetraction
    · have := Finite.of_injective _ (HomCell.comapEmbedding f hf s).injective
      exact (hcol hfin).trans (hg.closureRetraction_comap s).collapseRetraction

/-- **Sequences of folds in the second argument.** There is a retraction `f` of the graph induced by
`S` onto that induced by `T` such that the inclusion `Hom(s, r|T) → Hom(s, r|S)` and the map induced
by `f` are inverse homotopy equivalences of order complexes; if there are finitely many cells, the
order complex of `Hom(s, r|S)` collapses to that of `Hom(s, r|T)`. -/
theorem exists_retraction_map [DecidableEq V] (h : FoldsTo r S T) (s : W → W → Prop) :
    ∃ f : inducedRel r S →r inducedRel r T, (∀ x, f (inducedRel.incl r h.subset x) = x) ∧
      HomotopyRetraction (HomCell.mapEmbedding s (inducedRel.incl r h.subset)
        (inducedRel.incl_injective h.subset)) (HomCell.map f) ∧
      (Finite (HomCell s (inducedRel r S)) →
        CollapseRetraction (HomCell.mapEmbedding s (inducedRel.incl r h.subset)
          (inducedRel.incl_injective h.subset)) (HomCell.map f)) := by
  induction h with
  | refl =>
    have h₁ : HomCell.mapEmbedding s (inducedRel.incl r (Set.Subset.refl S))
        (inducedRel.incl_injective _) =
          (OrderIso.refl (HomCell s (inducedRel r S))).toOrderEmbedding :=
      DFunLike.ext _ _ fun η => DFunLike.congr_fun (HomCell.map_id (r := s)) η
    have h₂ : HomCell.map (r := s) (RelHom.id (inducedRel r S)) =
        ((OrderIso.refl (HomCell s (inducedRel r S))).symm :
          HomCell s (inducedRel r S) →o HomCell s (inducedRel r S)) := HomCell.map_id.trans rfl
    refine ⟨RelHom.id _, fun _ => rfl, ?_⟩
    rw [h₂]
    change HomotopyRetraction (HomCell.mapEmbedding s (inducedRel.incl r (Set.Subset.refl S))
      (inducedRel.incl_injective _)) _ ∧ (_ → CollapseRetraction (HomCell.mapEmbedding s
        (inducedRel.incl r (Set.Subset.refl S)) (inducedRel.incl_injective _)) _)
    rw [h₁]
    exact ⟨.of_orderIso _, fun _ => .of_orderIso _⟩
  | tail hS hstep ih =>
    obtain ⟨f, hid, hhom, hcol⟩ := ih
    obtain ⟨g, hg⟩ := hstep.exists_retraction
    have h₁ := HomCell.mapEmbedding_trans (r := s) (inducedRel.incl r hstep.subset)
      (inducedRel.incl_injective _) (inducedRel.incl r (FoldsTo.subset hS))
      (inducedRel.incl_injective _)
    refine ⟨g.comp f, fun x => (congrArg g (hid _)).trans (hg.left_inv x), ?_, fun hfin => ?_⟩
    · have := hhom.trans (hg.closureRetraction_map s).homotopyRetraction
      rw [h₁, ← HomCell.map_comp] at this
      exact this
    · have hfin' := Finite.of_injective _ (HomCell.mapEmbedding s
        (inducedRel.incl r (FoldsTo.subset hS)) (inducedRel.incl_injective _)).injective
      have := (hcol hfin).trans (hg.closureRetraction_map s).collapseRetraction
      rw [h₁, ← HomCell.map_comp] at this
      exact this

end FoldsTo

/-! ### Complements of forests -/

namespace HomCell

/-- The Hom complexes of the graph induced on a set `I` with `m` elements that are pairwise adjacent
are those of the complete graph `K_m`. -/
theorem nonempty_iso_of_isNClique {G : SimpleGraph V} {m : ℕ} {I : Finset V} (hI : G.IsNClique m I)
    (s : W → W → Prop) :
    Nonempty (HomCell (inducedRel G.Adj (I : Set V)) s ≃o
      HomCell (⊤ : SimpleGraph (Fin m)).Adj s) := by
  classical
  let e : (I : Set V) ≃ Fin m := I.equivFinOfCardEq hI.card_eq
  refine ⟨congr ⟨e, ?_⟩ (RelIso.refl s)⟩
  intro a b
  rw [SimpleGraph.top_adj, e.injective.ne_iff]
  exact ⟨fun h => hI.isClique a.2 b.2 fun h' => h (Subtype.ext h'), fun h h' => h.ne (h' ▸ rfl)⟩

/-- **Complements of forests, finite case.** If `F` is a finite forest and `m` the maximal size of
an independent set of `F`, then `Hom(Fᶜ, s)` and `Hom(K_m, s)` have the same simple homotopy type.
-/
theorem sameSimpleHomotopyType_compl_of_isAcyclic [Finite V] [Finite W] {F : SimpleGraph V}
    (hF : F.IsAcyclic) (s : W → W → Prop) :
    SameSimpleHomotopyType (orderComplex (HomCell Fᶜ.Adj s)).toPreAbstractSimplicialComplex
      (orderComplex
        (HomCell (⊤ : SimpleGraph (Fin F.indepNum)).Adj s)).toPreAbstractSimplicialComplex := by
  classical
  obtain ⟨I, hI, hfold⟩ := exists_foldsTo_compl_of_isAcyclic hF
  obtain ⟨f, hf, -, -, hcol⟩ := hfold.exists_retraction_comap s
  obtain ⟨e⟩ := nonempty_iso_of_isNClique ((SimpleGraph.isNClique_compl F).2 hI) s
  exact ((sameSimpleHomotopyType_orderComplex_of_orderIso
    (congr (inducedRel.univIso Fᶜ.Adj) (RelIso.refl s))).symm.trans
      (hcol inferInstance).sameSimpleHomotopyType).trans
        (sameSimpleHomotopyType_orderComplex_of_orderIso e)

/-- **Complements of forests.** If `F` is a finite forest, `m` the maximal size of an independent
set of `F` and `s` any relation, on a finite or infinite set, then `Hom(Fᶜ, s)` and `Hom(K_m, s)`
are homotopy equivalent. -/
theorem nonempty_homotopyEquiv_compl_of_isAcyclic [Finite V] {F : SimpleGraph V}
    (hF : F.IsAcyclic) (s : W → W → Prop) :
    Nonempty ((orderComplex (HomCell Fᶜ.Adj s)).Realization ≃ₕ
      (orderComplex (HomCell (⊤ : SimpleGraph (Fin F.indepNum)).Adj s)).Realization) := by
  classical
  obtain ⟨I, hI, hfold⟩ := exists_foldsTo_compl_of_isAcyclic hF
  obtain ⟨f, hf, -, hhom, -⟩ := hfold.exists_retraction_comap s
  obtain ⟨e⟩ := nonempty_iso_of_isNClique ((SimpleGraph.isNClique_compl F).2 hI) s
  exact ⟨((HomotopyRetraction.of_orderIso
    (congr (inducedRel.univIso Fᶜ.Adj) (RelIso.refl s))).homotopyEquiv.trans
      hhom.homotopyEquiv).trans (HomotopyRetraction.of_orderIso e).homotopyEquiv.symm⟩

end HomCell

end TopComb
