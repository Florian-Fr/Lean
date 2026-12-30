module

public import TopComb.MetricThickening.Vietoris.Complexes
public import TopComb.Persistence.CorrespondenceInterleaving
public import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence

/-!
# Homotopy interleavings, and the Vietoris–Rips filtrations of a metric space

A filtered space is a functor from `ℝ`, or from an ordered commutative monoid, to topological
spaces. Two filtered spaces are weakly equivalent (`WeaklyEquivalent`) if they are connected by a
zigzag of natural transformations that are weak homotopy equivalences at every scale. They are
`δ`-homotopy interleaved (`HomotopyInterleaved`) if they are weakly equivalent to filtered spaces
that are `δ`-interleaved. This is the definition of A. Blumberg and M. Lesnick, *Universality of
the homotopy interleaving distance*, arXiv:1705.01690.

For a metric space `X` the Vietoris–Rips complexes `VR_<(X; r)`, with the weak topology, and their
metric thickenings are filtered spaces with `r` in `ℝ` (`vietorisRipsFiltration`,
`vietorisRipsThickeningFiltration`). Both are empty at the scales `r ≤ 0`. The natural bijections
form a natural transformation from the first filtration to the second one
(`vietorisRipsComparison`), and it is a homotopy equivalence at every scale
(`exists_homotopyEquiv_vietorisRipsComparison`). So for every metric space the two filtrations are
`0`-homotopy interleaved (`homotopyInterleaved_vietorisRips`).
-/

@[expose] public section

noncomputable section

open CategoryTheory PaperLib.CategoryTheory AbstractSimplicialComplex TopComb.Persistence
open scoped Classical ContinuousMap

universe u v

namespace TopComb

section Interleaved

variable {P : Type v} [Preorder P]

/-- Two filtered spaces are weakly equivalent if they are connected by a zigzag of natural
transformations whose components are weak homotopy equivalences. -/
def WeaklyEquivalent (F G : P ⥤ TopCat.{u}) : Prop :=
  Relation.EqvGen (fun F G : P ⥤ TopCat.{u} =>
    ∃ η : F ⟶ G, ∀ p, (η.app p).hom.IsWeakHomotopyEquivalence) F G

theorem WeaklyEquivalent.refl (F : P ⥤ TopCat.{u}) : WeaklyEquivalent F F :=
  Relation.EqvGen.refl F

theorem WeaklyEquivalent.symm {F G : P ⥤ TopCat.{u}} (h : WeaklyEquivalent F G) :
    WeaklyEquivalent G F :=
  Relation.EqvGen.symm _ _ h

theorem WeaklyEquivalent.trans {F G H : P ⥤ TopCat.{u}} (h : WeaklyEquivalent F G)
    (h' : WeaklyEquivalent G H) : WeaklyEquivalent F H :=
  Relation.EqvGen.trans _ _ _ h h'

theorem WeaklyEquivalent.of_natTrans {F G : P ⥤ TopCat.{u}} (η : F ⟶ G)
    (h : ∀ p, (η.app p).hom.IsWeakHomotopyEquivalence) : WeaklyEquivalent F G :=
  Relation.EqvGen.rel _ _ ⟨η, h⟩

/-- Isomorphic filtered spaces are weakly equivalent. -/
theorem WeaklyEquivalent.of_iso {F G : P ⥤ TopCat.{u}} (e : F ≅ G) : WeaklyEquivalent F G :=
  .of_natTrans e.hom fun p =>
    (TopCat.homeoOfIso (e.app p)).toHomotopyEquiv.isWeakHomotopyEquivalence

variable [AddCommMonoid P] [IsOrderedAddMonoid P]

/-- Two filtered spaces are `δ`-homotopy interleaved if they are weakly equivalent to filtered
spaces that are `δ`-interleaved. -/
def HomotopyInterleaved {δ : P} (hδ : 0 ≤ δ) (F G : P ⥤ TopCat.{u}) : Prop :=
  ∃ F' G' : P ⥤ TopCat.{u}, WeaklyEquivalent F F' ∧ WeaklyEquivalent G G' ∧
    Nonempty (Interleaving F' G' hδ)

theorem HomotopyInterleaved.symm {δ : P} {hδ : 0 ≤ δ} {F G : P ⥤ TopCat.{u}}
    (h : HomotopyInterleaved hδ F G) : HomotopyInterleaved hδ G F := by
  obtain ⟨F', G', hF, hG, ⟨I⟩⟩ := h
  exact ⟨G', F', hG, hF, ⟨I.symm⟩⟩

/-- Interleaved filtered spaces are homotopy interleaved. -/
theorem HomotopyInterleaved.of_interleaving {δ : P} {hδ : 0 ≤ δ} {F G : P ⥤ TopCat.{u}}
    (I : Interleaving F G hδ) : HomotopyInterleaved hδ F G :=
  ⟨F, G, .refl F, .refl G, ⟨I⟩⟩

/-- Two filtered spaces are `0`-homotopy interleaved if and only if they are weakly equivalent. -/
theorem homotopyInterleaved_zero_iff {F G : P ⥤ TopCat.{u}} :
    HomotopyInterleaved (le_refl (0 : P)) F G ↔ WeaklyEquivalent F G := by
  constructor
  · rintro ⟨F', G', hF, hG, ⟨I⟩⟩
    exact hF.trans ((WeaklyEquivalent.of_iso I.toIso).trans hG.symm)
  · exact fun h => ⟨G, G, h, .refl G, ⟨Interleaving.refl G⟩⟩

end Interleaved

section Thickening

variable {P : Type v} [Preorder P] {X : Type u} [MetricSpace X]
  (K : P → PreAbstractSimplicialComplex X) (hK : Monotone K)

/-- The filtered space of the metric thickenings of a filtered simplicial complex, with the
inclusions as structure maps. -/
def filteredThickening : P ⥤ TopCat.{u} where
  obj p := TopCat.of (ComplexThickening (K p))
  map h := TopCat.ofHom ⟨fun μ => ⟨μ.1, hK (leOfHom h) μ.2⟩,
    continuous_subtype_val.subtype_mk _⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The natural map from the realization of a simplicial complex, with the weak topology, to its
metric thickening. A point of the realization is sent to the probability measure with the same
weights. -/
def toComplexThickening (L : PreAbstractSimplicialComplex X) :
    C(Realization (onVertices L), ComplexThickening L) :=
  (⟨ComplexThickening.map Subtype.val fun _ hσ => mem_onVertices.1 hσ,
    (ComplexThickening.lipschitzWith_map (c := 1) (LipschitzWith.subtype_val _)
      fun _ hσ => mem_onVertices.1 hσ).continuous⟩ :
    C(ComplexThickening (onVertices L), ComplexThickening L)).comp
    (ComplexThickening.toThickening (onVertices L))

theorem weights_toComplexThickening (L : PreAbstractSimplicialComplex X)
    (x : Realization (onVertices L)) :
    (toComplexThickening L x).1.weights = Finsupp.mapDomain Subtype.val x.1 := rfl

omit [MetricSpace X] in
/-- The elements of a simplex are vertices. -/
theorem mem_vertexSet_of_mem {L : PreAbstractSimplicialComplex X} {σ : Finset X} (hσ : σ ∈ L)
    {x : X} (hx : x ∈ σ) : x ∈ vertexSet L :=
  L.isRelLowerSet_faces.mem_of_le hσ (Finset.singleton_subset_iff.2 hx)
    (Finset.singleton_nonempty x)

/-- The natural map from the realization of a complex to its metric thickening is a bijection. -/
theorem toComplexThickening_bijective (L : PreAbstractSimplicialComplex X) :
    Function.Bijective (toComplexThickening L) := by
  have hmap : Function.Bijective (ComplexThickening.map (K := onVertices L) (L := L) Subtype.val
      fun _ hσ => mem_onVertices.1 hσ) := by
    refine ⟨fun μ ν h => ?_, fun μ => ?_⟩
    · have h' : Finsupp.mapDomain Subtype.val μ.1.weights =
          Finsupp.mapDomain Subtype.val ν.1.weights :=
        congrArg (fun μ : ComplexThickening L => μ.1.weights) h
      exact Subtype.ext (FiniteProbability.ext
        (Finsupp.mapDomain_injective Subtype.val_injective h'))
    · obtain ⟨x₀, hx₀⟩ := μ.1.support_nonempty
      let g : X → vertexSet L := fun x =>
        if hx : x ∈ vertexSet L then ⟨x, hx⟩ else ⟨x₀, mem_vertexSet_of_mem μ.2 hx₀⟩
      have hg : ∀ x ∈ μ.1.weights.support, (Subtype.val ∘ g) x = id x := fun x hx => by
        simp only [g, Function.comp_apply, dite_eq_left (mem_vertexSet_of_mem μ.2 hx), id]
      have hsupp : (μ.1.weights.support.image g).image Subtype.val = μ.1.weights.support := by
        rw [Finset.image_image, Finset.image_congr hg, Finset.image_id]
      refine ⟨⟨FiniteProbability.map g μ.1, ?_⟩, Subtype.ext (FiniteProbability.ext ?_)⟩
      · rw [FiniteProbability.support_map]
        refine mem_onVertices.2 ?_
        rw [hsupp]
        exact μ.2
      · change Finsupp.mapDomain Subtype.val (Finsupp.mapDomain g μ.1.weights) = μ.1.weights
        rw [← Finsupp.mapDomain_comp, Finsupp.mapDomain_congr hg, Finsupp.mapDomain_id]
  exact hmap.comp (ComplexThickening.ofRealization_bijective (onVertices L))

omit [MetricSpace X] in
theorem weights_realizationHom {L M : PreAbstractSimplicialComplex X}
    (h : ∀ σ ∈ L, σ.image id ∈ M) (x : Realization (onVertices L)) :
    Finsupp.mapDomain Subtype.val ((onVerticesMap id h).realizationMap x).1 =
      Finsupp.mapDomain Subtype.val x.1 := by
  rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val, ← Finsupp.mapDomain_comp]
  rfl

/-- The natural maps from the realizations to the metric thickenings commute with the inclusions
of a filtered simplicial complex. -/
def thickeningComparison : filteredRealization K hK ⟶ filteredThickening K hK where
  app p := TopCat.ofHom (toComplexThickening (K p))
  naturality p q h := by
    refine TopCat.hom_ext (ContinuousMap.ext fun x => Subtype.ext (FiniteProbability.ext ?_))
    exact weights_realizationHom (image_id_mem_of_le K hK (leOfHom h)) x

/-- If every point of the space is a vertex, then the restriction of the complex to its vertex set
has the same metric thickening. -/
def vertexThickeningHomeomorph {L : PreAbstractSimplicialComplex X}
    (hL : ∀ x, x ∈ vertexSet L) :
    ComplexThickening (onVertices L) ≃ₜ ComplexThickening L where
  toFun := ComplexThickening.map Subtype.val fun _ hσ => mem_onVertices.1 hσ
  invFun := ComplexThickening.map (fun x => ⟨x, hL x⟩) fun σ hσ => mem_onVertices.2 <| by
    rw [Finset.image_image]
    exact (Finset.image_id (s := σ)).symm ▸ hσ
  left_inv μ := Subtype.ext <| (FiniteProbability.map_map _ _ _).trans (FiniteProbability.map_id _)
  right_inv μ := Subtype.ext <| (FiniteProbability.map_map _ _ _).trans (FiniteProbability.map_id _)
  continuous_toFun := (ComplexThickening.lipschitzWith_map (c := 1)
    (LipschitzWith.subtype_val _) _).continuous
  continuous_invFun := (ComplexThickening.lipschitzWith_map (c := 1)
    (LipschitzWith.of_dist_le_mul fun x y => by simp [Subtype.dist_eq]) _).continuous

end Thickening

section Rips

variable (X : Type u) [MetricSpace X]

theorem monotone_vietorisRipsLt : Monotone (vietorisRipsLt X) :=
  fun _ _ h _ hσ => ⟨hσ.1, fun x hx y hy => (hσ.2 x hx y hy).trans_le h⟩

/-- The filtration of the Vietoris–Rips complexes `VR_<(X; r)`, `r` in `ℝ`, with the weak
topology. -/
def vietorisRipsFiltration : ℝ ⥤ TopCat.{u} :=
  filteredRealization (vietorisRipsLt X) (monotone_vietorisRipsLt X)

/-- The filtration of the Vietoris–Rips metric thickenings, `r` in `ℝ`. -/
def vietorisRipsThickeningFiltration : ℝ ⥤ TopCat.{u} :=
  filteredThickening (vietorisRipsLt X) (monotone_vietorisRipsLt X)

/-- The natural transformation that consists of the natural bijections from the Vietoris–Rips
complexes to their metric thickenings. -/
def vietorisRipsComparison :
    vietorisRipsFiltration X ⟶ vietorisRipsThickeningFiltration X :=
  thickeningComparison (vietorisRipsLt X) (monotone_vietorisRipsLt X)

theorem vietorisRipsComparison_bijective (r : ℝ) :
    Function.Bijective ((vietorisRipsComparison X).app r).hom :=
  toComplexThickening_bijective (vietorisRipsLt X r)

variable {X} in
/-- For `r > 0`, the complex `VR_<(X; r)` on its own vertex set is the Vietoris–Rips complex of
this set. -/
theorem onVertices_vietorisRipsLt {r : ℝ} (hr : 0 < r) :
    onVertices (vietorisRipsLt X r) =
      vietorisRipsLtComplex (vertexSet (vietorisRipsLt X r)) hr := by
  refine SetLike.ext fun σ => ?_
  refine (mem_onVertices (K := vietorisRipsLt X r)).trans ?_
  constructor
  · exact fun h => ⟨Finset.image_nonempty.1 h.1, fun x hx y hy =>
      h.2 x (Finset.mem_image_of_mem _ hx) y (Finset.mem_image_of_mem _ hy)⟩
  · rintro ⟨h, h'⟩
    refine ⟨h.image _, fun x hx y hy => ?_⟩
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨y', hy', rfl⟩ := Finset.mem_image.1 hy
    exact h' x' hx' y' hy'

/-- The natural transformation from the Vietoris–Rips complexes to their metric thickenings is a
homotopy equivalence at every scale. -/
theorem exists_homotopyEquiv_vietorisRipsComparison (r : ℝ) :
    ∃ e : (vietorisRipsFiltration X).obj r ≃ₕ (vietorisRipsThickeningFiltration X).obj r,
      e.toFun = ((vietorisRipsComparison X).app r).hom := by
  rcases le_or_gt r 0 with hr | hr
  · have h1 : IsEmpty (ComplexThickening (vietorisRipsLt X r)) := isEmpty_vietorisRipsLt hr
    have h2 : IsEmpty (Realization (onVertices (vietorisRipsLt X r))) :=
      ⟨fun x => h1.false (toComplexThickening _ x)⟩
    exact ⟨(Homeomorph.empty : Realization (onVertices (vietorisRipsLt X r)) ≃ₜ
      ComplexThickening (vietorisRipsLt X r)).toHomotopyEquiv,
      ContinuousMap.ext fun x => h2.elim x⟩
  · have hopen : HasOpenFaces (onVertices (vietorisRipsLt X r)) := by
      rw [onVertices_vietorisRipsLt hr]
      exact hasOpenFaces_vietorisRipsLtComplex hr
    obtain ⟨e, he⟩ := hopen.exists_homotopyEquiv
    let h := vertexThickeningHomeomorph (L := vietorisRipsLt X r)
      fun x => singleton_mem_vietorisRipsLt hr x
    refine ⟨e.trans h.toHomotopyEquiv, ?_⟩
    change (h.toHomotopyEquiv.toFun).comp e.toFun = _
    rw [he]
    rfl

/-- **Homotopy interleaving of the Vietoris–Rips filtrations.** For every metric space `X`, the
filtrations by the Vietoris–Rips complexes, with the weak topology, and by the Vietoris–Rips metric
thickenings are `0`-homotopy interleaved. -/
theorem homotopyInterleaved_vietorisRips :
    HomotopyInterleaved (le_refl (0 : ℝ)) (vietorisRipsFiltration X)
      (vietorisRipsThickeningFiltration X) :=
  homotopyInterleaved_zero_iff.2 <| .of_natTrans (vietorisRipsComparison X) fun r => by
    obtain ⟨e, he⟩ := exists_homotopyEquiv_vietorisRipsComparison X r
    exact he ▸ e.isWeakHomotopyEquivalence

end Rips

end TopComb
