module

public import TopComb.Persistence.GeometricComplexes
public import TopComb.PersistenceModules.Isometry

/-!
# Interleavings for homotopy-invariant functors

A shifted simplicial correspondence provides maps between filtered realizations in
both directions. Their composites agree with the structure maps up to homotopy.
This gives ordinary interleavings after applying a homotopy-invariant functor,
including a contravariant functor viewed as taking values in an opposite category.
-/

@[expose] public section

noncomputable section

open CategoryTheory PaperLib.CategoryTheory
open TopComb.Persistence Metric
open scoped Classical ENNReal NNReal

universe u v w

namespace TopComb.OperationStability

variable {C : Type v} [Category.{w} C]

/-- Interleaving distance for real-indexed diagrams in any category. -/
abbrev dI (V W : ℝ ⥤ C) : ℝ≥0∞ :=
  interleavingDist PersistenceModules.realShiftRay PersistenceModules.monotone_realShiftRay V W

/-- A functor takes homotopic continuous maps to equal morphisms. -/
def Invariant (F : TopCat.{u} ⥤ C) : Prop :=
  ∀ {X Y : TopCat.{u}} (f g : X ⟶ Y), ContinuousMap.Homotopic f.hom g.hom → F.map f = F.map g

variable {X Y : Type u} (F : TopCat.{u} ⥤ C)

theorem map_contiguous (hF : Invariant F)
    {K : PreAbstractSimplicialComplex X} {L : PreAbstractSimplicialComplex Y}
    {f g : X → Y} (hf : ∀ σ ∈ K, σ.image f ∈ L)
    (hg : ∀ σ ∈ K, σ.image g ∈ L) (hfg : ∀ σ ∈ K, σ.image f ∪ σ.image g ∈ L) :
    F.map (realizationHom f hf) = F.map (realizationHom g hg) := by
  have hc : PreAbstractSimplicialComplex.AreContiguous (onVerticesMap f hf)
      (onVerticesMap g hg) := by
    intro σ hσ
    rw [mem_onVertices] at hσ ⊢
    have h := hfg _ hσ
    rw [Finset.image_image, Finset.image_image] at h
    rw [Finset.image_union, Finset.image_image, Finset.image_image]
    exact h
  exact hF _ _ ⟨hc.realizationHomotopy⟩

variable {K : ℝ → PreAbstractSimplicialComplex X} {L : ℝ → PreAbstractSimplicialComplex Y}
  (hK : Monotone K) (hL : Monotone L) {δ : ℝ} {S : Set (X × Y)}

theorem round_trip (hF : Invariant F) (hδ : 0 ≤ δ)
    (h : IsShiftSimplicial S K L δ) (h' : IsShiftSimplicial (Prod.swap ⁻¹' S) L K δ)
    {f : X → Y} {g : Y → X} (hf : ∀ x, (x, f x) ∈ S) (hg : ∀ y, (g y, y) ∈ S)
    (p : ℝ) :
    (Functor.whiskerRight (shiftRealizationMap hK hL f (h.image_mem hf)) F).app p ≫
      (Functor.whiskerRight (shiftRealizationMap hL hK g (h'.image_mem hg)) F).app (p + δ) =
      (filteredRealization K hK ⋙ F).map
        (homOfLE ((le_add_of_nonneg_right hδ).trans (le_add_of_nonneg_right hδ))) := by
  refine (F.map_comp _ _).symm.trans ?_
  have hm : ∀ σ ∈ K p, σ.image (g ∘ f) ∈ K (p + δ + δ) := fun σ hσ => by
    rw [← Finset.image_image]
    exact h'.image_mem hg _ _ (h.image_mem hf p σ hσ)
  refine (congrArg F.map (realizationHom_comp (h.image_mem hf p)
    (h'.image_mem hg (p + δ)) hm rfl)).trans ?_
  refine map_contiguous F hF _ _ fun σ hσ => ?_
  rw [Finset.image_id]
  refine h' (p + δ) _ (h.image_mem hf p σ hσ) _
    (((K p).isRelLowerSet_faces hσ).1.mono Finset.subset_union_right) ?_
  intro x hx
  rcases Finset.mem_union.mp hx with hx | hx
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨_, Finset.mem_image_of_mem _ ha, hg _⟩
  · exact ⟨_, Finset.mem_image_of_mem _ hx, hf _⟩

/-- Correspondence interleaving, valid also when the target category is opposite. -/
def fromCorrespondence (hF : Invariant F) (hS : IsCorrespondence S) (hδ : 0 ≤ δ)
    (h : IsShiftSimplicial S K L δ) (h' : IsShiftSimplicial (Prod.swap ⁻¹' S) L K δ) :
    Interleaving (filteredRealization K hK ⋙ F) (filteredRealization L hL ⋙ F) hδ :=
  let f := fun x => (hS.exists_right x).choose_spec
  let g := fun y => (hS.exists_left y).choose_spec
  Interleaving.ofNatTransPair hδ
    (Functor.whiskerRight (shiftRealizationMap hK hL _ (h.image_mem f)) F)
    (Functor.whiskerRight (shiftRealizationMap hL hK _ (h'.image_mem g)) F)
    (round_trip F hK hL hF hδ h h' f g)
    (round_trip F hL hK hF hδ h' h g f)

theorem dI_le_of_shift (hF : Invariant F) (hS : IsCorrespondence S) (hδ : 0 ≤ δ)
    (h : IsShiftSimplicial S K L δ) (h' : IsShiftSimplicial (Prod.swap ⁻¹' S) L K δ) :
    dI (filteredRealization K hK ⋙ F) (filteredRealization L hL ⋙ F) ≤ ENNReal.ofReal δ := by
  rw [ENNReal.ofReal_eq_coe_nnreal hδ]
  exact interleavingDist_le_of_interleaving (δ := ⟨δ, hδ⟩)
    (fromCorrespondence F hK hL hF hS hδ h h')

end TopComb.OperationStability
