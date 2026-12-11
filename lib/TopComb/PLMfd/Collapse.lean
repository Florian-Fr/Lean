module

public import TopComb.PLMfd.Derived
public import TauCeti.Analysis.Convex.SimplicialComplex.Carrier
public import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Map
public import PaperLib.AlgebraicTopology.SimplicialComplex.SubdivisionCollapse

@[expose] public section

/-!
# Collapses of geometric complexes and derived subdivisions

## Main definitions

* `TopComb.CollapsesTo K L`: simplicial collapse of geometric complexes, i.e. TauCeti's collapse of
  their vertex schemes (`toPreAbstractSimplicialComplex`).

## Main results

* `TopComb.CollapsesTo.derived`: **collapses survive derived subdivision.** If `K ↘ L`, then any
  derived subdivision of `K` collapses to the derived subdivision of `L` with the same derived
  points.
* `TopComb.Collapsible.derived`: a derived subdivision of a collapsible complex is collapsible.

## Route

The derived complex of `K` with derived points `b` is the image of the barycentric subdivision of
the vertex scheme of `K` under the relabelling `σ ↦ b σ`. That relabelling is injective because
distinct faces have disjoint open simplices (TauCeti's `eq_of_mem_intrinsicInterior`). Collapses
are invariant under injective relabelling (TauCeti `Collapse/Map`), and Kozlov's theorem
(PaperLib `CollapsesTo.barycentricSubdivision`, vendored as `PaperLibExt`) collapses the
barycentric subdivision of `K` to the chains of faces of `L`. No new combinatorics is needed.
-/

noncomputable section

open Set Geometry TauCeti TopComb.RegNbhd

namespace TopComb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Simplicial collapse** of geometric complexes: collapse of the vertex schemes. -/
def CollapsesTo (K L : SimplicialComplex ℝ E) : Prop :=
  K.toPreAbstractSimplicialComplex.CollapsesTo L.toPreAbstractSimplicialComplex

/-- A geometric complex is **collapsible** if its vertex scheme is. -/
def Collapsible (K : SimplicialComplex ℝ E) : Prop :=
  K.toPreAbstractSimplicialComplex.Collapsible

theorem CollapsesTo.le {K L : SimplicialComplex ℝ E} (h : CollapsesTo K L) : L ≤ K :=
  PreAbstractSimplicialComplex.CollapsesTo.le h

theorem CollapsesTo.refl (K : SimplicialComplex ℝ E) : CollapsesTo K K :=
  PreAbstractSimplicialComplex.CollapsesTo.refl _

theorem CollapsesTo.trans {K L M : SimplicialComplex ℝ E} (hKL : CollapsesTo K L)
    (hLM : CollapsesTo L M) : CollapsesTo K M :=
  PreAbstractSimplicialComplex.CollapsesTo.trans hKL hLM

/-! ### Derived complexes as relabelled barycentric subdivisions -/

section Derived

variable [DecidableEq E] {K : SimplicialComplex ℝ E} {b : Finset E → E}

/-- The relabelling of the barycentric subdivision by derived points. -/
def derivedLabel (b : Finset E → E) (K : SimplicialComplex ℝ E) :
    SetLike.Face K.toPreAbstractSimplicialComplex → E :=
  fun σ => b σ.1

omit [DecidableEq E] in
theorem injective_derivedLabel
    (hb : ∀ s ∈ K.faces, b s ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E))) :
    Function.Injective (derivedLabel b K) := fun σ τ h => by
  have h' : b σ.1 = b τ.1 := h
  refine Subtype.ext (SimplicialComplex.eq_of_mem_intrinsicInterior σ.2 τ.2 (hb _ σ.2) ?_)
  rw [h']
  exact hb _ τ.2

/-- Faces of the relabelled subdivision subcomplex: images of chains of faces of `P`. -/
theorem mem_map_subdivisionSubcomplex {P : PreAbstractSimplicialComplex E}
    (hP : P ≤ K.toPreAbstractSimplicialComplex)
    {t : Finset E} :
    t ∈ (PreAbstractSimplicialComplex.subdivisionSubcomplex K.toPreAbstractSimplicialComplex P).map
        (derivedLabel b K) ↔
      ∃ c : Finset (Finset E), c.Nonempty ∧ (∀ s ∈ c, s ∈ P) ∧
        (∀ s ∈ c, ∀ u ∈ c, s ⊆ u ∨ u ⊆ s) ∧ t = c.image b := by
  classical
  change t ∈ (fun ρ => ρ.image (derivedLabel b K)) ''
    (PreAbstractSimplicialComplex.subdivisionSubcomplex K.toPreAbstractSimplicialComplex
      P).faces ↔ _
  constructor
  · rintro ⟨ρ, hρ, rfl⟩
    obtain ⟨hρK, hρP⟩ :=
      PreAbstractSimplicialComplex.mem_subdivisionSubcomplex_iff.1 hρ
    obtain ⟨hne, hch⟩ := PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff'.1 hρK
    refine ⟨ρ.map (Function.Embedding.subtype _), hne.map, ?_, ?_, ?_⟩
    · intro s hs
      obtain ⟨σ, hσ, rfl⟩ := Finset.mem_map.1 hs
      exact hρP σ hσ
    · intro s hs u hu
      obtain ⟨σ, hσ, rfl⟩ := Finset.mem_map.1 hs
      obtain ⟨τ, hτ, rfl⟩ := Finset.mem_map.1 hu
      exact hch σ hσ τ hτ
    · rw [Finset.map_eq_image, Finset.image_image]
      rfl
  · rintro ⟨c, hne, hcP, hch, rfl⟩
    have hcK : ∀ s ∈ c, s ∈ K.toPreAbstractSimplicialComplex := fun s hs => hP (hcP s hs)
    have hmap : (c.subtype (· ∈ K.toPreAbstractSimplicialComplex)).map
        (Function.Embedding.subtype _) = c := by
      rw [Finset.subtype_map, Finset.filter_true_of_mem hcK]
    refine ⟨c.subtype (· ∈ K.toPreAbstractSimplicialComplex), ?_, ?_⟩
    · refine PreAbstractSimplicialComplex.mem_subdivisionSubcomplex_iff.2 ⟨?_, fun σ hσ => ?_⟩
      · refine PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff'.2 ⟨?_, ?_⟩
        · obtain ⟨s, hs⟩ := hne
          exact ⟨⟨s, hcK s hs⟩, Finset.mem_subtype.2 hs⟩
        · intro σ hσ τ hτ
          exact hch _ (Finset.mem_subtype.1 hσ) _ (Finset.mem_subtype.1 hτ)
      · exact hcP _ (Finset.mem_subtype.1 hσ)
    · conv_rhs => rw [← hmap]
      rw [Finset.map_eq_image, Finset.image_image]
      rfl

variable {Fs : Finset (Finset E)} (hFs : ∀ s, s ∈ Fs ↔ s ∈ K.faces)
  (hb : ∀ s ∈ K.faces, b s ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)))

/-- The vertex scheme of a derived subdivision restricted to a subcomplex `L` is the relabelled
subdivision subcomplex of `L`. -/
theorem toPreAbstractSimplicialComplex_derived_eq_map {L : SimplicialComplex ℝ E} (hLK : L ≤ K)
    {FsL : Finset (Finset E)}
    (hFsL : ∀ s, s ∈ FsL ↔ s ∈ L.faces)
    (hbL : ∀ s ∈ L.faces, b s ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E))) :
    (derived hFsL hbL).toPreAbstractSimplicialComplex =
      (PreAbstractSimplicialComplex.subdivisionSubcomplex K.toPreAbstractSimplicialComplex
        L.toPreAbstractSimplicialComplex).map
        (derivedLabel b K) := by
  refine PreAbstractSimplicialComplex.ext (Set.ext fun t => ?_)
  change t ∈ (derived hFsL hbL).faces ↔ t ∈ PreAbstractSimplicialComplex.map _ _
  rw [mem_derived_faces, mem_map_subdivisionSubcomplex (P := L.toPreAbstractSimplicialComplex) hLK]
  constructor
  · rintro ⟨c, ⟨hne, hcF, hch⟩, rfl⟩
    exact ⟨c, hne, fun s hs => (hFsL s).1 (hcF hs), hch, rfl⟩
  · rintro ⟨c, hne, hcL, hch, rfl⟩
    exact ⟨c, ⟨hne, fun s hs => (hFsL s).2 (hcL s hs), hch⟩, rfl⟩

include hFs hb in
/-- **Collapses survive derived subdivision** (Whitehead; Kozlov). If `K ↘ L`, then the derived
subdivision of `K` with derived points `b` collapses to the derived subdivision of `L` with the
same derived points. -/
theorem CollapsesTo.derived {L : SimplicialComplex ℝ E} (h : CollapsesTo K L)
    {FsL : Finset (Finset E)} (hFsL : ∀ s, s ∈ FsL ↔ s ∈ L.faces)
    (hbL : ∀ s ∈ L.faces, b s ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E))) :
    CollapsesTo (derived hFs hb) (derived hFsL hbL) := by
  have hK := (PreAbstractSimplicialComplex.CollapsesTo.barycentricSubdivision h).map
    (derivedLabel b K) (injective_derivedLabel hb)
  rw [← PreAbstractSimplicialComplex.subdivisionSubcomplex_self
    K.toPreAbstractSimplicialComplex] at hK
  unfold CollapsesTo
  rwa [toPreAbstractSimplicialComplex_derived_eq_map le_rfl hFs hb,
    toPreAbstractSimplicialComplex_derived_eq_map h.le hFsL hbL]

include hFs hb in
/-- A derived subdivision of a collapsible complex is collapsible. -/
theorem Collapsible.derived (h : Collapsible K) : Collapsible (derived hFs hb) := by
  obtain ⟨v, hv⟩ := PreAbstractSimplicialComplex.collapsible_iff.1 h
  have hK := (PreAbstractSimplicialComplex.CollapsesTo.barycentricSubdivision hv).map
    (derivedLabel b K) (injective_derivedLabel hb)
  rw [← PreAbstractSimplicialComplex.subdivisionSubcomplex_self
    K.toPreAbstractSimplicialComplex] at hK
  have hpt : (PreAbstractSimplicialComplex.subdivisionSubcomplex K.toPreAbstractSimplicialComplex
      (PreAbstractSimplicialComplex.point v)).map (derivedLabel b K) =
      PreAbstractSimplicialComplex.point (b {v}) := by
    refine PreAbstractSimplicialComplex.ext (Set.ext fun t => ?_)
    change t ∈ PreAbstractSimplicialComplex.map _ _ ↔ t ∈ PreAbstractSimplicialComplex.point _
    rw [mem_map_subdivisionSubcomplex hv.le, PreAbstractSimplicialComplex.mem_point]
    constructor
    · rintro ⟨c, hne, hcP, -, rfl⟩
      have hc : c = {{v}} := Finset.eq_singleton_iff_unique_mem.2
        ⟨by obtain ⟨s, hs⟩ := hne; rwa [← PreAbstractSimplicialComplex.mem_point.1 (hcP s hs)],
          fun s hs => PreAbstractSimplicialComplex.mem_point.1 (hcP s hs)⟩
      rw [hc, Finset.image_singleton]
    · rintro rfl
      exact ⟨{{v}}, Finset.singleton_nonempty _, fun s hs => by
        rw [Finset.mem_singleton.1 hs]; exact PreAbstractSimplicialComplex.mem_point.2 rfl,
        fun s hs u hu => by rw [Finset.mem_singleton.1 hs, Finset.mem_singleton.1 hu]; simp,
        by rw [Finset.image_singleton]⟩
  rw [hpt, ← toPreAbstractSimplicialComplex_derived_eq_map le_rfl hFs hb] at hK
  exact PreAbstractSimplicialComplex.collapsible_iff.2 ⟨b {v}, hK⟩

end Derived

end TopComb
