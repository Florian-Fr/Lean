module

public import GHSpheres.KatzNerve
public import GHSpheres.KatzCap

/-!
# Decomposition at the open hemispheres

At angles at least π/2 and below the equilateral triangle angle, the Rips
complex on the two-sphere splits up to homotopy as a simplicial join. The
lower factor has the homotopy type of the two-sphere, and the vertices of
the upper factor are precisely the faces whose convex hull contains zero.
-/

@[expose] public section

noncomputable section

namespace GHSpheres.Katz

open TopComb TopComb.Nerve TopComb.Rips AbstractSimplicialComplex
open TauCeti.AbstractSimplicialComplex TauCeti.SetLike
open scoped ContinuousMap RealInnerProductSpace

private theorem cancel_inclusion {ι : Type*} {A B C : PreAbstractSimplicialComplex ι}
    (hab : A ≤ B) (hbc : InclusionHomotopyEquiv B C) (hac : InclusionHomotopyEquiv A C) :
    InclusionHomotopyEquiv A B := by
  obtain ⟨g, hg⟩ := hbc
  obtain ⟨e, he⟩ := hac
  have eq : e.toFun = g.toFun.comp (polyInclusion hab) :=
    ContinuousMap.ext fun x => Subtype.ext ((he x).trans (hg (polyInclusion hab x)).symm)
  obtain ⟨f, hf⟩ := exists_homotopyEquiv_of_comp_left (f := polyInclusion hab)
    (g := g.toFun) ⟨g, rfl⟩ ⟨e, eq⟩
  refine ⟨f, ?_⟩
  rw [hf]
  exact isInclusion_polyInclusion hab

local notation "K₂" => AbstractSimplicialComplex (S 2)

variable {K : K₂}

/-- The order complex of the faces lying in open hemispheres. -/
def lowerPart (K : K₂) :=
  orderComplex (Split.low K (K ⊓ hemi).toPreAbstractSimplicialComplex)

/-- The order complex of the faces spanning zero. -/
def upperPart (K : K₂) :=
  orderComplex ((Split.low K (K ⊓ hemi).toPreAbstractSimplicialComplex)ᶜ : Set (Face K))

/-- The upper poset can be recognized by an ordinary convex hull test. -/
theorem mem_upper (s : Face K) :
    s ∈ (Split.low K (K ⊓ hemi).toPreAbstractSimplicialComplex)ᶜ ↔
      (0 : EuclideanSpace ℝ (Fin 3)) ∈ convexHull ℝ (Subtype.val '' (s.1 : Set (S 2))) := by
  change ¬(s.1 ∈ K ∧ s.1 ∈ hemi) ↔ _
  rw [and_iff_right s.2, notMem_hemi (K.isRelLowerSet_faces s.2).1]

private theorem sub_iff (ha : AddsAcute K) (s : Finset (S 2)) (hs : s ∈ K)
    (he : InclusionHomotopyEquiv (fullSub hemi.toPreAbstractSimplicialComplex (↑s : Set (S 2)))
      hemi.toPreAbstractSimplicialComplex) :
    InclusionHomotopyEquiv
      (fullSub (K ⊓ hemi).toPreAbstractSimplicialComplex (↑s : Set (S 2)))
      (K ⊓ hemi).toPreAbstractSimplicialComplex := by
  apply cancel_inclusion (fullSub_le ..) (hemi_inclusion ha)
  have eq : fullSub (K ⊓ hemi).toPreAbstractSimplicialComplex (↑s : Set (S 2)) =
      fullSub hemi.toPreAbstractSimplicialComplex (↑s : Set (S 2)) := by
    refine le_antisymm (fun _ h => ⟨h.1.2, h.2⟩) ?_
    intro t h
    exact ⟨⟨(K.isRelLowerSet_faces hs).2 (Finset.coe_subset.mp h.2)
        (hemi.isRelLowerSet_faces h.1).1, h.1⟩, h.2⟩
  rw [eq]
  exact he


/-- The lower factor has the homotopy type of the two-sphere. -/
theorem lower_equiv (ha : AddsAcute K) :
    Nonempty ((lowerPart K).Realization ≃ₕ S 2) := by
  have hm : (K ⊓ hemi).toPreAbstractSimplicialComplex ≤ K.toPreAbstractSimplicialComplex :=
    fun _ hs => hs.1
  obtain ⟨i, -⟩ := hemi_inclusion ha
  obtain ⟨e, -⟩ := exists_homotopyEquiv_projSpace cap cap_open cap_nonempty cap_all
  obtain ⟨g, -⟩ := exists_homotopyEquiv_projRealization cap cap_nonempty cap_good
  let a := (Split.low_homeomorph hm).some
  exact ⟨a.toHomotopyEquiv.trans (i.trans
    ((realizationHomeomorph hemi).symm.toHomotopyEquiv.trans (g.symm.trans e)))⟩

/-- The subcover criterion for splitting at the hemispherical faces. -/
theorem split_of_cover (ha : AddsAcute K)
    (cover : ∀ s ∈ K, s ∉ hemi → ⋃ i ∈ s, cap i = Set.univ) :
    Nonempty (K.Realization ≃ₕ ((lowerPart K).join (upperPart K)).Realization) := by
  apply Split.face_join (K ⊓ hemi).toPreAbstractSimplicialComplex (fun _ h => h.1)
  intro s hs hn
  apply sub_iff ha s hs
  exact nerve_subcover cap_nonempty cap_open cap_good (↑s : Set (S 2))
    (cover s hs (fun hh => hn ⟨hs, hh⟩))


/-- Join decomposition at the hemisphere nerve, for every complex satisfying
the two geometric inequalities needed in the proof. -/
theorem decomposition (ha : AddsAcute K)
    (hd : ∀ s ∈ K, ∀ a ∈ s, ∀ b ∈ s, -1 / 2 < ⟪a.val, b.val⟫) :
    Nonempty (K.Realization ≃ₕ ((lowerPart K).join (upperPart K)).Realization) ∧
      Nonempty ((lowerPart K).Realization ≃ₕ S 2) :=
  ⟨split_of_cover ha (fun s hs => cap_cover (K.isRelLowerSet_faces hs).1 (hd s hs)),
    lower_equiv ha⟩

variable {r : ℝ}

/-- The hemispherical join decomposition with the closed diameter convention
of arXiv:2301.00246, throughout the interval from π/2 up to the triangle angle. -/
theorem decomposition_vr (hr : r < Real.pi) (h0 : 0 ≤ r) (h : Real.pi / 2 ≤ r)
    (hr' : r < Real.arccos (-1 / 2)) :
    let K := vr (whole 2) hr h0
    Nonempty (K.Realization ≃ₕ ((lowerPart K).join (upperPart K)).Realization) ∧
      Nonempty ((lowerPart K).Realization ≃ₕ S 2) := by
  apply decomposition (addsAcute_vr hr h0 h)
  intro s hs a ha b hb
  have he : θ a b ≤ r := hs.2 a ha b hb
  rw [angle_formula] at he
  exact lt_of_not_ge fun hg => (he.trans_lt hr').not_ge (Real.arccos_le_arccos hg)

/-- With strict diameter the equilateral triangle endpoint is allowed. -/
theorem decomposition_strict (hr : r ≤ Real.pi) (h0 : 0 < r) (h : Real.pi / 2 ≤ r)
    (hr' : r ≤ Real.arccos (-1 / 2)) :
    let K := FlagComplex.complex (strictGraph 2 hr) (strictGraph_refl 2 h0 hr)
    Nonempty (K.Realization ≃ₕ ((lowerPart K).join (upperPart K)).Realization) ∧
      Nonempty ((lowerPart K).Realization ≃ₕ S 2) := by
  apply decomposition (addsAcute_strict hr h0 h)
  intro s hs a ha b hb
  have he : θ a b < r := hs.2 a ha b hb
  rw [angle_formula] at he
  exact lt_of_not_ge fun hg => (he.trans_le hr').not_ge (Real.arccos_le_arccos hg)

end GHSpheres.Katz
