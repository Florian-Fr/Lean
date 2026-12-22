module

public import TopComb.TransformationGroups.SectionFrontier
public import TopComb.Dimension.OrbitSpace

/-!
# Dimension of a section over the complement of a lower-dimensional set

For Theorem 1.1 of Kushkuley and Balanov, the section over the dense open
part of the orbit space has the full dimension of that space. Indeed, the
omitted part and the open part form a locally closed cover by two sets.
-/

@[expose] public section

open Set Topology TopologicalSpace

namespace TopComb

/-- A nonempty finite-dimensional space has dimension equal to a natural number. -/
theorem exists_nat_coveringDim_eq {B : Type*} [TopologicalSpace B] [Nonempty B]
    (h : HasFiniteCoveringDim B) : ∃ n : ℕ, coveringDim B = n := by
  rcases hd : coveringDim B with _ | _ | n
  · exact ((coveringDim_eq_bot_iff.mp hd).false (Classical.arbitrary B)).elim
  · exact (coveringDim_eq_top_iff.mp hd h).elim
  · exact ⟨n, rfl⟩

variable {X B : Type*} [TopologicalSpace X] [MetrizableSpace X]
  [TopologicalSpace B] [MetrizableSpace B] {n : ℕ}

/-- Removing a closed set of strictly smaller dimension leaves the dimension unchanged. -/
theorem coveringDim_open_eq_of_small_compl {U : Set B} (ho : IsOpen U)
    (hB : coveringDim B = n) (hc : HasCoveringDimLT (Uᶜ : Set B) n) :
    coveringDim U = n := by
  refine coveringDim_eq _ (IsEmbedding.subtypeVal.hasCoveringDimLE
    (coveringDim_le_iff.mp hB.le)) ?_
  intro hu
  suffices HasCoveringDimLT B n from (lt_irrefl _ ((coveringDim_lt_iff.mpr this).trans_eq hB.symm))
  cases n with
  | zero =>
    rw [hasCoveringDimLT_zero_iff] at hu hc ⊢
    exact ⟨fun b => (em (b ∈ U)).elim (fun hb => hu.false ⟨b, hb⟩)
      fun hb => hc.false ⟨b, hb⟩⟩
  | succ m =>
    let A : Bool → Set B := fun i => if i then U else Uᶜ
    apply hasCoveringDimLE_of_countable_isLocallyClosed_cover (A := A)
    · rintro (_|_)
      · exact ho.isClosed_compl.isLocallyClosed
      · exact ho.isLocallyClosed
    · exact eq_univ_of_forall fun b => mem_iUnion.mpr ((em (b ∈ U)).elim
        (fun hb => ⟨true, hb⟩) (fun hb => ⟨false, hb⟩))
    · rintro (_|_)
      · exact hc
      · exact hu

/-- The section and its closure both have the dimension of the base, provided
the omitted set has smaller dimension and the closure satisfies the upper bound. -/
theorem IsOpenSectionImage.coveringDim_eq {p : X → B} (hp : Continuous p) {D : Set X}
    (h : IsOpenSectionImage p D) (hB : coveringDim B = n)
    (hd : HasCoveringDimLE (closure D) n) (hc : HasCoveringDimLT ((p '' D)ᶜ : Set B) n) :
    coveringDim D = n ∧ coveringDim (closure D) = n := by
  have hi := (h.isOpenEmbedding hp).isEmbedding
  have hr : range (D.domRestrict p) = p '' D := by
    ext b
    exact ⟨fun ⟨a, ha⟩ => ⟨a, a.2, ha⟩, fun ⟨a, ha, he⟩ => ⟨⟨a, ha⟩, he⟩⟩
  have he : coveringDim D = n := by
    rw [hi.toHomeomorph.coveringDim_congr, hr]
    exact coveringDim_open_eq_of_small_compl h.isOpen hB hc
  exact ⟨he, le_antisymm (coveringDim_le_iff.mpr hd) (he.ge.trans
    (IsEmbedding.inclusion (subset_closure (s := D))).coveringDim_le)⟩

end TopComb
