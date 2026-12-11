module

public import TopComb.MW.LML.BlockHorn

@[expose] public section

/-! # PL motion of a prescribed section in a product block -/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set TauCeti UKCollar
open TopComb.MW.LML.BlockHorn

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The base block, concordance parameter and transverse sphere in horn coordinates. -/
abbrev blockPrism (B : Set E) (S : Set F) := (B ×ˢ times) ×ˢ S

def atPrismTop (z : E × F) : (E × ℝ) × F := ((z.1,1),z.2)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] in
theorem atPrismTop_mem {B : Set E} {S : Set F} {z : E × F} (h : z ∈ B ×ˢ S) :
    atPrismTop z ∈ blockPrism B S := ⟨⟨h.1,zero_le_one,le_rfl⟩,h.2⟩

/-- A concordance starting at the identity and carrying the section with endpoints
γ(x) pointwise to the pole section at its upper end. -/
structure SectionMotion (B : Set E) (S : Set F) (p : F) (γ : E → E × F) where
  map : PLEquiv (blockPrism B S) (blockPrism B S)
  top : ∀ z : blockPrism B S, (map.toHomeomorph z).val.1.2 = 1 ↔ z.val.1.2 = 1
  bottom : ∀ z : blockPrism B S, z.val.1.2 = 0 → map.toHomeomorph z = z
  track : ∀ x ∈ B, γ x ∈ B ×ˢ S
  section_top : ∀ x (hx : x ∈ B),
    (map.toHomeomorph ⟨atPrismTop (γ x),atPrismTop_mem (track x hx)⟩).val = atPrismTop (x,p)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] in
theorem prism_subset {B D : Set E} {S : Set F} (h : B ⊆ D) : blockPrism B S ⊆ blockPrism D S :=
  fun _ hh => ⟨⟨h hh.1.1,hh.1.2⟩,hh.2⟩

theorem prism_poly [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {B : Set E} {S : Set F} (hb : IsCompactPolyhedron B) (hs : IsCompactPolyhedron S) :
    IsCompactPolyhedron (blockPrism B S) :=
  isCompactPolyhedron_prod (isCompactPolyhedron_prod hb (isCompactPolyhedron_Icc _ _)) hs

section
variable {B A : Set E} {S : Set F} {p : F} {γ : E → E × F}

def SectionMotion.restrict (H : SectionMotion B S p γ) (sub : A ⊆ B)
    (pres : H.map.MapsPair (blockPrism A S) (blockPrism A S))
    (track : ∀ x ∈ A, γ x ∈ A ×ˢ S) : SectionMotion A S p γ where
  map := H.map.restrictPair (prism_subset sub) (prism_subset sub) pres
  top z := by rw [PLEquiv.restrictPair_apply];exact H.top _
  bottom z h := Subtype.ext ((PLEquiv.restrictPair_apply ..).trans (congrArg Subtype.val (H.bottom _ h)))
  track := track
  section_top x hx := (PLEquiv.restrictPair_apply ..).trans (H.section_top x (sub hx))

/-- Equal maps on a shared wall glue when its target points have preimages on the
wall. The return value retains both maps pointwise. -/
theorem SectionMotion.exists_union [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (U : SectionMotion B S p γ) (V : SectionMotion A S p γ)
    (hb : IsCompactPolyhedron B) (ha : IsCompactPolyhedron A) (hs : IsCompactPolyhedron S)
    (agree : ∀ z (h : z ∈ blockPrism B S) (h' : z ∈ blockPrism A S),
      (U.map.toHomeomorph ⟨z,h⟩).val = (V.map.toHomeomorph ⟨z,h'⟩).val)
    (shared : U.map.MapsPair (blockPrism A S) (blockPrism A S)) :
    ∃ H : SectionMotion (B ∪ A) S p γ,
      (∀ z : blockPrism B S, (H.map.toHomeomorph ⟨z.val,prism_subset subset_union_left z.2⟩).val = (U.map.toHomeomorph z).val) ∧
      (∀ z : blockPrism A S, (H.map.toHomeomorph ⟨z.val,prism_subset subset_union_right z.2⟩).val = (V.map.toHomeomorph z).val) := by
  have eq : blockPrism B S ∪ blockPrism A S = blockPrism (B ∪ A) S := by
    simp only [blockPrism,union_prod]
  obtain ⟨w,wu,wv⟩ := PLEquiv.exists_union (prism_poly hb hs) (prism_poly ha hs) U.map V.map agree (by
    intro y h
    let z := U.map.toHomeomorph.symm ⟨y,h.1⟩
    have hz : U.map.toHomeomorph z = ⟨y,h.1⟩ := U.map.toHomeomorph.apply_symm_apply _
    exact ⟨z,z.2,(shared z).1 (hz ▸ h.2),(congrArg Subtype.val hz).symm⟩)
  let W := w.cast eq eq
  have onU (z : blockPrism (B ∪ A) S) (h : z.val ∈ blockPrism B S) :
      (W.toHomeomorph z).val = (U.map.toHomeomorph ⟨z.val,h⟩).val := (PLEquiv.cast_apply ..).trans (wu _ h)
  have onV (z : blockPrism (B ∪ A) S) (h : z.val ∈ blockPrism A S) :
      (W.toHomeomorph z).val = (V.map.toHomeomorph ⟨z.val,h⟩).val := (PLEquiv.cast_apply ..).trans (wv _ h)
  have tr (x) (hx : x ∈ B ∪ A) : γ x ∈ (B ∪ A) ×ˢ S :=
    hx.elim (fun h => ⟨Or.inl (U.track x h).1,(U.track x h).2⟩)
      (fun h => ⟨Or.inr (V.track x h).1,(V.track x h).2⟩)
  refine ⟨⟨W,fun z => ?_,fun z h => ?_,tr,fun x hx => ?_⟩,fun z => onU _ z.2,fun z => onV _ z.2⟩
  · rcases eq.ge z.2 with hu | hv
    · rw [onU z hu];exact U.top _
    · rw [onV z hv];exact V.top _
  · rcases eq.ge z.2 with hu | hv
    · exact Subtype.ext ((onU z hu).trans (congrArg Subtype.val (U.bottom _ h)))
    · exact Subtype.ext ((onV z hv).trans (congrArg Subtype.val (V.bottom _ h)))
  · rcases hx with hu | hv
    · exact (onU _ (atPrismTop_mem (U.track x hu))).trans (U.section_top x hu)
    · exact (onV _ (atPrismTop_mem (V.track x hv))).trans (V.section_top x hv)

end

end TopComb.MW.LinearFrame.LML
