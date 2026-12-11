module

public import TopComb.MW.LML.CupPair
public import TopComb.MW.LML.Assembly
public import TopComb.MW.LML.AssemblyPair
public import TopComb.MW.PLB.Support

@[expose] public section

/-!
# The moving-disk framing transition

The corrected tube and lower chart specify a PL parametrization of the entire moving ribbon
in the bottom face. Its transition relative to any initial disk trivialization is a specific
PL automorphism of the normalized rim. An ambient extension of that transition gives exactly
the prescribed disk parametrization. Changing the tube framing composes both parametrizations
in their original coordinates.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric TauCeti Model SwapModel TopComb.MW.LML

variable {d ni nr k : ℕ} {D : SurgeryData d ni nr k}
  {A : (Fin (k + 1) → ℝ) × ℝ → Fin nr → ℝ} {T : ParametrizedTube D A} {C : VerticalCut D}

/-- The model and surgery use the same ambient and moving-sheet dimensions. -/
theorem upperPair_dimensions (D : SurgeryData d ni nr k) :
    k + D.q' + D.ca + D.β + 2 = d ∧ k + 1 + (D.q' + D.ca) = ni := by
  have := D.whitney_i
  have := D.whitney_r
  have := D.pair
  dsimp [SurgeryData.q', SurgeryData.ca, SurgeryData.β]
  omega

theorem upperFace_sub_slab (D : SurgeryData d ni nr k) :
    upperFace k D.q' D.ca D.β ⊆ modelSlab k D.q' D.ca D.β := by
  intro z hz
  have ha : z ∈ upperAmbient k D.q' D.ca D.β :=
    plBoundary_subset _ _ (upperAmbient_face_sub hz)
  have hs : z.s = 1 / 2 := hz.1
  exact ⟨((upperAmbient_eq_upperBox D) ▸ ha).1, hs.le⟩

/-- The seam face carries the actual parametrization prescribed by the corrected lower map. -/
def fixedSeamEquiv (Q : FixedChart T) (C : VerticalCut D) :
    PLEquiv (upperFace k D.q' D.ca D.β) (lowerMap Q C '' upperFace k D.q' D.ca D.β) :=
  PLEquiv.ofInjOn' ((upperBase_ball.of_plEquiv upperFaceEquiv).isCompactPolyhedron')
    ((lowerMap_pl Q C).isPLOn.mono (upperFace_sub_slab D))
    ((lowerMap_inj Q C).mono (upperFace_sub_slab D)) rfl

theorem fixedSeamEquiv_apply (Q : FixedChart T) (C : VerticalCut D) (z : upperFace k D.q' D.ca D.β) :
    ((fixedSeamEquiv Q C).toHomeomorph z : (Fin nr → ℝ) × (Fin (d - nr) → ℝ)) = lowerMap Q C z :=
  PLEquiv.ofInjOn'_apply _ _ _ _ z

/-- The trace of a compatible sheet map on the face follows from its pointwise agreement and
the exact preimage of the sheet under the lower chart. -/
theorem sheet_maps_seam {N : UpperRegion C} (Q : FixedChart T)
    (g : PLEquiv (upperMoving k D.q' D.ca D.β) (N.carrier ∩ D.fi '' Cube ni))
    (agree : ∀ z (_hf : z ∈ upperFace k D.q' D.ca D.β) (hs : z ∈ upperMoving k D.q' D.ca D.β),
      (g.toHomeomorph ⟨z, hs⟩ : (Fin nr → ℝ) × (Fin (d - nr) → ℝ)) = lowerMap Q C z) :
    g.MapsPair (upperFace k D.q' D.ca D.β) (lowerMap Q C '' upperFace k D.q' D.ca D.β) := by
  intro p
  constructor
  · rintro ⟨z, hz, he⟩
    have hzfi : lowerMap Q C z ∈ D.fi '' Cube ni := he ▸ (g.toHomeomorph p).2.2
    have hzslab := upperFace_sub_slab D hz
    have hs : z ∈ upperMoving k D.q' D.ca D.β :=
      ⟨⟨hzslab.1, (show z.s = 1 / 2 from hz.1).ge⟩, (lowerMap_moving Q C hzslab).1 hzfi⟩
    have eq := g.toHomeomorph.injective (Subtype.ext ((agree z hz hs).trans he))
    exact (congrArg Subtype.val eq : z = p.val) ▸ hz
  · intro hf
    rw [agree _ hf p.2]
    exact mem_image_of_mem _ hf

/-- The moving ribbon in the marked target face. -/
def seamTrace (Q : FixedChart T) (C : VerticalCut D) : Set ((Fin nr → ℝ) × (Fin (d - nr) → ℝ)) :=
  (lowerMap Q C '' upperFace k D.q' D.ca D.β) ∩ D.fi '' Cube ni

theorem upperCupMap_mem_face {k q ca β : ℕ} {p : Wsp k q ca} (hp : p ∈ diskRim k (q + ca)) :
    upperCupMap (β := β) p ∈ upperFace k q ca β ∧ upperCupMap (β := β) p ∈ upperMoving k q ca β := by
  have hD := diskRim_subset hp
  have hm := image_upperCupMap ▸ mem_image_of_mem (upperCupMap (β := β)) hD
  exact ⟨(upperMoving_face_iff hm).2 ((upperCupMap_seam_iff p hD.1).2 hp.1), hm⟩

/-- The terminal product map, normalized to a unit transverse cube. -/
def seamRibbonMap (Q : FixedChart T) (C : VerticalCut D) (p : Wsp k D.q' D.ca) :=
  lowerMap Q C (upperCupMap p)

theorem image_seamRibbonMap (Q : FixedChart T) (C : VerticalCut D) :
    seamRibbonMap Q C '' diskRim k (D.q' + D.ca) = seamTrace Q C := by
  ext y
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨hf, hm⟩ := upperCupMap_mem_face (β := D.β) hp
    exact ⟨⟨_, hf, rfl⟩, (lowerMap_moving Q C (upperFace_sub_slab D hf)).2 hm.2⟩
  · rintro ⟨⟨z, hf, rfl⟩, hs⟩
    have hsl := upperFace_sub_slab D hf
    have hm : z ∈ upperMoving k D.q' D.ca D.β :=
      ⟨⟨hsl.1, (show z.s = 1 / 2 from hf.1).ge⟩, (lowerMap_moving Q C hsl).1 hs⟩
    obtain ⟨p, hp, he⟩ := image_upperCupMap.symm ▸ hm
    have hbd : p.1 ∈ CubeBd (k + 1) := (upperCupMap_seam_iff p hp.1).1
      ((congrArg Pt.s he).trans (show z.s = 1 / 2 from hf.1))
    exact ⟨p, ⟨hbd, hp.2⟩, congrArg (lowerMap Q C) he⟩

/-- The product ribbon of the corrected lower chart is parametrized pointwise by the normalized rim. -/
def seamRibbonEquiv (Q : FixedChart T) (C : VerticalCut D) :
    PLEquiv (diskRim k (D.q' + D.ca)) (seamTrace Q C) := by
  have hmaps : MapsTo (upperCupMap (β := D.β)) (diskRim k (D.q' + D.ca)) (modelSlab k D.q' D.ca D.β) :=
    fun _ hp => upperFace_sub_slab D (upperCupMap_mem_face hp).1
  have hpoly : IsCompactPolyhedron (diskRim k (D.q' + D.ca)) :=
    UKCollar.isCompactPolyhedron_prod (L4.isCompactPolyhedron_sphere _) (isCell_closedBall_zero 1).isCompactPolyhedron
  exact PLEquiv.ofInjOn' hpoly ((lowerMap_pl Q C).isPLOn.comp (isPLOn_upperCupMap.mono (subset_univ _)) hmaps)
    ((lowerMap_inj Q C).comp (upperCupMap_inj.mono diskRim_subset) hmaps) (image_seamRibbonMap Q C)

theorem seamRibbonEquiv_apply (Q : FixedChart T) (C : VerticalCut D) (p : diskRim k (D.q' + D.ca)) :
    ((seamRibbonEquiv Q C).toHomeomorph p : (Fin nr → ℝ) × (Fin (d - nr) → ℝ)) =
      lowerMap Q C (toPt (1 / 2) p.val.1 ((2 : ℝ) • p.val.2)) :=
  (PLEquiv.ofInjOn'_apply _ _ _ _ p).trans (congrArg (lowerMap Q C) (upperCupMap_rim p.property.1 p.val.2))

/-- A change of the normalized rim extends if it is the exact restriction of a PL product
automorphism. -/
def RimExtends {k p : ℕ} (δ : PLEquiv (diskRim k p) (diskRim k p)) : Prop :=
  ∃ H : PLEquiv (Cube (k + 1) ×ˢ Cube p) (Cube (k + 1) ×ˢ Cube p), ∀ x : diskRim k p,
    (H.toHomeomorph ⟨x, diskRim_subset x.property⟩ : (Fin (k + 1) → ℝ) × (Fin p → ℝ)) =
      δ.toHomeomorph x

private theorem boundary_product {k p : ℕ} :
    diskRim k p ∪ (Cube (k + 1) ×ˢ CubeBd p) =
      plBoundary (k + p + 1) (Cube (k + 1) ×ˢ Cube p) := by
  have hn : k + p + 1 = k + 1 + (p + 0) := by omega
  rw [hn]
  ext x
  by_cases hx : x ∈ Cube (k + 1) ×ˢ Cube p
  · rw [cupProduct_boundary_iff (q := p) (ca := 0) hx]
    change ((x.1 ∈ CubeBd (k + 1) ∧ x.2 ∈ Cube p) ∨ (x.1 ∈ Cube (k + 1) ∧ x.2 ∈ CubeBd p)) ↔ _
    simp only [hx.1, hx.2, true_and, and_true]
  · refine ⟨fun h => (hx ?_).elim, fun h => (hx (plBoundary_subset _ _ h)).elim⟩
    rcases h with h | h
    · exact diskRim_subset h
    · exact ⟨h.1, sphere_subset_closedBall h.2⟩

/-- A rim change fixing every point with transverse coordinate on its boundary always extends.
The complementary boundary map is the identity, and Alexander extension fills the product. -/
theorem rimExtends_of_fixes_corner {k p : ℕ} (δ : PLEquiv (diskRim k p) (diskRim k p))
    (fixed : ∀ x : diskRim k p, x.val.2 ∈ CubeBd p →
      (δ.toHomeomorph x : (Fin (k + 1) → ℝ) × (Fin p → ℝ)) = x.val) : RimExtends δ := by
  let S := Cube (k + 1) ×ˢ CubeBd p
  have hR : IsCompactPolyhedron (diskRim k p) := UKCollar.isCompactPolyhedron_prod
    (L4.isCompactPolyhedron_sphere _) (isCell_closedBall_zero 1).isCompactPolyhedron
  have hS : IsCompactPolyhedron S := UKCollar.isCompactPolyhedron_prod
    (isCell_closedBall_zero 1).isCompactPolyhedron (L4.isCompactPolyhedron_sphere _)
  obtain ⟨b, hb, _⟩ := PLEquiv.exists_union hR hS δ (PLEquiv.refl S)
    (fun x hx hs => fixed ⟨x, hx⟩ hs.2)
    (fun y hy => ⟨y, hy.1, hy.2, (fixed ⟨y, hy.1⟩ hy.2.2).symm⟩)
  have hball : IsPLBallE (k + p + 1) (Cube (k + 1) ×ˢ Cube p) := by
    rw [show k + p + 1 = k + 1 + (p + 0) by omega]
    exact cupProduct_ball
  obtain ⟨H, hH⟩ := PLEquiv.exists_extend_plBoundary hball hball (b.cast boundary_product boundary_product)
  refine ⟨H, fun x => ?_⟩
  rw [hH _ (boundary_product.le (Or.inl x.property)), PLEquiv.cast_apply, hb _ x.property]

/-- Extendibility depends only on the action on the corner sphere product.
Rim maps may differ throughout the interiors of the transverse disks. -/
theorem rimExtends_of_agrees_on_corner {k p : ℕ} {δ δ' : PLEquiv (diskRim k p) (diskRim k p)}
    (hδ : RimExtends δ)
    (agree : ∀ x : diskRim k p, x.val.2 ∈ CubeBd p → δ'.toHomeomorph x = δ.toHomeomorph x) :
    RimExtends δ' := by
  let a := δ'.trans δ.symm
  have ha : RimExtends a := rimExtends_of_fixes_corner a fun x hx => by
    change (δ.toHomeomorph.symm (δ'.toHomeomorph x) : (Fin (k + 1) → ℝ) × (Fin p → ℝ)) = _
    rw [agree x hx, Homeomorph.symm_apply_apply]
  obtain ⟨H, hh⟩ := hδ
  obtain ⟨K, hk⟩ := ha
  refine ⟨K.trans H, fun x => ?_⟩
  have hK : K.toHomeomorph ⟨x, diskRim_subset x.property⟩ =
      ⟨a.toHomeomorph x, diskRim_subset (a.toHomeomorph x).property⟩ := Subtype.ext (hk x)
  change (H.toHomeomorph (K.toHomeomorph _) : (Fin (k + 1) → ℝ) × (Fin p → ℝ)) = _
  rw [hK, hh]
  exact congrArg Subtype.val (δ.toHomeomorph.apply_symm_apply (δ'.toHomeomorph x))

section Transition

variable {k p : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {P R : Set F}
  (G₀ : PLEquiv (Cube (k + 1) ×ˢ Cube p) P) (r : PLEquiv (diskRim k p) R)
  (hR : R ⊆ P) (trace : G₀.MapsPair (diskRim k p) R)

/-- The prescribed rim map, expressed in the coordinates of an initial disk trivialization. -/
def rimTransition : PLEquiv (diskRim k p) (diskRim k p) :=
  r.trans (G₀.restrictPair diskRim_subset hR trace).symm

theorem rimTransition_apply (x : diskRim k p) :
    (G₀.toHomeomorph ⟨(rimTransition G₀ r hR trace).toHomeomorph x,
      diskRim_subset ((rimTransition G₀ r hR trace).toHomeomorph x).property⟩ : F) = r.toHomeomorph x := by
  let g := G₀.restrictPair diskRim_subset hR trace
  exact (PLEquiv.restrictPair_apply G₀ diskRim_subset hR trace (g.toHomeomorph.symm (r.toHomeomorph x))).symm.trans
    (congrArg Subtype.val (g.toHomeomorph.apply_symm_apply (r.toHomeomorph x)))

/-- Changing the boundary framing composes the transition with exactly that change, including
its action on the base coordinate away from the zero section. -/
theorem rimTransition_reparametrize (b : PLEquiv (diskRim k p) (diskRim k p)) (x : diskRim k p) :
    (rimTransition G₀ (b.trans r) hR trace).toHomeomorph x =
      (rimTransition G₀ r hR trace).toHomeomorph (b.toHomeomorph x) := rfl

/-- A transition extends precisely when the requested parametrization can be realized with its
original boundary values. Both directions compare the given PL maps pointwise. -/
theorem framed_iff_transition_extends :
    (∃ G : PLEquiv (Cube (k + 1) ×ˢ Cube p) P, ∀ x : diskRim k p,
      (G.toHomeomorph ⟨x, diskRim_subset x.property⟩ : F) = r.toHomeomorph x) ↔
    RimExtends (rimTransition G₀ r hR trace) := by
  constructor
  · rintro ⟨G, hg⟩
    refine ⟨G.trans G₀.symm, fun x => ?_⟩
    let y := (rimTransition G₀ r hR trace).toHomeomorph x
    suffices (G.trans G₀.symm).toHomeomorph ⟨x, diskRim_subset x.property⟩ = ⟨y, diskRim_subset y.property⟩ from
      congrArg Subtype.val this
    apply G₀.toHomeomorph.injective
    apply Subtype.ext
    change (G₀.toHomeomorph (G₀.toHomeomorph.symm (G.toHomeomorph _)) : F) = _
    rw [Homeomorph.apply_symm_apply, hg, rimTransition_apply]
  · rintro ⟨H, hh⟩
    refine ⟨H.trans G₀, fun x => ?_⟩
    let y := (rimTransition G₀ r hR trace).toHomeomorph x
    have he : H.toHomeomorph ⟨x, diskRim_subset x.property⟩ = ⟨y, diskRim_subset y.property⟩ := Subtype.ext (hh x)
    change (G₀.toHomeomorph (H.toHomeomorph _) : F) = _
    rw [he]
    exact rimTransition_apply _ _ _ _ x

end Transition

end TopComb.MW.LinearFrame.LML
