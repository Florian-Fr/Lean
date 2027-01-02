import SphericalRips.RipsMarkedCW
import SphericalRips.RipsYdHom

/-!
# Low-degree homology of the S² attachment spaces `Y^{(7)}`, `Y^{(9)}_0`, `Y^{(9)}`

Manuscript, Sections `sec:attachments` and `sec:s2hom`. The spaces `Y^{(7)} = Y_3 ∪_{f₇} D₇`,
`Y^{(9)}_0 = Y^{(7)} ∪_{f₉} D₉` and `Y^{(9)} = Y^{(9)}_0 ∪_{f_s} D_s` are obtained by attaching disk
bundles `D = SO(3) ×_{G⁺} P` of fibre rank `4`, `6` and `3` (`Marked.Y7`, `Marked.Y9zero`,
`Marked.Y9`). This module proves:

* for any attachment `Q ∪_f D` along the boundary sphere bundle of the disk bundle of a
  configuration satisfying the hypotheses of `lem:attach` (`Attach.AttData`): it is compact,
  Hausdorff, nonempty and path-connected when `Q` is (`compactSpace_attSp`, `t2Space_attSp`,
  `pathConnectedSpace_attSp`), and the inclusion `Q → Q ∪_f D` is an isomorphism on integral
  homology in degrees `j` with `j + 1 < r`, `r` the rank of the fibre (`lowEquiv`), and onto in
  degree `r - 1` (`lowSurjective`): the relative groups vanish below the rank (the proof of
  `prop:Wpmodels`, last sentences);
* `H₁ = 0` for `Y^{(7)}`, `Y^{(9)}_0` and `Y^{(9)}` (`isZero_Y7_one`, `isZero_Y9zero_one`,
  `isZero_Y9_one`);
* `H₂(Y^{(7)}) ≅ H₂(Y^{(9)}_0) ≅ ℤ` (`Y7_two_equiv`, `Y9zero_two_equiv`), through `H₂(Y₃) ≅ ℤ`
  (`prop:Yhom`);
* `H₂(Y^{(9)}_0) → H₂(Y^{(9)})` is onto (`Y9_two_surjective`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Topology Set TauCeti
open SphericalRips.Attach SphericalRips.AttHom SphericalRips.Law SphericalRips.Conn

namespace SphericalRips.S2Hom

variable {n : ℕ} {α : ℝ} {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Eu (n + 1)}

/-! ### Point-set topology of an attachment -/

section Generic

variable (D : AttData (n + 1) α X)

/-- The balancing polytope `P(X)` is compact. -/
theorem isCompact_diskSet (D : AttData (n + 1) α X) : IsCompact (diskSet (pGauge D.inj)) := by
  have h : diskSet (pGauge D.inj) = pBody D.inj :=
    diskSet_gauge (convex_pBody _) (pBody_mem_nhds _ D.intPt) (isClosed_pBody _)
  have : ProperSpace (plane X) := FiniteDimensional.proper_real _
  rw [h]
  exact Metric.isCompact_of_isClosed_isBounded (isClosed_pBody _) (isBounded_pBody _)

/-- The disk bundle `SO(n+1) ×_{G⁺} P(X)` is compact. -/
theorem compactSpace_dStar : CompactSpace (DStar D.inj) := by
  have : CompactSpace (Disk (pGauge D.inj)) := isCompact_iff_compactSpace.mp (isCompact_diskSet D)
  have : CompactSpace (AttTot (attGrp X) (pRep D.inj) (pGauge_pRep D.inj)) :=
    inferInstanceAs (CompactSpace (SOg (n + 1) × Disk (pGauge D.inj)))
  exact inferInstanceAs (CompactSpace (Quotient (MulAction.orbitRel (attGrp X)
    (AttTot (attGrp X) (pRep D.inj) (pGauge_pRep D.inj)))))

/-- The disk bundle `SO(n+1) ×_{G⁺} P(X)` is Hausdorff. -/
theorem t2Space_dStar (hα : BandParam (n + 1) α) : T2Space (DStar D.inj) := by
  have := Marked.finite_attGrp_of hα D
  exact YdCW.t2Space_attDisk (attGrp X) (pGauge_pRep D.inj) (isDiskGauge_pGauge D.inj D.intPt)

variable {Q : Type} [TopologicalSpace Q] (f : C(SStar D.inj, Q))

/-- An attachment of the disk bundle to a compact space is compact. -/
theorem compactSpace_attSp [CompactSpace Q] : CompactSpace (AttSp (SStar D.inj) f) := by
  have := compactSpace_dStar D
  exact inferInstanceAs (CompactSpace (Quotient (attSetoid (SStar D.inj) f)))

/-- An attachment of the disk bundle to a Hausdorff space is Hausdorff: the disk bundle is
compact Hausdorff and the boundary sphere bundle is a closed cofibration. -/
theorem t2Space_attSp (hα : BandParam (n + 1) α) [T2Space Q] :
    T2Space (AttSp (SStar D.inj) f) := by
  have := compactSpace_dStar D
  have := t2Space_dStar D hα
  have hR : Set.range (TopCat.ofHom (sIncl (SStar D.inj))).hom = SStar D.inj :=
    Subtype.range_coe
  refine TauCeti.TopCat.t2Space_of_isPushout (isPushout_attSp (SStar D.inj) f).flip
    (TauCeti.TopCat.extendsDisjointOpens_of_hasHomotopyExtensionProperty _
      Topology.IsInducing.subtypeVal ?_) ?_
  · rw [hR]
    exact hasHomotopyExtensionProperty_sStar D.inj D.intPt
  · rw [hR]
    exact isClosed_sStar _ D.intPt

/-- An attachment of a nonempty space is nonempty. -/
theorem nonempty_attSp [Nonempty Q] : Nonempty (AttSp (SStar D.inj) f) :=
  ⟨attIn (SStar D.inj) f (Classical.arbitrary Q)⟩

/-- The attachment data of `Q ∪_f D`, in the form used by the excision results. -/
theorem isAttachment_attSp' :
    IsAttachment (attSphere (attGrp X) (pRep D.inj) (pGauge_pRep D.inj))
      (Y := TopCat.of (AttSp (SStar D.inj) f)) (Set.range (attIn (SStar D.inj) f))
      (TopCat.ofHom (attDk (SStar D.inj) f)) :=
  isAttachment_attSp _ _ (isClosed_sStar D.inj D.intPt)

/-- `Q` is homeomorphic to its image in `Q ∪_f D`. -/
def attInHomeo : Q ≃ₜ Set.range (attIn (SStar D.inj) f) :=
  (isClosedEmbedding_attIn _ f (isClosed_sStar D.inj D.intPt)).isEmbedding.toHomeomorph

/-- An attachment of a path-connected space along a nonzero fibre is path-connected. -/
theorem pathConnectedSpace_attSp [PathConnectedSpace Q] (hr : 0 < Module.finrank ℝ (plane X)) :
    PathConnectedSpace (AttSp (SStar D.inj) f) := by
  have : Nontrivial (plane X) := Module.nontrivial_of_finrank_pos hr
  have : PathConnectedSpace (Set.range (attIn (SStar D.inj) f)) :=
    (attInHomeo D f).surjective.pathConnectedSpace (attInHomeo D f).continuous
  have : PathConnectedSpace (SOg (n + 1)) := inferInstance
  exact Mono.pathConnectedSpace_attach (attGrp X) (pRep D.inj) (pGauge_pRep D.inj)
    (isDiskGauge_pGauge D.inj D.intPt) (isAttachment_attSp' D f)

/-! ### Homology below the rank -/

/-- The map `Hⱼ(Q) → Hⱼ(Q ∪_f D)` induced by the inclusion, through the homeomorphism of `Q`
with its image. -/
abbrev inclMap (j : ℕ) : Hz Q j →+ Hz (AttSp (SStar D.inj) f) j :=
  (Mono.subMap (Y := TopCat.of (AttSp (SStar D.inj) f)) (Q := Set.range (attIn (SStar D.inj) f))
    j).toAddMonoidHom.comp (Mono.homologyAddEquivOfHomeo (attInHomeo D f) j).toAddMonoidHom

/-- Below the rank, `Hⱼ(Q) → Hⱼ(Q ∪_f D)` is onto. -/
theorem lowSurjective (hα : BandParam (n + 1) α) {j : ℕ}
    (hj : j < Module.finrank ℝ (plane X)) : Function.Surjective (inclMap D f j) := by
  have := Marked.finite_attGrp_of hα D
  exact (attach_subspace_surjective (attGrp X) (pRep D.inj) (pGauge_pRep D.inj)
    (isDiskGauge_pGauge D.inj D.intPt) (isAttachment_attSp' D f) hj).comp
    (Mono.homologyAddEquivOfHomeo (attInHomeo D f) j).surjective

/-- Two below the rank, `Hⱼ(Q) → Hⱼ(Q ∪_f D)` is bijective. -/
theorem lowBijective (hα : BandParam (n + 1) α) {j : ℕ}
    (hj : j + 1 < Module.finrank ℝ (plane X)) : Function.Bijective (inclMap D f j) := by
  have := Marked.finite_attGrp_of hα D
  refine ⟨?_, lowSurjective D f hα (by omega)⟩
  exact (attach_subspace_injective (attGrp X) (pRep D.inj) (pGauge_pRep D.inj)
    (isDiskGauge_pGauge D.inj D.intPt) (isAttachment_attSp' D f) hj).comp
    (Mono.homologyAddEquivOfHomeo (attInHomeo D f) j).injective

/-- **Two below the rank of the fibre, attaching the disk bundle does not change integral
homology**: `Hⱼ(Q) ≅ Hⱼ(Q ∪_f D)` through the inclusion. -/
def lowEquiv (hα : BandParam (n + 1) α) (j : ℕ) (hj : j + 1 < Module.finrank ℝ (plane X)) :
    Hz Q j ≃+ Hz (AttSp (SStar D.inj) f) j :=
  AddEquiv.ofBijective (inclMap D f j) (lowBijective D f hα hj)

theorem lowEquiv_apply (hα : BandParam (n + 1) α) (j : ℕ)
    (hj : j + 1 < Module.finrank ℝ (plane X)) (x : Hz Q j) :
    lowEquiv D f hα j hj x = inclMap D f j x := rfl

end Generic

/-! ### The spaces `Y^{(7)}`, `Y^{(9)}_0`, `Y^{(9)}` -/

open SphericalRips.Marked

/-- The space `Y^{(5)} = Y_3`. -/
abbrev Y5 : Type := Yd (k := 1) le_rfl

theorem finrank_plane_seven : Module.finrank ℝ (plane (pyramid 7)) = 4 := by
  rw [finrank_plane_of bandParam_seven attData_seven, card_pyramid7]

theorem finrank_plane_nonagon : Module.finrank ℝ (plane (pyramid 9)) = 6 := by
  rw [finrank_plane_of bandParam_nine attData_nonagon]
  simp

theorem finrank_plane_stack : Module.finrank ℝ (plane stack) = 3 := by
  rw [finrank_plane_of bandParam_nine attData_stack, card_stackIdx]

instance compactSpace_Y7 : CompactSpace Y7 := compactSpace_attSp attData_seven fSeven
instance t2Space_Y7 : T2Space Y7 := t2Space_attSp attData_seven fSeven bandParam_seven
instance nonempty_Y7 : Nonempty Y7 := nonempty_attSp attData_seven fSeven
instance pathConnectedSpace_Y7 : PathConnectedSpace Y7 :=
  pathConnectedSpace_attSp attData_seven fSeven (by rw [finrank_plane_seven]; norm_num)

instance compactSpace_Y9zero : CompactSpace Y9zero := compactSpace_attSp attData_nonagon fNine
instance t2Space_Y9zero : T2Space Y9zero := t2Space_attSp attData_nonagon fNine bandParam_nine
instance nonempty_Y9zero : Nonempty Y9zero := nonempty_attSp attData_nonagon fNine
instance pathConnectedSpace_Y9zero : PathConnectedSpace Y9zero :=
  pathConnectedSpace_attSp attData_nonagon fNine (by rw [finrank_plane_nonagon]; norm_num)

instance compactSpace_Y9 : CompactSpace Y9 := compactSpace_attSp attData_stack fStackZero
instance t2Space_Y9 : T2Space Y9 := t2Space_attSp attData_stack fStackZero bandParam_nine
instance nonempty_Y9 : Nonempty Y9 := nonempty_attSp attData_stack fStackZero
instance pathConnectedSpace_Y9 : PathConnectedSpace Y9 :=
  pathConnectedSpace_attSp attData_stack fStackZero (by rw [finrank_plane_stack]; norm_num)

/-- `Hⱼ(Y₃) ≅ Hⱼ(Y^{(7)})` for `j ≤ 2` (the heptagonal bundle has rank four). -/
def Y7LowEquiv (j : ℕ) (hj : j ≤ 2) : Hz Y5 j ≃+ Hz Y7 j :=
  lowEquiv attData_seven fSeven bandParam_seven j (by rw [finrank_plane_seven]; omega)

/-- `Hⱼ(Y^{(7)}) ≅ Hⱼ(Y^{(9)}_0)` for `j ≤ 4` (the nonagonal bundle has rank six). -/
def Y9zeroLowEquiv (j : ℕ) (hj : j ≤ 4) : Hz Y7 j ≃+ Hz Y9zero j :=
  lowEquiv attData_nonagon fNine bandParam_nine j (by rw [finrank_plane_nonagon]; omega)

/-- `H₁(Y^{(9)}_0) ≅ H₁(Y^{(9)})` (the stack bundle has rank three). -/
def Y9OneEquiv : Hz Y9zero 1 ≃+ Hz Y9 1 :=
  lowEquiv attData_stack fStackZero bandParam_nine 1 (by rw [finrank_plane_stack]; omega)

theorem isZero_Y5_one : IsZero (Hz Y5 1) := Yd.isZero_Yd_one_uncond le_rfl

theorem isZero_of_addEquiv {A B : ModuleCat.{0} ℤ} (e : A ≃+ B) (hA : IsZero A) : IsZero B := by
  rw [ModuleCat.isZero_iff_subsingleton] at hA ⊢
  exact e.symm.injective.subsingleton

/-- **`H₁(Y^{(7)}) = 0`.** -/
theorem isZero_Y7_one : IsZero (Hz Y7 1) := isZero_of_addEquiv (Y7LowEquiv 1 (by norm_num))
  isZero_Y5_one

/-- **`H₁(Y^{(9)}_0) = 0`.** -/
theorem isZero_Y9zero_one : IsZero (Hz Y9zero 1) :=
  isZero_of_addEquiv (Y9zeroLowEquiv 1 (by norm_num)) isZero_Y7_one

/-- **`H₁(Y^{(9)}) = 0`.** -/
theorem isZero_Y9_one : IsZero (Hz Y9 1) := isZero_of_addEquiv Y9OneEquiv isZero_Y9zero_one

/-- **`H₂(Y^{(7)}) ≅ ℤ`**, through `H₂(Y₃) ≅ ℤ` (`prop:Yhom`, `prop:Wpmodels`). -/
theorem Y7_two_equiv : Nonempty (Hz Y7 2 ≃+ ℤ) := by
  obtain ⟨e, -⟩ := Yd.exists_Yd_two_int
  exact ⟨(Y7LowEquiv 2 le_rfl).symm.trans e⟩

/-- **`H₂(Y^{(9)}_0) ≅ ℤ`** (`prop:Wpmodels`). -/
theorem Y9zero_two_equiv : Nonempty (Hz Y9zero 2 ≃+ ℤ) := by
  obtain ⟨e⟩ := Y7_two_equiv
  exact ⟨(Y9zeroLowEquiv 2 (by norm_num)).symm.trans e⟩

/-- **`H₂(Y^{(9)}_0) → H₂(Y^{(9)})` is onto**: the stack bundle has rank three. -/
theorem Y9_two_surjective : Function.Surjective (inclMap attData_stack fStackZero 2) :=
  lowSurjective attData_stack fStackZero bandParam_nine (by rw [finrank_plane_stack]; omega)

end SphericalRips.S2Hom
