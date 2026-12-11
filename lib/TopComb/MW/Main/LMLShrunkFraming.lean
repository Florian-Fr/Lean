module

public import TopComb.MW.Main.LMLBoundaryRibbons
public import TopComb.MW.LML.RimCompression
public import TopComb.MW.LML.BlockZeroCenters

@[expose] public section

/-!
# A marked upper disk after shrinking the lower ribbon

Shrinking the annular tube and the vertical transverse cube turns the
small-radius boundary comparison into a comparison of the full marked rim.
The initial chart agrees at every boundary zero. In dimension zero its
transition automatically preserves both blocks.
-/

noncomputable section

open Set Metric Filter Topology TauCeti

namespace TopComb.MW.LinearFrame.LML

variable {k p : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E}

/-- A linear-on-the-rim compression sends precisely the entire rim onto the
given subribbon after the disk parametrization. -/
theorem compressedDisk_mapsRim (G : PLEquiv (Cube (k+1) ×ˢ Cube p) P)
    (K : PLEquiv (Cube (k+1) ×ˢ Cube p) (Cube (k+1) ×ˢ Cube p)) {ρ : ℝ} (hρ : 0 < ρ) (h1 : ρ ≤ 1)
    (hK : ∀ u : diskRim k p, (K.toHomeomorph ⟨u,diskRim_subset u.property⟩ : (Fin (k+1) → ℝ) × (Fin p → ℝ))
      = (scaleRim ρ hρ h1 u).val) :
    (K.trans G).MapsPair (diskRim k p) (ribbonRadius (diskRibbonChart G) ρ) := by
  have hv (u : diskRim k p) : K.toHomeomorph ⟨u,diskRim_subset u.property⟩ =
      ⟨scaleRim ρ hρ h1 u,diskRim_subset (scaleRim ρ hρ h1 u).property⟩ := Subtype.ext (hK u)
  intro z
  constructor
  · rintro ⟨u,hu,hun⟩
    obtain ⟨v,rfl⟩ := exists_scaleRim_of_norm_le hρ h1 u hun
    rw [diskRibbonChart_apply] at hu
    change (G.toHomeomorph _ : E) = G.toHomeomorph (K.toHomeomorph z) at hu
    have hz := K.toHomeomorph.injective ((hv v).trans (G.toHomeomorph.injective (Subtype.ext hu)))
    exact hz ▸ v.property
  · intro hz
    let u : diskRim k p := ⟨z,hz⟩
    refine ⟨scaleRim ρ hρ h1 u,?_,?_⟩
    · rw [diskRibbonChart_apply,← hv]
      rfl
    · change ‖ρ • u.val.2‖ ≤ ρ
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hρ]
      exact mul_le_of_le_one_right hρ.le (mem_closedBall_zero_iff.1 u.property.2)

variable {d ni nr : ℕ} {D : SurgeryData d ni nr k} {A : (Fin (k+1) → ℝ) × ℝ → Fin nr → ℝ}
    {T : ParametrizedTube D A}

/-- From any fixed-sheet parametrization, choose a positive shrinking factor and construct
a disk chart on the actual upper moving sheet. The whole rim is correct setwise and its
zero section agrees pointwise with the new lower chart. -/
theorem exists_shrunk_upper_disk (Q : FixedChart T) (hend : ∀ x ∈ CubeBd (k+1), A (x,1) = D.u x)
    (hdim : 2*k+3 ≤ ni+nr-d) (hq : 0 < D.q') :
    ∃ (ρ : ℝ) (hρ : 0 < ρ) (h1 : ρ ≤ 1) (C : CutCoordinates D)
      (N : UpperRegion (C.toVerticalCut.shrink ρ hρ h1)),
      let Q' := Q.shrink ρ hρ h1 hq
      let C' := C.toVerticalCut.shrink ρ hρ h1
      let P := N.carrier ∩ D.fi '' Cube ni
      IsProperBallPair d ni N.carrier P ∧ lowerMap Q' C' '' upperFace k D.q' D.ca D.β ⊆ plBoundary d N.carrier ∧
      ∃ G : PLEquiv (Cube (k+1) ×ˢ Cube (D.q'+D.ca)) P, G.MapsPair (diskRim k (D.q'+D.ca)) (seamTrace Q' C') ∧
        ∀ x : CubeBd (k+1), (G.toHomeomorph ⟨(x.val,0),sphere_subset_closedBall x.property,mem_closedBall_self zero_le_one⟩ :
          (Fin nr → ℝ) × (Fin (d-nr) → ℝ)) = (seamRibbonEquiv Q' C').toHomeomorph (zeroOfRim x (D.q'+D.ca)) := by
  obtain ⟨C,S,B,G,hP,hG,hzero,hsmall⟩ := TopComb.MW.LML.exists_upper_ribbon_comparisons Q hend hdim
  obtain ⟨ρ,⟨F,hF,hfix⟩,hρ,h1⟩ := (hsmall.and (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
  let c := C.toVerticalCut
  let Q' := Q.shrink ρ hρ h1.le hq
  let C' := c.shrink ρ hρ h1.le
  let N := B.toUpperRegion.ofShrink ρ hρ h1.le
  obtain ⟨K,hK⟩ := exists_rimCompression k (D.q'+D.ca) ρ hρ h1.le
  let G' := (K.trans G).trans F
  have hpair := (compressedDisk_mapsRim G K hρ h1.le hK).trans hF
  have hface := (shrinkFace_subset Q c ρ hρ h1.le hq).trans (B.seam_subset_boundary subset_union_left hP.1.1)
  refine ⟨ρ,hρ,h1.le,C,N,hP,hface,G',?_,fun x => ?_⟩
  · exact (seamTrace_shrink Q c ρ hρ h1.le hq).symm ▸ hpair
  · let z := zeroOfRim x (D.q'+D.ca)
    have hsz : scaleRim ρ hρ h1.le z = z := Subtype.ext (Prod.ext rfl (smul_zero _))
    have hkz : K.toHomeomorph ⟨z,diskRim_subset z.property⟩ = ⟨z,diskRim_subset z.property⟩ :=
      Subtype.ext ((hK z).trans (congrArg Subtype.val hsz))
    let w := G.toHomeomorph ⟨z,diskRim_subset z.property⟩
    have hwm : w.val ∈ S.moving := (hG _).2 ⟨sphere_subset_closedBall x.property,rfl⟩
    change (F.toHomeomorph (G.toHomeomorph (K.toHomeomorph ⟨z,diskRim_subset z.property⟩)) :
      (Fin nr → ℝ) × (Fin (d-nr) → ℝ)) = _
    rw [hkz,hfix w hwm,hzero x,seamRibbonEquiv_shrink Q c ρ hρ h1.le hq z,hsz]

/-- In surgery dimension zero the prescribed pair of centers already pins down both
normal blocks. The initial unframed upper neighborhood exists after shrinking. -/
theorem exists_shrunk_unframed_zero {D : SurgeryData d ni nr 0} {A : (Fin 1 → ℝ) × ℝ → Fin nr → ℝ}
    {T : ParametrizedTube D A} (Q : FixedChart T) (hend : ∀ x ∈ CubeBd 1, A (x,1) = D.u x)
    (hdim : 3 ≤ ni+nr-d) (hq : 0 < D.q') :
    ∃ (ρ : ℝ) (hρ : 0 < ρ) (h1 : ρ ≤ 1), Nonempty (UnframedUpperNeighborhood (Q.shrink ρ hρ h1 hq)) := by
  obtain ⟨ρ,hρ,h1,C,N,hP,hface,G,tr,hzero⟩ := exists_shrunk_upper_disk Q hend hdim hq
  let Q' := Q.shrink ρ hρ h1 hq
  let c := C.toVerticalCut.shrink ρ hρ h1
  let r := seamRibbonEquiv Q' c
  have sub : seamTrace Q' c ⊆ N.carrier ∩ D.fi '' Cube ni := fun _ h =>
    ⟨plBoundary_subset _ _ (hface h.1),h.2⟩
  refine ⟨ρ,hρ,h1,⟨⟨c,N,hP,hface,G,tr,isBlockRim_of_zero _ fun x => ?_⟩⟩⟩
  let z := zeroOfRim x (D.q'+D.ca)
  have heq := G.toHomeomorph.injective (Subtype.ext ((rimTransition_apply G r sub tr z).trans (hzero x).symm))
  apply Subtype.ext
  exact congrArg (fun u : Cube 1 ×ˢ Cube (D.q'+D.ca) => u.val) heq

end TopComb.MW.LinearFrame.LML
