module

public import TopComb.MW.Main.LMLDiskBlocks
public import TopComb.MW.Main.LMLShrunkFraming

@[expose] public section

/-! # Prescribing all boundary blocks in the unframed upper neighborhood -/

noncomputable section

open Set Metric Filter Topology TauCeti

namespace TopComb.MW.LinearFrame.LML

variable {d ni nr k : ℕ} {D : SurgeryData d ni nr k}
    {A : (Fin (k+1) → ℝ) × ℝ → Fin nr → ℝ} {T : ParametrizedTube D A}

/-- For a positive-dimensional surgery core, match the prescribed blocks of the
lower ribbon on the boundary of an actual moving disk after one positive shrinking. -/
theorem exists_shrunk_unframed_pos (hk : 0 < k) (Q : FixedChart T)
    (hend : ∀ x ∈ CubeBd (k+1), A (x,1) = D.u x) (hdim : 2*k+3 ≤ ni+nr-d) (hq : 0 < D.q') :
    ∃ (ρ : ℝ) (hρ : 0 < ρ) (h1 : ρ ≤ 1), Nonempty (UnframedUpperNeighborhood (Q.shrink ρ hρ h1 hq)) := by
  obtain ⟨C,S,B,hP,_,hface,_⟩ := TopComb.MW.LML.exists_proper_upper_neighborhood Q hend hdim
  obtain ⟨G,_,_⟩ := S.exists_initialDiskProduct hend hdim B hP.1.1 hP.1.2.1
  let c := C.toVerticalCut
  let r := seamRibbonEquiv Q c
  have hp : 3 ≤ D.q'+D.ca := by dsimp [SurgeryData.q']; omega
  have hR : seamTrace Q c ⊆ plBoundary (k+1+(D.q'+D.ca)) B.trace := by
    intro y hy
    rw [(upperPair_dimensions D).2]
    exact hP.2.le ⟨⟨plBoundary_subset _ _ (hface hy.1),hy.2⟩,hface hy.1⟩
  obtain ⟨L,tri,he⟩ := exists_diskRibbonBlocks hk hp G r hR
  obtain ⟨ρ,⟨F,rad,zero,marks⟩,hρ,h1⟩ := (he.and (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
  let Q' := Q.shrink ρ hρ h1.le hq
  let c' := c.shrink ρ hρ h1.le
  let r' := seamRibbonEquiv Q' c'
  let N := B.toUpperRegion.ofShrink ρ hρ h1.le
  obtain ⟨K,hK⟩ := exists_rimCompression k (D.q'+D.ca) ρ hρ h1.le
  let G' := (K.trans G).trans F
  have face := (shrinkFace_subset Q c ρ hρ h1.le hq).trans hface
  have tr : G'.MapsPair (diskRim k (D.q'+D.ca)) (seamTrace Q' c') :=
    (seamTrace_shrink Q c ρ hρ h1.le hq).symm ▸ (compressedDisk_mapsRim G K hρ h1.le hK).trans rad
  have sub : seamTrace Q' c' ⊆ N.carrier ∩ D.fi '' Cube ni :=
    fun _ h => ⟨plBoundary_subset _ _ (face h.1),h.2⟩
  let δ := rimTransition G' r' sub tr
  let sc := scaleRim (k := k) (p := D.q'+D.ca) ρ hρ h1.le
  have fv (z : diskRim k (D.q'+D.ca)) :
      (G'.toHomeomorph ⟨z,diskRim_subset z.2⟩ : (Fin nr → ℝ) × (Fin (d-nr) → ℝ)) =
        F.toHomeomorph (G.toHomeomorph ⟨sc z,diskRim_subset (sc z).2⟩) := by
    change (F.toHomeomorph (G.toHomeomorph (K.toHomeomorph _)) : (Fin nr → ℝ) × (Fin (d-nr) → ℝ)) = _
    rw [show K.toHomeomorph ⟨z,diskRim_subset z.2⟩ = ⟨sc z,diskRim_subset (sc z).2⟩ from Subtype.ext (hK z)]
  have dv (z : diskRim k (D.q'+D.ca)) :
      (F.toHomeomorph (G.toHomeomorph ⟨sc (δ.toHomeomorph z),diskRim_subset (sc (δ.toHomeomorph z)).2⟩) :
        (Fin nr → ℝ) × (Fin (d-nr) → ℝ)) = r.toHomeomorph (sc z) :=
    (fv _).symm.trans ((rimTransition_apply G' r' sub tr z).trans (seamRibbonEquiv_shrink Q c ρ hρ h1.le hq z))
  refine ⟨ρ,hρ,h1.le,⟨⟨c',N,hP,face,G',tr,?_⟩⟩⟩
  change IsBlockRim δ
  refine ⟨fun x => ?_,diskRim_maps_side δ,L,tri,fun σ hσ z => ?_⟩
  · let z := zeroOfRim x (D.q'+D.ca)
    have hsz : sc z = z := Subtype.ext (Prod.ext rfl (smul_zero _))
    have hz : (G'.toHomeomorph ⟨z,diskRim_subset z.2⟩ : (Fin nr → ℝ) × (Fin (d-nr) → ℝ)) = r'.toHomeomorph z := by
      rw [fv,hsz,zero x,seamRibbonEquiv_shrink Q c ρ hρ h1.le hq z,
        show scaleRim ρ hρ h1.le z = z from hsz]
    have eq := G'.toHomeomorph.injective (Subtype.ext ((rimTransition_apply G' r' sub tr z).trans hz.symm))
    exact Subtype.ext (congrArg (fun y : Cube (k+1) ×ˢ Cube (D.q'+D.ca) => y.val) eq)
  · exact and_congr (marks σ hσ (sc (δ.toHomeomorph z)) (sc z) (dv z)) (iff_of_true (δ.toHomeomorph z).2.2 z.2.2)

/-- Prescribed unframed upper neighborhoods in every surgery dimension and for
every initial fixed-sheet chart. The new parametrization rescales both lower
transverse factors and keeps the physical cut unchanged. -/
theorem exists_shrunk_unframed (Q : FixedChart T) (hend : ∀ x ∈ CubeBd (k+1), A (x,1) = D.u x)
    (hdim : 2*k+3 ≤ ni+nr-d) (hq : 0 < D.q') :
    ∃ (ρ : ℝ) (hρ : 0 < ρ) (h1 : ρ ≤ 1), Nonempty (UnframedUpperNeighborhood (Q.shrink ρ hρ h1 hq)) := by
  cases k with
  | zero => exact exists_shrunk_unframed_zero Q hend hdim hq
  | succ k => exact exists_shrunk_unframed_pos (Nat.zero_lt_succ _) Q hend hdim hq

end TopComb.MW.LinearFrame.LML
