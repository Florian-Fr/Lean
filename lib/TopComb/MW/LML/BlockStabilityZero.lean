module

public import TopComb.MW.LML.BlockEndpointCoordinates
public import TopComb.MW.LML.AssemblyDiskClassification

@[expose] public section

/-!
# The endpoint framing correction for surgery on a zero-sphere

Classify the difference of the two end maps of the full disk. If it is in
the reflection class, reflect one annulus-transverse coordinate at the negative
end. The stabilized reflection has the same concordance class in every choice
of ray coordinates. The concordance of the resulting end maps fills the
required disk product pointwise.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric TauCeti
local notation "V" => fun n : ℕ => Fin n → ℝ

/-- Conjugating the reflection by any PL disk parametrization preserves its
concordance class. -/
theorem conjugate_reflection_concordant {n : ℕ} (i : Fin n) (G : PLEquiv (Cube n) (Cube n)) :
    DiskConcordant ((G.trans (diskCoordinateReflection i)).trans G.symm) (diskCoordinateReflection i) := by
  let R := diskCoordinateReflection i
  rcases diskConcordant_or_reflection i G with h|h
  · have hc := (h.comp (DiskConcordant.refl R)).comp h.inv
    exact hc.congr (fun _ => rfl) (fun _ => rfl)
  · have hc := (h.comp (DiskConcordant.refl R)).comp h.inv
    apply hc.congr (fun _ => rfl)
    intro x
    exact (congrArg Subtype.val (R.toHomeomorph.symm_apply_apply (R.toHomeomorph x))).symm

/-- Either the original end maps are concordant or the first becomes
concordant to the second after this particular conjugated reflection. -/
theorem exists_concordant_endpoint_correction {n : ℕ} (i : Fin n) (G f g : PLEquiv (Cube n) (Cube n)) :
    ∃ flip : Bool, DiskConcordant
      ((if flip = true then (G.trans (diskCoordinateReflection i)).trans G.symm else PLEquiv.refl _).trans f) g := by
  let R := diskCoordinateReflection i
  rcases diskConcordant_or_reflection i (f.trans g.symm) with h|h
  · refine ⟨false,?_⟩
    have he := h.comp (DiskConcordant.refl g)
    apply he.congr
    · intro x
      change (f.toHomeomorph x).val = (g.toHomeomorph (g.toHomeomorph.symm (f.toHomeomorph x))).val
      rw [Homeomorph.apply_symm_apply]
    · exact fun _ => rfl
  · refine ⟨true,?_⟩
    have he := ((conjugate_reflection_concordant i G).comp h).comp (DiskConcordant.refl g)
    apply he.congr
    · intro x
      let z := f.toHomeomorph (G.toHomeomorph.symm (R.toHomeomorph (G.toHomeomorph x)))
      change z.val = (g.toHomeomorph (g.toHomeomorph.symm z)).val
      rw [Homeomorph.apply_symm_apply]
    · intro x
      have hRR : R.toHomeomorph (R.toHomeomorph x) = x := R.toHomeomorph.symm_apply_apply x
      change (g.toHomeomorph x).val = (g.toHomeomorph (R.toHomeomorph (R.toHomeomorph x))).val
      rw [hRR]

/-- The full relative block-rim stability conclusion at surgery dimension zero,
for arbitrary PL ray coordinates and both disk ranks. -/
theorem blockRimStability_zero (q ca : ℕ) (hq : 2 ≤ q-1) (c : RayCoordinates q) (δ : BlockRim 0 (q+ca)) :
    ∃ a : BlockRim 0 (q-1), RimExtends (((c.change a.radiusChange).onDiskRim ca).trans δ.val) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show q ≠ 0 by omega)
  let i : Fin s := ⟨0,by omega⟩
  let G := stabilizedChart c ca
  let R := diskCoordinateReflection (stabilizedIndex ca i)
  let E := (G.trans R).trans G.symm
  let f (b : Bool) := δ.endMap ⟨ZeroSphere.pole b,ZeroSphere.pole_mem b⟩
  obtain ⟨flip,C⟩ := exists_concordant_endpoint_correction (stabilizedIndex ca i) G (f false) (f true)
  obtain ⟨a,ha⟩ := exists_stabilized_endpoint_block ca c i flip
  let correction (b : Bool) : PLEquiv (Cube (s+1+ca)) (Cube (s+1+ca)) :=
    if flip = true ∧ b = false then E else PLEquiv.refl _
  refine ⟨a,rimExtends_zero_of_diskConcordance (fun b => (correction b).trans (f b)) ?_ ?_⟩
  · intro b y
    let x : CubeBd 1 := ⟨ZeroSphere.pole b,ZeroSphere.pole_mem b⟩
    let u : diskRim 0 (s+1+ca) := ⟨(x,y),x.2,y.2⟩
    let w := (correction b).toHomeomorph y
    have he : ((c.change a.radiusChange).onDiskRim ca).toHomeomorph u = ⟨(x,w),x.2,w.2⟩ := by
      apply Subtype.ext
      have hh := ha b y
      by_cases h : flip = true ∧ b = false
      · simpa only [ite_eq_left h,correction,w,x,u,G,E,R] using hh
      · simpa [h,correction,w,x,u,G,E,R,PLEquiv.refl] using hh
    exact (congrArg (fun v => (δ.val.toHomeomorph v : V 1 × V (s+1+ca))) he).trans (δ.endMap_apply x w)
  · apply C.congr
    · intro y
      by_cases h : flip = true <;> simp [correction,h,E,G,R]
    · intro y
      simp [correction,PLEquiv.trans,PLEquiv.refl]

end TopComb.MW.LinearFrame.LML
