module

public import TopComb.MW.LML.AssemblyData
public import TopComb.MW.LML.UpperRetraction
public import Mathlib.Analysis.Normed.Module.RCLike.Real
public import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

@[expose] public section

/-!
# The widened rectangular cut above the lower chart

The cut has one face at height `1/2`; its other faces are strictly outside the
lower chart. The same small linear map fits the entire closed cut inside the
verticality neighborhood and the open ambient cube. This fixes the face where
the upper ball is attached, as well as its trace on the moving sheet.
-/

noncomputable section

open Set Metric Topology
open scoped ContinuousMap

namespace TopComb.MW.LinearFrame.LML

variable {d ni nr k : ℕ} {D : SurgeryData d ni nr k}
variable {A : (Fin (k + 1) → ℝ) × ℝ → Fin nr → ℝ}
variable {T : ParametrizedTube D A}

/-- The unscaled closed cut in model coordinates. -/
def cutBox (ca : ℕ) : Set (ℝ × (Fin ca → ℝ)) :=
  Icc (-1) (1 / 2) ×ˢ closedBall 0 3

theorem interior_cutBox (ca : ℕ) :
    interior (cutBox ca) = Ioo (-1) (1 / 2) ×ˢ ball 0 3 := by
  rw [cutBox, interior_prod_eq, interior_Icc, interior_closedBall _ (by norm_num)]

theorem isCompact_cutBox (ca : ℕ) : IsCompact (cutBox ca) :=
  isCompact_Icc.prod (isCompact_closedBall _ _)

theorem convex_cutBox (ca : ℕ) : Convex ℝ (cutBox ca) :=
  (convex_Icc _ _).prod (convex_closedBall _ _)

theorem cutBox_mem_nhds (ca : ℕ) : cutBox ca ∈ 𝓝 0 := by
  rw [← mem_interior_iff_mem_nhds, interior_cutBox]
  exact ⟨⟨by norm_num, by norm_num⟩, mem_ball_self (by norm_num)⟩

private theorem norm_le_three_of_mem_cutBox {ca : ℕ} {p : ℝ × (Fin ca → ℝ)} (hp : p ∈ cutBox ca) :
    ‖p‖ ≤ 3 := by
  rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, abs_le]
  refine ⟨?_, mem_closedBall_zero_iff.1 hp.2⟩
  constructor <;> linarith [hp.1.1, hp.1.2]

/-- A scaled transverse isomorphism fitting the entire widened cut into the
given open chart, including its top face. -/
structure CutCoordinates (D : SurgeryData d ni nr k) where
  map : (ℝ × (Fin D.ca → ℝ)) ≃L[ℝ] (Fin (d - nr) → ℝ)
  fits : MapsTo map (cutBox D.ca) (interior D.U ∩ ball 0 1)

/-- For a preassigned splitting of the transverse coordinates, the cut can be
chosen by positive scalar multiplication below any prescribed scale. -/
theorem exists_scaled_cutCoordinates (D : SurgeryData d ni nr k)
    (e : (ℝ × (Fin D.ca → ℝ)) ≃L[ℝ] (Fin (d - nr) → ℝ))
    {η₀ : ℝ} (hη₀ : 0 < η₀) :
    ∃ (C : CutCoordinates D) (η : ℝ), 0 < η ∧ η < η₀ ∧ ∀ z, C.map z = η • e z := by
  have hW : interior D.U ∩ ball 0 1 ∈ 𝓝 (0 : Fin (d - nr) → ℝ) :=
    Filter.inter_mem (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.2 D.U_nhds))
      (ball_mem_nhds _ one_pos)
  have hpre : e ⁻¹' (interior D.U ∩ ball 0 1) ∈ 𝓝 0 := by
    apply e.continuous.continuousAt.preimage_mem_nhds
    simpa using hW
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.1 hpre
  let η := min (r / 4) (η₀ / 2)
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hηr : η ≤ r / 4 := min_le_left _ _
  have hη' : η < η₀ := (min_le_right _ _).trans_lt (by linarith)
  let scale := LinearEquiv.smulOfNeZero ℝ (ℝ × (Fin D.ca → ℝ)) η hη.ne'
  let ψ := scale.toContinuousLinearEquiv.trans e
  have hfits : MapsTo ψ (cutBox D.ca) (interior D.U ∩ ball 0 1) := by
    intro p hp
    apply hrsub
    change η • p ∈ ball 0 r
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hη.le]
    nlinarith [mul_le_mul_of_nonneg_left (norm_le_three_of_mem_cutBox hp) hη.le]
  exact ⟨⟨ψ, hfits⟩, η, hη, hη', fun z => e.map_smul η z⟩

/-- The Whitney bounds give the transverse splitting and hence a fitted cut. -/
theorem nonempty_cutCoordinates (D : SurgeryData d ni nr k) : Nonempty (CutCoordinates D) := by
  have hd := D.whitney_r
  obtain ⟨e⟩ : Nonempty ((ℝ × (Fin D.ca → ℝ)) ≃L[ℝ] (Fin (d - nr) → ℝ)) :=
    FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq (by
      rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun, Module.finrank_self]
      unfold SurgeryData.ca
      omega)
  obtain ⟨C, -, -, -, -⟩ := exists_scaled_cutCoordinates D e (η₀ := 1) one_pos
  exact ⟨C⟩

namespace CutCoordinates

variable (C : CutCoordinates D)

/-- The compact geometric cut in the transverse ambient coordinates. -/
def closedCut : Set (Fin (d - nr) → ℝ) := C.map '' cutBox D.ca

theorem interior_image : interior C.closedCut = C.map '' interior (cutBox D.ca) :=
  (C.map.toHomeomorph.image_interior _).symm

theorem lower_mem_box {z : D.ModelPt} (hz : z ∈ modelSlab k D.q' D.ca D.β) :
    SurgeryData.uPart z ∈ cutBox D.ca := by
  refine ⟨⟨?_, hz.2⟩, mem_closedBall_zero_iff.2 ?_⟩
  · change -1 ≤ z.s
    linarith [hz.1.1]
  · change ‖z.a‖ ≤ 3
    linarith [hz.1.2.2.2.2.1]

/-- Below the seam the lower box is strictly inside the transverse cut. On the
seam it meets the cut boundary, including points on the edges of the face. -/
theorem in_open_cut_iff {z : D.ModelPt} (hz : z ∈ modelSlab k D.q' D.ca D.β) :
    C.map (SurgeryData.uPart z) ∈ interior C.closedCut ↔ z.s < 1 / 2 := by
  rw [C.interior_image, C.map.injective.mem_set_image, interior_cutBox]
  constructor
  · exact fun h => h.1.2
  · intro hs
    refine ⟨⟨?_, hs⟩, mem_ball_zero_iff.2 ?_⟩
    · change -1 < z.s
      linarith [hz.1.1]
    · change ‖z.a‖ < 3
      linarith [hz.1.2.2.2.2.1]

/-- The vertical data consumed by the LML assembly. -/
def toVerticalCut : VerticalCut D where
  ψ := C.map.toLinearMap
  ψ_inj := C.map.injective
  cut := interior C.closedCut
  lower_mem z hz :=
    let h := C.fits (lower_mem_box hz)
    ⟨interior_subset h.1, h.2⟩
  below_mem_cut z hz := (C.in_open_cut_iff hz).2
  window := by
    rintro _ ⟨p, hp, rfl⟩
    apply C.interior_image.symm ▸ mem_image_of_mem C.map _
    rw [interior_cutBox]
    have ht := abs_le.1 hp.1
    exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, mem_ball_zero_iff.2 (by linarith [hp.2])⟩

/-- The constrained exterior in the open ambient cube. -/
def exterior : Set ((Fin nr → ℝ) × (Fin (d - nr) → ℝ)) :=
  {p ∈ ball 0 1 | p.2 ∉ interior C.closedCut}

private theorem lower_mem_ball (Q : FixedChart T) {z : D.ModelPt}
    (hz : z ∈ modelSlab k D.q' D.ca D.β) : lowerMap Q C.toVerticalCut z ∈ ball 0 1 := by
  have hQ := Q.mapsTo (show SurgeryData.qPart z ∈ qBox k D.q' D.β from
    ⟨hz.1.2.2.1, hz.1.2.2.2.1, hz.1.2.2.2.2.2⟩)
  have hU := (C.fits (lower_mem_box hz)).2
  exact mem_ball_zero_iff.2 (max_lt (mem_ball_zero_iff.1 hQ) (mem_ball_zero_iff.1 hU))

/-- Exactly the top face of the lower chart lies in the cut exterior. -/
theorem lower_image_inter_exterior (Q : FixedChart T) :
    lowerMap Q C.toVerticalCut '' modelSlab k D.q' D.ca D.β ∩ C.exterior =
      lowerMap Q C.toVerticalCut '' (modelBox k D.q' D.ca D.β ∩ {z | z.s = 1 / 2}) := by
  ext p
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, hp⟩
    exact ⟨z, ⟨hz.1, le_antisymm hz.2 (le_of_not_gt (fun h => hp.2 ((C.in_open_cut_iff hz).2 h)))⟩, rfl⟩
  · rintro ⟨z, ⟨hz, hs⟩, rfl⟩
    have hs' : z.s = 1 / 2 := hs
    have hz' : z ∈ modelSlab k D.q' D.ca D.β := ⟨hz, hs'.le⟩
    exact ⟨⟨z, hz', rfl⟩, C.lower_mem_ball Q hz', fun hi => hs'.not_lt ((C.in_open_cut_iff hz').1 hi)⟩

/-- Verticality computes the trace of the moving sheet on every rectangle in
the closed cut. In particular the trace on the seam face is the product of the
given tube and the fixed-height vertical face. -/
theorem moving_trace (Q : FixedChart T) {V : Set (Fin (d - nr) → ℝ)} (hV : V ⊆ C.closedCut) :
    ((Q.map '' qBox k D.q' D.β) ×ˢ V) ∩ D.fi '' Cube ni = (T.tube '' tubeDomain k D.q') ×ˢ V := by
  rw [← Q.trace_eq]
  ext p
  obtain ⟨x, t⟩ := p
  constructor
  · rintro ⟨⟨hx, ht⟩, hy⟩
    obtain ⟨q, hq, rfl⟩ := hx
    obtain ⟨v, hv, rfl⟩ := hV ht
    exact ⟨⟨⟨q, hq, rfl⟩, (D.vert _ (ball_subset_closedBall (Q.mapsTo hq)) _
      (interior_subset (C.fits hv).1)).1 hy⟩, ht⟩
  · rintro ⟨⟨⟨q, hq, rfl⟩, hxM⟩, ht⟩
    obtain ⟨v, hv, rfl⟩ := hV ht
    exact ⟨⟨⟨q, hq, rfl⟩, ht⟩, (D.vert _ (ball_subset_closedBall (Q.mapsTo hq)) _
      (interior_subset (C.fits hv).1)).2 hxM⟩

/-- Removing the intersection with the fixed sheet from the open moving sheet
and cutting out the open normal box give homotopy-equivalent spaces. -/
def movingExteriorEquiv :
    {p : (Fin nr → ℝ) × (Fin (d - nr) → ℝ) // p ∈ (D.fi '' Cube ni ∩ ball 0 1) ∧
      p.2 ∉ interior C.closedCut} ≃ₕ
    {p : (Fin nr → ℝ) × (Fin (d - nr) → ℝ) // p ∈ (D.fi '' Cube ni ∩ ball 0 1) ∧ p.2 ≠ 0} := by
  have hK := (isCompact_cutBox D.ca).image C.map.continuous
  have h0 : C.closedCut ∈ 𝓝 (0 : Fin (d - nr) → ℝ) := by
    rw [← mem_interior_iff_mem_nhds, C.interior_image]
    exact ⟨0, mem_interior_iff_mem_nhds.2 (cutBox_mem_nhds _), map_zero _⟩
  refine exteriorHomotopyEquiv _ C.closedCut ((convex_cutBox D.ca).linear_image C.map.toLinearMap)
    hK h0 ?_
  rintro x _ ⟨hSheet, hBall⟩ ⟨v, hv, rfl⟩ _ ⟨v', hv', rfl⟩
  have hnorm : ‖x‖ < 1 := (le_max_left _ _).trans_lt (mem_ball_zero_iff.1 hBall)
  have hxCube : x ∈ Cube nr := ball_subset_closedBall (mem_ball_zero_iff.2 hnorm)
  refine ⟨(D.vert _ hxCube _ (interior_subset (C.fits hv').1)).2
    ((D.vert _ hxCube _ (interior_subset (C.fits hv).1)).1 hSheet), ?_⟩
  exact mem_ball_zero_iff.2 (max_lt hnorm (mem_ball_zero_iff.1 (C.fits hv').2))

end CutCoordinates
end TopComb.MW.LinearFrame.LML
