module

public import TopComb.MW.LML.UpperRecognition
public import TopComb.MW.LML.CupPair
public import TopComb.MW.LML.Assembly
public import TopComb.MW.LML.UpperCollapse
public import TopComb.Unknot.CollapseToPoint

@[expose] public section

/-!
# The marked seam of the upper ball

The lower map identifies the model face with a collapsible PL ball on the flat
wall of the clipped carrier. A filling that collapses onto the seam and retains
all its cut contact therefore has arbitrarily small common neighborhoods whose
ambient member is a ball.
-/

noncomputable section

open Set Metric Topology Filter TauCeti Module

namespace TopComb.MW.LinearFrame.LML.CutCoordinates

open Model

variable {d ni nr k : ℕ} {D : SurgeryData d ni nr k}
variable {A : (Fin (k + 1) → ℝ) × ℝ → Fin nr → ℝ} {T : ParametrizedTube D A}
variable (C : CutCoordinates D) (Q : FixedChart T)

theorem model_face_eq :
    modelBox k D.q' D.ca D.β ∩ {z | z.s = 1 / 2} = upperFace k D.q' D.ca D.β := by
  ext z
  constructor
  · rintro ⟨hz, hs⟩
    exact ⟨hs, mem_closedBall_zero_iff.2 hz.2.2.1, mem_closedBall_zero_iff.2 hz.2.2.2.1,
      mem_closedBall_zero_iff.2 hz.2.2.2.2.1, mem_closedBall_zero_iff.2 hz.2.2.2.2.2⟩
  · rintro ⟨hs, hx, hy, ha, hb⟩
    have hs' : z.s = 1 / 2 := hs
    exact ⟨⟨by rw [hs']; norm_num, by rw [hs']; norm_num, mem_closedBall_zero_iff.1 hx,
      mem_closedBall_zero_iff.1 hy, mem_closedBall_zero_iff.1 ha, mem_closedBall_zero_iff.1 hb⟩, hs'⟩

theorem model_face_sub : upperFace k D.q' D.ca D.β ⊆ modelSlab k D.q' D.ca D.β := by
  rw [← model_face_eq (D := D)]
  exact fun z h => ⟨h.1, (show z.s = 1 / 2 from h.2).le⟩

theorem model_face_cell : IsConvexCell (upperFace k D.q' D.ca D.β) :=
  UKCollar.isCell_prod ⟨by rw [← Icc_self]; exact isConvexPolyhedron_Icc_real _ _, isCompact_singleton⟩ isCell_upperBase

/-- The prescribed face map is a PL equivalence onto the actual seam. -/
def seamEquiv : PLEquiv (upperFace k D.q' D.ca D.β) (C.seamFace Q) :=
  PLEquiv.ofInjOn' (model_face_cell (D := D)).isCompactPolyhedron ((lowerMap_pl Q C.toVerticalCut).isPLOn.mono model_face_sub)
    ((lowerMap_inj Q C.toVerticalCut).mono model_face_sub) (by rw [seamFace, model_face_eq])

/-- The seam face is a PL ball. -/
theorem seamFace_ball : IsPLBallE (k + D.q' + D.ca + D.β + 1) (C.seamFace Q) :=
  (upperBase_ball.of_plEquiv upperFaceEquiv).of_plEquiv (C.seamEquiv Q)

/-- The seam, as embedded by the actual lower chart, collapses to one of its points. -/
theorem seamFace_collapses : ∃ p ∈ C.seamFace Q, Collapses (C.seamFace Q) {p} := by
  have hne : (upperFace k D.q' D.ca D.β).Nonempty := UKCollar.isPLBall_nonempty
    (upperBase_ball.of_plEquiv upperFaceEquiv)
  obtain ⟨z, hz, hc⟩ := collapses_of_polyCollapsible ((model_face_cell (D := D)).polyCollapsible hne)
  have him : lowerMap Q C.toVerticalCut '' upperFace k D.q' D.ca D.β = C.seamFace Q := by
    rw [seamFace, model_face_eq]
  have hz' : lowerMap Q C.toVerticalCut z ∈ C.seamFace Q := him ▸ mem_image_of_mem _ hz
  have h := hc.image isCompact_singleton ((lowerMap_pl Q C.toVerticalCut).mono model_face_sub)
    ((lowerMap_inj Q C.toVerticalCut).mono model_face_sub)
  exact ⟨_, hz', by rwa [him, image_singleton] at h⟩

theorem seamFace_subset_exterior : C.seamFace Q ⊆ C.exterior :=
by
  unfold seamFace
  rw [← C.lower_image_inter_exterior Q]
  exact inter_subset_right

theorem seamFace_off : Disjoint (C.seamFace Q) D.others := by
  apply disjoint_left.2
  rintro _ ⟨z, ⟨hz, hzt⟩, rfl⟩ ho
  have hq : SurgeryData.qPart z ∈ qBox k D.q' D.β := ⟨hz.2.2.1, hz.2.2.2.1, hz.2.2.2.2.2⟩
  have hsl : z ∈ modelSlab k D.q' D.ca D.β := ⟨hz, (show z.s = 1 / 2 from hzt).le⟩
  exact D.not_mem_others_of_slab (ball_subset_closedBall (Q.mapsTo hq))
    (C.toVerticalCut.lower_mem z hsl).1 (Q.off _ hq) ho

/-- For each admissible compact carrier, all sufficiently small ambient
sublevels of the filling joined to the seam are balls. -/
theorem eventually_seam_ball {H : Set ((Fin nr → ℝ) × (Fin (d - nr) → ℝ))}
    (hwall : H ∩ Prod.snd ⁻¹' C.closedCut ⊆ C.seamFace Q)
    (hcol : Collapses (C.seamFace Q ∪ H) (C.seamFace Q)) {r : ℝ}
    (hcut : C.closedCut ⊆ ball 0 r) (hb : C.seamFace Q ∪ H ⊆ ball 0 r)
    (hc : C.seamFace Q ∪ H ⊆ C.carrier r) {ψ} (hψ : IsNbhdFn (C.carrier r) (C.seamFace Q ∪ H) ψ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsPLBallE d {x ∈ C.carrier r | ψ x ≤ ε} := by
  obtain ⟨p, hp, hFp⟩ := C.seamFace_collapses Q
  have hf : finrank ℝ ((Fin nr → ℝ) × (Fin (d - nr) → ℝ)) = d := by
    rw [finrank_prod, finrank_fin_fun, finrank_fin_fun]
    have := D.whitney_r
    omega
  have hw : (C.seamFace Q ∪ H) ∩ frontier (C.carrier r) ⊆ C.seamFace Q := by
    rintro x ⟨hx, hfr⟩
    exact hx.elim id fun h => hwall ⟨h, C.mem_closedCut_of_mem_frontier_carrier (hb hx) hfr⟩
  simpa only [hf] using eventually_upper_ball (C.isCompactPolyhedron_carrier hcut) hc hcol hw
    (C.seamFlatWall Q (subset_union_left.trans hb)) hp hFp hψ

/-- A simultaneous neighborhood of a cut-exterior filling and the seam,
selected so that its ambient upper neighborhood is a full-dimensional ball. -/
theorem exists_ballNeighborhood {H W : Set ((Fin nr → ℝ) × (Fin (d - nr) → ℝ))}
    (hH : IsCompactPolyhedron H) (hHE : H ⊆ C.exterior)
    (hwall : H ∩ Prod.snd ⁻¹' C.closedCut ⊆ C.seamFace Q)
    (hcol : Collapses (C.seamFace Q ∪ H) (C.seamFace Q)) (hW : IsOpen W)
    (hZW : C.seamFace Q ∪ H ⊆ W) :
    ∃ B : C.CommonNeighborhood (C.seamFace Q ∪ H) W, IsPLBallE d B.upper := by
  have hF := (C.seamFace_ball Q).isCompactPolyhedron'
  refine C.exists_commonNeighborhood_with (hF.union hH) (union_subset (C.seamFace_subset_exterior Q) hHE)
    hW hZW (fun r ψ ε => IsPLBallE d {x ∈ C.carrier r | ψ x ≤ ε}) ?_
  intro r _ _ hcut hb hc ψ hψ
  exact C.eventually_seam_ball Q hwall hcol hcut hb hc hψ

end TopComb.MW.LinearFrame.LML.CutCoordinates
