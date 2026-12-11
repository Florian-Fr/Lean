module

public import TopComb.MW.LML.UpperNeighborhood
public import TopComb.Unknot.CollapsePoly

@[expose] public section

/-!
# Recognition of upper neighborhoods along a flat wall

Expansion invariance applies throughout a collapse whose omitted points avoid
the wall. It also applies to a collapse carried out in a flat facet, because
every prism in that collapse is tangent to the facet. Together these handle
the collapse of the upper spine onto its seam face and the collapse of the
seam face within the cut wall.
-/

noncomputable section

open Set Metric Topology Filter TauCeti Module

namespace TopComb.MW.LinearFrame.LML

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem expansionInv_of_steps {M Z F V : Set E} (hM : IsCompactPolyhedron M)
    (hF : IsCompactPolyhedron F) (hV : IsCompactPolyhedron V) (hVF : V ⊆ F) (hZM : Z ⊆ M)
    (hz : Collapses Z F) (step : ∀ {X Y}, X ⊆ Z → F ⊆ Y → IsCompactPolyhedron Y →
      ElemCollapse X Y → ExpansionInv M X Y V) : ExpansionInv M Z F V := by
  have aux {X : Set E} (hc : Collapses X F) : X ⊆ Z → ExpansionInv M X F V := by
    induction hc using Relation.ReflTransGen.head_induction_on with
    | refl => exact fun hX => ExpansionInv.refl hM hV (hVF.trans (hX.trans hZM))
    | head hXY hY ih =>
      intro hX
      have hYM := hXY.subset.trans (hX.trans hZM)
      exact ExpansionInv.trans hM (Collapses.isCompactPolyhedron hY hF) hYM
        (step hX (Collapses.subset hY) (Collapses.isCompactPolyhedron hY hF) hXY) (ih (hXY.subset.trans hX))
  exact aux hz subset_rfl

/-- Collapsing a spine while retaining all its contact with the carrier wall
preserves its small regular neighborhoods. -/
theorem expansionInv_of_wall_kept {M Z F V : Set E} (hM : IsCompactPolyhedron M)
    (hF : IsCompactPolyhedron F) (hV : IsCompactPolyhedron V) (hVF : V ⊆ F)
    (hZM : Z ⊆ M) (hcol : Collapses Z F) (hwall : Z ∩ frontier M ⊆ F) : ExpansionInv M Z F V := by
  apply expansionInv_of_steps hM hF hV hVF hZM hcol
  rintro X Y hXZ hFY hY ⟨k, φ, a, b, hc⟩
  apply expansionInv_of_keptIn absorbModelCornerStmt hM hY hV (hVF.trans hFY)
  refine ⟨k, φ, a, b, hc, hXZ.trans hZM, ?_⟩
  intro p hp hpf
  have hpIm : φ p ∈ φ '' prism a b := ⟨p, hp, rfl⟩
  have hpX : φ p ∈ X := by rw [hc.2.2.2.1]; exact Or.inr hpIm
  have hpkept : φ p ∈ φ '' prismKept a b := hc.2.2.2.2 ▸ ⟨hpIm, hFY (hwall ⟨hXZ hpX, hpf⟩)⟩
  obtain ⟨q, hq, he⟩ := hpkept
  rwa [← hc.2.1 hq.1 hp he]

/-- A neighborhood of the wall containing the indicated set, expressed by
one affine half-space with a genuine inward direction. -/
structure FlatWall (M X : Set E) where
  fn : E →ᴬ[ℝ] ℝ
  window : Set E
  window_open : IsOpen window
  sub : X ⊆ window
  local_mem : ∀ z ∈ window, z ∈ M ↔ 0 ≤ fn z
  zero : ∀ z ∈ X, fn z = 0
  inward : ∃ w : E, 0 < fn.contLinear w

omit [FiniteDimensional ℝ E] in
private theorem tangent_prism {M X : Set E} (W : FlatWall M X) {k : ℕ}
    {φ : ((Fin (k + 1) → ℝ) × ℝ) →ᵃ[ℝ] E} {a b : (Fin (k + 1) → ℝ) →ᵃ[ℝ] ℝ}
    (hsub : φ '' prism a b ⊆ X) (hab : PrismAdmissible a b) :
    W.fn.contLinear (φ.linear (0, 1)) = 0 := by
  let c : Fin (k + 1) → ℝ := fun _ => 1 / (k + 1)
  have hΔ : c ∈ modelSimplex k := ⟨fun _ => by positivity, by simp [c]; field_simp⟩
  have hlt := hab.2 c hΔ (fun _ => by positivity)
  have ha := W.zero _ (hsub ⟨(c, a c), ⟨hΔ, le_rfl, hlt.le⟩, rfl⟩)
  have hb := W.zero _ (hsub ⟨(c, b c), ⟨hΔ, hlt.le, le_rfl⟩, rfl⟩)
  let g := W.fn.toAffineMap.comp φ
  have h := g.linear_apply_vsub (c, b c) (c, a c)
  change g.linear (((c, b c) : (Fin (k + 1) → ℝ) × ℝ) - (c, a c)) = W.fn (φ (c, b c)) - W.fn (φ (c, a c)) at h
  have hd : ((c, b c) : (Fin (k + 1) → ℝ) × ℝ) - (c, a c) = (b c - a c) • (0, 1) := by
    ext <;> simp
  rw [ha, hb, sub_self, hd, map_smul, smul_eq_mul] at h
  exact (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 hlt.ne')

omit [FiniteDimensional ℝ E] in
/-- The actual facet model for a prism contained in a straight boundary wall. -/
theorem FlatWall.prismModel {M X : Set E} (W : FlatWall M X) {k : ℕ}
    {φ : ((Fin (k+1) → ℝ) × ℝ) →ᵃ[ℝ] E} {a b : (Fin (k+1) → ℝ) →ᵃ[ℝ] ℝ}
    (hφ : φ '' prism a b ⊆ X) (hab : PrismAdmissible a b) : PrismFacetModel M φ a b := by
  refine ⟨W.window, Unit, inferInstance, fun _ => W.fn, fun _ => 1, W.window_open,
    hφ.trans W.sub, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun z hz => (W.local_mem z hz).trans ⟨fun h () => h, fun h => h ()⟩
  · norm_num
  · exact fun _ _ => tangent_prism W hφ hab
  · norm_num
  · exact fun _ _ _ _ => Subsingleton.elim _ _
  · obtain ⟨w, hw⟩ := W.inward
    exact ⟨w, fun _ _ _ => hw⟩

/-- A collapse entirely inside a flat facet preserves small neighborhoods on
the closed side of the wall. -/
theorem expansionInv_of_wall_tangent {M Z F V : Set E} (hM : IsCompactPolyhedron M)
    (hF : IsCompactPolyhedron F) (hV : IsCompactPolyhedron V) (hVF : V ⊆ F)
    (W : FlatWall M Z) (hcol : Collapses Z F) : ExpansionInv M Z F V := by
  have hZM : Z ⊆ M := fun z hz => (W.local_mem _ (W.sub hz)).2 (W.zero z hz).ge
  apply expansionInv_of_steps hM hF hV hVF hZM hcol
  rintro X Y hXZ hFY hY ⟨k, φ, a, b, hc⟩
  have hφ : φ '' prism a b ⊆ Z := fun z hz => hXZ (by rw [hc.2.2.2.1]; exact Or.inr hz)
  apply expansionInv_of_model absorbModelCornerStmt hM hY hV (hVF.trans hFY) hc (hXZ.trans hZM)
  exact W.prismModel hφ hc.1

/-- At a flat boundary point choose a PL distance to the point in linear cube
coordinates. Its sufficiently small sublevels in the carrier are full-dimensional
compact convex cells cut by the single wall inequality. -/
theorem FlatWall.exists_point_sublevels {M X : Set E} (hM : IsCompactPolyhedron M)
    (W : FlatWall M X) {p : E} (hp : p ∈ X) :
    ∃ ψ : E → ℝ, IsNbhdFn M {p} ψ ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsPLBallE (finrank ℝ E) {x ∈ M | ψ x ≤ ε} := by
  let e : E ≃L[ℝ] (Fin (finrank ℝ E) → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  let L := e.toContinuousLinearMap.toContinuousAffineMap - ContinuousAffineMap.const ℝ E (e p)
  let ψ : E → ℝ := fun x => ‖L x‖
  have hL (x : E) : L x = e (x - p) := (e.map_sub _ _).symm
  have hp0 : ψ p = 0 := by simp [ψ, hL]
  have hψ : IsNbhdFn M {p} ψ := by
    refine ⟨(isPLOn_norm univ).comp (isPLOn_continuousAffineMap L _) (mapsTo_univ _ _),
      fun _ _ => norm_nonneg _, fun x _ => ?_⟩
    simp [ψ, hL, sub_eq_zero]
  refine ⟨ψ, hψ, ?_⟩
  obtain ⟨δ, hδ, hδW⟩ := Metric.mem_nhds_iff.1 (W.window_open.mem_nhds (W.sub hp))
  let C := ‖e.symm.toContinuousLinearMap‖
  have hC : 0 ≤ C := norm_nonneg _
  have hC1 : 0 < C + 1 := by linarith
  have hbound (x : E) : ‖x - p‖ ≤ C * ψ x := by
    have h := e.symm.toContinuousLinearMap.le_opNorm (L x)
    change ‖e.symm (L x)‖ ≤ _ at h
    rwa [hL, e.symm_apply_apply, ← hL] at h
  filter_upwards [Ioo_mem_nhdsGT (div_pos hδ hC1)] with ε hε
  have hbox (x : E) (hx : ψ x ≤ ε) : x ∈ W.window := by
    apply hδW
    rw [mem_ball, dist_eq_norm]
    have hδ' := (lt_div_iff₀ hC1).1 hε.2
    nlinarith [hbound x, mul_le_mul_of_nonneg_left hx hC, hε.1]
  let N := {x ∈ M | ψ x ≤ ε}
  have hset : N = L ⁻¹' closedBall 0 ε ∩ {x | (-W.fn) x ≤ 0} := by
    ext x
    constructor
    · rintro ⟨hx, hle⟩
      exact ⟨mem_closedBall_zero_iff.2 hle, neg_nonpos.2 ((W.local_mem x (hbox x hle)).1 hx)⟩
    · rintro ⟨hx, hw⟩
      have hle : ψ x ≤ ε := mem_closedBall_zero_iff.1 hx
      exact ⟨(W.local_mem x (hbox x hle)).2 (neg_nonpos.1 hw), hle⟩
  have hcell : IsConvexCell N := ⟨hset.symm ▸ ((isCell_closedBall_zero ε).1.preimage L).inter
    (isConvexPolyhedron_setOf_le (-W.fn)), (isCompactPolyhedron_sublevel hM hψ.1 hψ.2.1 ε).isCompact⟩
  obtain ⟨w, hw⟩ := W.inward
  have hlow : {x | ψ x < ε} ∈ 𝓝 p := ((L.continuous.norm).continuousAt).preimage_mem_nhds
    (Iio_mem_nhds (hp0.trans_lt hε.1))
  have ht : Filter.Tendsto (fun t : ℝ => t • w + p) (𝓝[>] 0) (𝓝 p) := by
    have hc : Continuous (fun t : ℝ => t • w + p) := by fun_prop
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  obtain ⟨t, ht0, htl⟩ := ((show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin).and
    (ht.eventually hlow)).exists
  have htw : 0 < W.fn (t • w + p) := by
    have h := W.fn.map_vadd p (t • w)
    change W.fn (t • w + p) = W.fn.contLinear (t • w) + W.fn p at h
    rw [h, map_smul, W.zero p hp, add_zero, smul_eq_mul]
    exact mul_pos ht0 hw
  have hint : (interior N).Nonempty := by
    refine ⟨_, mem_interior.2 ⟨ψ ⁻¹' Iio ε ∩ W.fn ⁻¹' Ioi 0, ?_,
      (isOpen_Iio.preimage L.continuous.norm).inter (isOpen_Ioi.preimage W.fn.continuous), htl, htw⟩⟩
    rintro x ⟨hx, hxW⟩
    have hle := (show ψ x < ε from hx).le
    exact ⟨(W.local_mem _ (hbox _ hle)).2 (show 0 < W.fn x from hxW).le, hle⟩
  have hspan := hcell.1.convex.interior_nonempty_iff_affineSpan_eq_top.1 hint
  have hb := isPLBall_of_isCell hcell (hint.mono interior_subset)
  rwa [← direction_affineSpan, hspan, AffineSubspace.direction_top, finrank_top] at hb

/-- The upper spine first collapses while retaining its cut-wall contact,
then collapses inside the seam wall. Every sufficiently small sublevel of its
neighborhood function is a PL ball of full ambient dimension. -/
theorem eventually_upper_ball {M Z F : Set E} (hM : IsCompactPolyhedron M) (hZM : Z ⊆ M)
    (hZF : Collapses Z F) (hwall : Z ∩ frontier M ⊆ F) (W : FlatWall M F)
    {p : E} (hp : p ∈ F) (hFp : Collapses F {p}) {ψ : E → ℝ} (hψ : IsNbhdFn M Z ψ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsPLBallE (finrank ℝ E) {x ∈ M | ψ x ≤ ε} := by
  have hpt : IsCompactPolyhedron ({p} : Set E) := by simpa using isCompactPolyhedron_convexHull_finset ({p} : Finset E)
  have hF := hFp.isCompactPolyhedron hpt
  have h₁ := expansionInv_of_wall_kept hM hF hpt (singleton_subset_iff.2 hp) hZM hZF hwall
  have h₂ := expansionInv_of_wall_tangent hM hpt hpt subset_rfl W hFp
  obtain ⟨χ, hχ, hball⟩ := W.exists_point_sublevels hM hp
  have he := ExpansionInv.trans hM hF (hZF.subset.trans hZM) h₁ h₂ ψ χ hψ hχ
  filter_upwards [he, hball] with ε ⟨e, _⟩ hb
  exact hb.of_plEquiv e.symm

namespace CutCoordinates

variable {d ni nr k : ℕ} {D : SurgeryData d ni nr k}
variable {A : (Fin (k + 1) → ℝ) × ℝ → Fin nr → ℝ} {T : ParametrizedTube D A}
variable (C : CutCoordinates D)

/-- The image of the closed upper face of the lower chart. -/
def seamFace (Q : FixedChart T) : Set ((Fin nr → ℝ) × (Fin (d - nr) → ℝ)) :=
  lowerMap Q C.toVerticalCut '' (modelBox k D.q' D.ca D.β ∩ {z | z.s = 1 / 2})

/-- The actual seam lies in a single affine wall chart of the clipped exterior;
the widened cut avoids all corners of the transverse rectangular boundary. -/
def seamFlatWall {r : ℝ} (Q : FixedChart T) (hsub : C.seamFace Q ⊆ ball 0 r) :
    FlatWall (C.carrier r) (C.seamFace Q) := by
  let V := (Fin nr → ℝ) × (Fin (d - nr) → ℝ)
  let τ := C.map.symm.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ (Fin nr → ℝ) (Fin (d - nr) → ℝ))
  let s := (ContinuousLinearMap.fst ℝ ℝ (Fin D.ca → ℝ)).comp τ
  let a := (ContinuousLinearMap.snd ℝ ℝ (Fin D.ca → ℝ)).comp τ
  let W : Set V := ball 0 r ∩ (s ⁻¹' Ioi (-1) ∩ a ⁻¹' ball 0 3)
  let f := s.toContinuousAffineMap - ContinuousAffineMap.const ℝ V (1 / 2 : ℝ)
  have ht (z : D.ModelPt) : τ (lowerMap Q C.toVerticalCut z) = SurgeryData.uPart z :=
    C.map.symm_apply_apply _
  have hs (z : D.ModelPt) : s (lowerMap Q C.toVerticalCut z) = z.s := congrArg Prod.fst (ht z)
  have ha (z : D.ModelPt) : a (lowerMap Q C.toVerticalCut z) = z.a := congrArg Prod.snd (ht z)
  have hfi (v : V) : f v = s v - 1 / 2 := rfl
  refine ⟨f, W, isOpen_ball.inter ((isOpen_Ioi.preimage s.continuous).inter (isOpen_ball.preimage a.continuous)),
    ?_, ?_, ?_, ?_⟩
  · intro p hp
    refine ⟨hsub hp, ?_⟩
    obtain ⟨z, ⟨hz, hzt⟩, rfl⟩ := hp
    change z.s = 1 / 2 at hzt
    refine ⟨?_, ?_⟩
    · change -1 < s _
      rw [hs, hzt]
      norm_num
    · change a _ ∈ ball 0 3
      rw [ha, mem_ball_zero_iff]
      linarith [hz.2.2.2.2.1]
  · rintro p ⟨hpr, hlo, hva⟩
    rw [C.mem_carrier_iff, and_iff_right (ball_subset_closedBall hpr), hfi, sub_nonneg]
    have hK : p.2 ∈ interior C.closedCut ↔ s p < 1 / 2 := by
      rw [C.interior_image, interior_cutBox]
      constructor
      · rintro ⟨v, hv, he⟩
        change (C.map.symm p.2).1 < 1 / 2
        rw [← he, C.map.symm_apply_apply]
        exact hv.1.2
      · exact fun h => ⟨C.map.symm p.2, ⟨⟨hlo, h⟩, hva⟩, C.map.apply_symm_apply _⟩
    exact hK.not.trans not_lt
  · rintro p ⟨z, ⟨_, hz⟩, rfl⟩
    rw [hfi, hs, show z.s = 1 / 2 from hz, sub_self]
  · let w : V := (0, C.map (1,0))
    refine ⟨w, ?_⟩
    change 0 < s w - 0
    have hw : s w = 1 := congrArg Prod.fst (C.map.symm_apply_apply (1,0))
    rw [hw]; norm_num

end CutCoordinates

end TopComb.MW.LinearFrame.LML
