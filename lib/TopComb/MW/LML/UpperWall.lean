module

public import TopComb.MW.LML.UpperChart
public import TopComb.MW.LML.MovingWall
public import TopComb.Unknot.LocatedRefine

@[expose] public section

/-!
# Collapse in a locally straight boundary

Subdivide the ribbon collapse by finitely many coordinate charts and by the
affine pieces of their maps. In each resulting step both the carrier and the
removed prism are in a single set of straight coordinates. The fixed disk can
extend arbitrarily far out of the chart.
-/

noncomputable section

open Set Metric Filter Topology TauCeti Module

namespace TopComb.MW.LinearFrame.LML

variable {n : ℕ}
local notation "E" => Fin n → ℝ

/-- A piecewise-linear coordinate change straightening the zero height of a
compact carrier on an open window. -/
structure WallCoordinates (M : Set E) (height : E → ℝ) where
  chart : E ≃ₜ E
  forward_pl : TauCeti.IsPLOn chart univ
  inverse_pl : TauCeti.IsPLOn chart.symm univ
  window : Set E
  window_open : IsOpen window
  level : E →ᴬ[ℝ] ℝ
  inward : ∃ w, 0 < level.contLinear w
  local_mem : ∀ z ∈ window, z ∈ M ↔ 0 ≤ height z
  local_level : ∀ z ∈ window, level (chart z) = height z

/-- Finitely many convex closed pieces carry affine formulas for the wall
charts, covering any compact subset of their domains. -/
theorem exists_affine_wall_cover {M R : Set E} {height : E → ℝ} (hR : IsCompact R)
    (hloc : ∀ x ∈ R, ∃ H : WallCoordinates M height, x ∈ H.window) :
    ∃ (J : Type) (_ : Fintype J) (Δ : J → Set E) (H : J → WallCoordinates M height)
      (A : J → E →ᴬ[ℝ] E), (∀ j, IsConvexPolyhedron (Δ j)) ∧ R ⊆ ⋃ j, Δ j ∧
      (∀ j, Δ j ⊆ (H j).window) ∧ ∀ j, EqOn (H j).chart (A j) (Δ j) := by
  classical
  have hloc' (x : R) : ∃ (H : WallCoordinates M height) (r : ℝ), 0 < r ∧ closedBall (x:E) r ⊆ H.window := by
    obtain ⟨H,hx⟩ := hloc x x.2
    obtain ⟨r,hr,hrW⟩ := Metric.mem_nhds_iff.1 (H.window_open.mem_nhds hx)
    exact ⟨H,r/2,half_pos hr,(closedBall_subset_ball (half_lt_self hr)).trans hrW⟩
  choose H r hr hW using hloc'
  obtain ⟨t,ht⟩ := hR.elim_finite_subcover (fun x : R => ball (x:E) (r x)) (fun _ => isOpen_ball)
    (fun x hx => mem_iUnion.2 ⟨⟨x,hx⟩,mem_ball_self (hr _)⟩)
  let P (x : R) := closedBall (x:E) (r x)
  have hdec (x : R) := isPiecewiseAffineOn_iff.1
    (((H x).forward_pl.mono (subset_univ (P x))).isPiecewiseAffineOn_of_isCompact_of_finiteDimensional
      (isCompact_closedBall _ _))
  choose N C A hC hcov heq using hdec
  let J := Σ x : t, Fin (N x)
  refine ⟨J,inferInstance,fun j => P j.1 ∩ C j.1 j.2,fun j => H j.1,fun j => A j.1 j.2,
    fun j => (isConvexPolyhedron_closedBall_pi _ (hr j.1).le).inter (hC j.1 j.2),?_,
    fun j => inter_subset_left.trans (hW j.1),fun j => heq j.1 j.2⟩
  intro z hz
  obtain ⟨x,hxt,hzx⟩ := mem_iUnion₂.1 (ht hz)
  have hp : z ∈ P x := ball_subset_closedBall hzx
  obtain ⟨i,hi⟩ := mem_iUnion.1 (hcov x hp)
  exact mem_iUnion.2 ⟨⟨⟨x,hxt⟩,i⟩,hp,hi⟩

/-- One chart transports a located prism and its arbitrary fixed part. -/
theorem WallCoordinates.expansion_of_model {M X Y V : Set E} {height : E → ℝ}
    (H : WallCoordinates M height) (hM : IsCompactPolyhedron M) (hY : IsCompactPolyhedron Y)
    (hV : IsCompactPolyhedron V) (hVY : V ⊆ Y) (hXM : X ⊆ M) {k : ℕ}
    {φ : ((Fin (k+1) → ℝ) × ℝ) →ᵃ[ℝ] E} {a b : (Fin (k+1) → ℝ) →ᵃ[ℝ] ℝ}
    (hc : IsPrismCollapse X Y k φ a b) (A : E →ᴬ[ℝ] E) (hA : EqOn H.chart A (φ '' prism a b))
    (hmodel : PrismFacetModel (H.chart '' M) (A.toAffineMap.comp φ) a b) :
    ExpansionInv M X Y V := by
  let φ' := A.toAffineMap.comp φ
  have hφ (p) (hp : p ∈ prism a b) : φ' p = H.chart (φ p) := (hA ⟨p,hp,rfl⟩).symm
  have him (S) (hS : S ⊆ prism a b) : φ' '' S = H.chart '' (φ '' S) := by
    rw [image_image]
    exact image_congr (fun p hp => hφ p (hS hp))
  have hY' := hY.image (H.forward_pl.mono (subset_univ _))
  apply expansionInv_of_ambient_image H.chart H.forward_pl H.inverse_pl
  apply expansionInv_of_model absorbModelCornerStmt (hM.image (H.forward_pl.mono (subset_univ _))) hY'
    (hV.image (H.forward_pl.mono (subset_univ _))) (image_mono hVY) (φ := φ') (a := a) (b := b)
    _ (image_mono hXM) hmodel
  refine ⟨hc.1,fun p hp q hq he => hc.2.1 hp hq (H.chart.injective ((hφ p hp).symm.trans (he.trans (hφ q hq)))),
    hY'.isClosed,?_,?_⟩
  · rw [hc.2.2.2.1,image_union,him _ subset_rfl]
  · rw [him _ subset_rfl,him _ (prismKept_subset_prism a b),← image_inter H.chart.injective,hc.2.2.2.2]

/-- A prism in a locally straight wall has a single tangent facet in the
coordinates in which both the wall and this prism are affine. -/
theorem WallCoordinates.expansion_of_tangent {M X Y V : Set E} {height : E → ℝ}
    (H : WallCoordinates M height) (hM : IsCompactPolyhedron M) (hY : IsCompactPolyhedron Y)
    (hV : IsCompactPolyhedron V) (hVY : V ⊆ Y) (hXM : X ⊆ M) {k : ℕ}
    {φ : ((Fin (k+1) → ℝ) × ℝ) →ᵃ[ℝ] E} {a b : (Fin (k+1) → ℝ) →ᵃ[ℝ] ℝ}
    (hc : IsPrismCollapse X Y k φ a b) (A : E →ᴬ[ℝ] E) (hA : EqOn H.chart A (φ '' prism a b))
    (hW : φ '' prism a b ⊆ H.window) (hz : ∀ x ∈ φ '' prism a b, height x = 0) :
    ExpansionInv M X Y V := by
  let φ' := A.toAffineMap.comp φ
  have hφ (p) (hp : p ∈ prism a b) : φ' p = H.chart (φ p) := (hA ⟨p,hp,rfl⟩).symm
  apply H.expansion_of_model hM hY hV hVY hXM hc A hA
  let U := φ' '' prism a b
  let W : FlatWall (H.chart '' M) U :=
    { fn := H.level
      window := H.chart '' H.window
      window_open := H.chart.isOpenMap _ H.window_open
      sub := by rintro _ ⟨p,hp,rfl⟩; exact ⟨_,hW ⟨p,hp,rfl⟩,(hφ p hp).symm⟩
      local_mem := by
        rintro _ ⟨x,hx,rfl⟩
        rw [H.local_level x hx, H.chart.injective.mem_set_image, H.local_mem x hx]
      zero := by
        rintro _ ⟨p,hp,rfl⟩
        rw [hφ p hp,H.local_level _ (hW ⟨p,hp,rfl⟩),hz _ ⟨p,hp,rfl⟩]
      inward := H.inward }
  exact W.prismModel subset_rfl hc.1

/-- Collapse a ribbon inside a locally straight boundary, keeping an attached
compact polyhedron whose intersection with the ribbon survives the collapse. -/
theorem expansionInv_of_local_wall {M R F K V : Set E} {height : E → ℝ}
    (hM : IsCompactPolyhedron M) (hF : IsCompactPolyhedron F) (hK : IsCompactPolyhedron K)
    (hV : IsCompactPolyhedron V) (hVF : V ⊆ F ∪ K) (hsub : R ∪ K ⊆ M)
    (hRF : Collapses R F) (hKR : K ∩ R ⊆ F) (hz : ∀ x ∈ R, height x = 0)
    (hloc : ∀ x ∈ R, ∃ H : WallCoordinates M height, x ∈ H.window) :
    ExpansionInv M (R ∪ K) (F ∪ K) V := by
  classical
  obtain ⟨J,_,Δ,H,A,hΔ,hcov,hW,hA⟩ := exists_affine_wall_cover (hRF.isCompactPolyhedron hF).isCompact hloc
  have aux {B : Set E} (h : CollapsesIn (PrismIn Δ) B F) : B ⊆ R → ExpansionInv M (B ∪ K) (F ∪ K) V := by
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact fun h => ExpansionInv.refl hM hV (hVF.trans ((union_subset_union_left K h).trans hsub))
    | @head X Y hXY hY ih =>
      intro hXR
      have hYX := hXY.elemCollapse.subset
      have hFY := (CollapsesIn.collapses hY).subset
      have hYP := (CollapsesIn.collapses hY).isCompactPolyhedron hF
      have hXM := (union_subset_union_left K hXR).trans hsub
      apply ExpansionInv.trans hM (hYP.union hK) ((union_subset_union_left K hYX).trans hXM)
        _ (ih (hYX.trans hXR))
      obtain ⟨C,B,_,hyClosed,hCY,hX,⟨j,hCj⟩,k,φ,a,b,hab,hinj,hC,hB⟩ := hXY
      have hCR : C ⊆ R := subset_union_right.trans (hX ▸ hXR)
      have hCK : C ∩ K ⊆ Y := fun _ hh => hFY (hKR ⟨hh.2,hCR hh.1⟩)
      have hc : IsPrismCollapse (X∪K) (Y∪K) k φ a b := by
        refine ⟨hab,hinj,hyClosed.union hK.isClosed,?_,?_⟩
        · rw [hX,← hC,union_right_comm]
        · rw [← hC,← hB,← hCY,inter_union_distrib_left,union_eq_left]
          exact fun x hx => ⟨hx.1,hCK hx⟩
      exact (H j).expansion_of_tangent hM (hYP.union hK) hV
        (hVF.trans (union_subset_union_left K hFY)) hXM hc (A j)
        ((hA j).mono (hC ▸ hCj)) ((hC ▸ hCj).trans (hW j)) (fun x hx => hz x ((hC ▸ hCR) hx))
  exact aux (hRF.collapsesIn Δ hΔ hcov) subset_rfl

end TopComb.MW.LinearFrame.LML

namespace TopComb.MW.LinearFrame.LML

variable {n : ℕ}
local notation "E" => Fin n → ℝ

/-- A prism already straight in chart coordinates may meet the wall in its
entire free top. This orientation occurs when the moving cylinder collapses
away from the seam towards its raised end. -/
theorem WallCoordinates.expansion_of_top {M X Y V : Set E} {height : E → ℝ}
    (H : WallCoordinates M height) (hM : IsCompactPolyhedron M) (hY : IsCompactPolyhedron Y)
    (hV : IsCompactPolyhedron V) (hVY : V ⊆ Y) (hXM : X ⊆ M) {k : ℕ}
    {φ : ((Fin (k+1) → ℝ) × ℝ) →ᵃ[ℝ] E} {a b : (Fin (k+1) → ℝ) →ᵃ[ℝ] ℝ}
    (hc : IsPrismCollapse (H.chart '' X) (H.chart '' Y) k φ a b)
    (hW : φ '' prism a b ⊆ H.chart '' H.window)
    (htop : ∀ x ∈ modelSimplex k, H.level (φ (x,b x)) = 0)
    (hbottom : ∃ x ∈ modelSimplex k, a x < b x ∧ 0 < H.level (φ (x,a x))) :
    ExpansionInv M X Y V := by
  apply expansionInv_of_ambient_image H.chart H.forward_pl H.inverse_pl
  apply expansionInv_of_model absorbModelCornerStmt (hM.image (H.forward_pl.mono (subset_univ _)))
    (hY.image (H.forward_pl.mono (subset_univ _))) (hV.image (H.forward_pl.mono (subset_univ _)))
    (image_mono hVY) hc (image_mono hXM)
  refine ⟨H.chart '' H.window,Unit,inferInstance,fun _ => H.level,fun _ => 2,
    H.chart.isOpenMap _ H.window_open,hW,?_,?_,?_,?_,?_,?_⟩
  · rintro _ ⟨u,hu,rfl⟩
    have hm : H.chart u ∈ H.chart '' M ↔ u ∈ M := H.chart.injective.mem_set_image
    rw [hm,H.local_mem _ hu]
    exact ⟨fun hh () => (H.local_level _ hu).symm ▸ hh, fun hh => H.local_level _ hu ▸ hh ()⟩
  · norm_num
  · norm_num
  · intro _ _
    refine ⟨?_,htop⟩
    obtain ⟨x,hx,hab,hpos⟩ := hbottom
    let g := H.level.toAffineMap.comp φ
    have h := g.linear_apply_vsub (x,b x) (x,a x)
    change g.linear (((x,b x) : (Fin (k+1) → ℝ) × ℝ) - (x,a x)) =
      H.level (φ (x,b x)) - H.level (φ (x,a x)) at h
    have hd : ((x,b x) : (Fin (k+1) → ℝ) × ℝ) - (x,a x) = (b x-a x) • (0,1) := by
      ext <;> simp
    rw [hd,map_smul,smul_eq_mul,htop x hx,zero_sub] at h
    by_contra! hn
    exact (h.trans_lt (neg_lt_zero.2 hpos)).not_ge (mul_nonneg (sub_nonneg.2 hab.le) hn)
  · exact fun _ _ _ _ => Subsingleton.elim _ _
  · exact ⟨0,by norm_num⟩

namespace CutCoordinates

variable {d ni nr k : ℕ} {D : SurgeryData d ni nr k} {C : CutCoordinates D} {r : ℝ} {z : Fin ni → ℝ}

/-- Globalize the actual closed wall chart. On its open window in the
moving-sheet parameters both the carrier test and the physical height agree. -/
theorem MovingWallChart.exists_wallCoordinates (W : MovingWallChart C r z) :
    ∃ H : WallCoordinates ((Cube ni) ∩ D.fi ⁻¹' C.carrier r) (fun u => (C.map.symm (D.fi u).2).1-1/2),
      z ∈ H.window ∧ H.window ⊆ W.source ∧
      ∀ u ∈ H.window, ∀ hu : u ∈ W.source, H.chart u = (W.chart.toHomeomorph ⟨u,hu⟩ : Fin ni → ℝ) := by
  let p : W.source := ⟨z,interior_subset W.center_interior⟩
  have ht : (W.chart.toHomeomorph p : Fin ni → ℝ) ∈ interior (closedBall 0 W.radius) := by
    rw [W.center, interior_closedBall _ W.radius_pos.ne']; exact mem_ball_self W.radius_pos
  obtain ⟨e,hf,hg,he⟩ := exists_ambient_pl_chart W.chart p W.center_interior ht
  have hnear : ∀ᶠ u in 𝓝 z, u ∈ W.source ∧ ∀ hu : u ∈ W.source, e u = (W.chart.toHomeomorph ⟨u,hu⟩ : Fin ni → ℝ) :=
    Filter.Eventually.and (mem_interior_iff_mem_nhds.1 W.center_interior) he
  obtain ⟨O,hO,hopen,hz⟩ := _root_.mem_nhds_iff.1 hnear
  let H : WallCoordinates (Cube ni ∩ D.fi ⁻¹' C.carrier r) (fun u => (C.map.symm (D.fi u).2).1-1/2) :=
    { chart := e
      forward_pl := hf
      inverse_pl := hg
      window := O
      window_open := hopen
      level := W.level.toContinuousAffineMap
      inward := W.inward
      local_mem := fun u hu => by
        have hsource := (hO hu).1
        have hcube : u ∈ Cube ni := ball_subset_closedBall (W.source_inside hsource)
        change (u ∈ Cube ni ∧ D.fi u ∈ C.carrier r) ↔ _
        rw [and_iff_right hcube,W.carrier ⟨u,hsource⟩,W.height]
      local_level := fun u hu => by
        change W.level (e u) = _
        rw [(hO hu).2 (hO hu).1,W.height] }
  exact ⟨H,hz,fun _ hu => (hO hu).1,fun _ hu => (hO hu).2⟩

end CutCoordinates
end TopComb.MW.LinearFrame.LML

namespace TopComb.MW.LinearFrame.LML

/-- Once boundary-compatible expansions reach a point in the ordinary
interior of the carrier, every sufficiently small sublevel of the original
spine is a full-dimensional ball. -/
theorem eventually_ball_of_expansion_to_interior_point {n : ℕ} {M Z : Set (Fin n → ℝ)}
    {p : Fin n → ℝ} (hp : p ∈ interior M) (hexp : ExpansionInv M Z {p} ∅)
    {ψ : (Fin n → ℝ) → ℝ} (hψ : IsNbhdFn M Z ψ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsPLBallE n {x ∈ M | ψ x ≤ ε} := by
  let f : (Fin n → ℝ) → ℝ := fun x => ‖x - p‖
  let t := ContinuousAffineMap.id ℝ (Fin n → ℝ) - ContinuousAffineMap.const ℝ _ p
  have hf : IsNbhdFn M {p} f := by
    refine ⟨(isPLOn_norm univ).comp (isPLOn_continuousAffineMap t M) (mapsTo_univ _ _),
      fun _ _ => norm_nonneg _, fun x _ => ?_⟩
    simp [f,sub_eq_zero]
  have he := hexp ψ f hψ hf
  obtain ⟨r,hr,hrM⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hp)
  filter_upwards [he,Ioo_mem_nhdsGT hr] with ε ⟨e,_⟩ hε
  apply IsPLBallE.of_plEquiv _ e.symm
  have hset : {x ∈ M | f x ≤ ε} = closedBall p ε := by
    ext x
    simp only [mem_ofPred_eq,mem_closedBall,dist_eq_norm]
    exact ⟨And.right,fun h => ⟨hrM ((closedBall_subset_ball hε.2) (mem_closedBall.2 (dist_eq_norm x p ▸ h))),h⟩⟩
  rw [hset]
  have hc : IsConvexCell (closedBall p ε) := ⟨isConvexPolyhedron_closedBall_pi p hε.1.le,isCompact_closedBall _ _⟩
  have hin : p ∈ interior (closedBall p ε) := by rw [interior_closedBall _ hε.1.ne']; exact mem_ball_self hε.1
  have hh := isPLBall_of_isCell hc ⟨_,interior_subset hin⟩
  rw [← direction_affineSpan, hc.1.convex.interior_nonempty_iff_affineSpan_eq_top.1 ⟨_,hin⟩,
    AffineSubspace.direction_top, finrank_top, finrank_fin_fun] at hh
  exact hh

end TopComb.MW.LinearFrame.LML
