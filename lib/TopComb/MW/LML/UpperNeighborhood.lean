module

public import TopComb.MW.LML.UpperCompact
public import TopComb.Unknot.ExpansionInv
public import TopComb.Unknot.SublevelBoundary
public import TopComb.Unknot.BallLocal
public import TopComb.Unknot.ColumnPair
public import TopComb.Unknot.CubeForms

@[expose] public section

/-!
# Simultaneous upper neighborhoods and their frontiers

A single PL neighborhood function on the compact clipped carrier gives compact
polyhedral neighborhoods of the spine and its trace. Small levels stay away
from the outer cube and from the obstacle. Their frontiers agree on the moving
sheet, including points on the cut wall where that sheet has boundary in the
exterior. Once both neighborhoods are recognized as PL balls this gives the
proper ball pair required by the upper chart.
-/

noncomputable section

open Set Metric Topology Filter TauCeti

namespace TopComb.MW.LinearFrame.LML

private theorem eventually_frontier_sublevel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} (hK : IsCompactPolyhedron K) {ψ : E → ℝ}
    (hψ : TauCeti.IsPLOn ψ K) (hψ0 : ∀ x ∈ K, 0 ≤ ψ x) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), let N := {x ∈ K | ψ x ≤ ε}
      N ∩ closure (K \ N) = {x ∈ K | ψ x = ε} := by
  filter_upwards [eventually_noPlateau hK hψ hψ0] with ε hreg
  ext x
  constructor
  · rintro ⟨⟨hx, hle⟩, hc⟩
    refine ⟨hx, le_antisymm hle (le_of_not_gt fun hlt => ?_)⟩
    have hlow := (hψ.continuousOn x hx).preimage_mem_nhdsWithin (Iio_mem_nhds hlt)
    obtain ⟨U, hU, hUi⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hlow
    obtain ⟨y, hyU, hyK, hyN⟩ := mem_closure_iff_nhds.1 hc U hU
    exact hyN ⟨hyK, (hUi ⟨hyU, hyK⟩ : ψ y < ε).le⟩
  · rintro ⟨hx, heq⟩
    refine ⟨⟨hx, heq.le⟩, mem_closure_iff_nhds.2 fun U hU => ?_⟩
    obtain ⟨y, ⟨hyK, hyU⟩, hlt⟩ := hreg x hx heq U hU
    exact ⟨y, hyU, hyK, fun hy => hlt.not_ge hy.2⟩

variable {d ni nr k : ℕ} {D : SurgeryData d ni nr k}

namespace CutCoordinates

variable (C : CutCoordinates D)

/-- A common sublevel construction on the compact carrier, with its boundary
measured in the original (unclipped) moving sheet. -/
structure CommonNeighborhood (Z W : Set ((Fin nr → ℝ) × (Fin (d - nr) → ℝ))) where
  radius : ℝ
  radius_pos : 0 < radius
  radius_lt : radius < 1
  cut_sub : C.closedCut ⊆ ball 0 radius
  spine_sub : Z ⊆ C.carrier radius
  fn : ((Fin nr → ℝ) × (Fin (d - nr) → ℝ)) → ℝ
  nbhdFn : IsNbhdFn (C.carrier radius) Z fn
  level : ℝ
  level_pos : 0 < level
  sublevel_sub : {x ∈ C.carrier radius | fn x ≤ level} ⊆ ball 0 radius ∩ W
  frontier_trace : let N := {x ∈ C.carrier radius | fn x ≤ level}
    let S := D.fi '' Cube ni
    frontier N ∩ S = (N ∩ S) ∩ closure (S \ (N ∩ S))

/-- Choose the common neighborhood at a level satisfying any additional
condition that holds for all sufficiently small positive levels. -/
theorem exists_commonNeighborhood_with {Z W : Set ((Fin nr → ℝ) × (Fin (d - nr) → ℝ))}
    (hZ : IsCompactPolyhedron Z) (hZE : Z ⊆ C.exterior) (hW : IsOpen W) (hZW : Z ⊆ W)
    (P : ℝ → (((Fin nr → ℝ) × (Fin (d - nr) → ℝ)) → ℝ) → ℝ → Prop)
    (hP : ∀ r : ℝ, 0 < r → r < 1 → C.closedCut ⊆ ball 0 r → Z ⊆ ball 0 r →
      Z ⊆ C.carrier r → ∀ ψ, IsNbhdFn (C.carrier r) Z ψ → ∀ᶠ ε in 𝓝[>] 0, P r ψ ε) :
    ∃ B : C.CommonNeighborhood Z W, P B.radius B.fn B.level := by
  obtain ⟨r, hr0, hr1, hcut, hZb, hZc⟩ := C.exists_carrier_radius hZ.isCompact hZE
  let M := C.carrier r
  let S := D.fi '' Cube ni
  let Y := M ∩ S
  have hM := C.isCompactPolyhedron_carrier hcut
  have hY := C.isCompactPolyhedron_movingCarrier hcut
  obtain ⟨ψ, hψ⟩ := exists_isNbhdFn hM hZ hZc
  have hψY : TauCeti.IsPLOn ψ Y := hψ.1.mono inter_subset_left
  have hY0 : ∀ y ∈ Y, 0 ≤ ψ y := fun y hy => hψ.2.1 y hy.1
  have hsmall := eventually_sublevel_subset hM.isCompact hψ.1.continuousOn hψ.2.1 (isOpen_ball.inter hW)
    (fun x hx h0 => ⟨hZb ((hψ.2.2 x hx).1 h0), hZW ((hψ.2.2 x hx).1 h0)⟩)
  have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε, hadd, hε, hsub, hfr, hfrY⟩ := ((hP r hr0 hr1 hcut hZb hZc ψ hψ).and (hpos.and
    (hsmall.and ((eventually_frontier_sublevel hM hψ.1 hψ.2.1).and
      (eventually_frontier_sublevel hY hψY hY0))))).exists
  let N := {x ∈ M | ψ x ≤ ε}
  let P := {x ∈ Y | ψ x ≤ ε}
  have hP : P = N ∩ S := by ext x; exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩
  have hNcl : IsClosed N := (isCompactPolyhedron_sublevel hM hψ.1 hψ.2.1 ε).isClosed
  refine ⟨⟨r, hr0, hr1, hcut, hZc, ψ, hψ, ε, hε, hsub, ?_⟩, hadd⟩
  change frontier N ∩ S = (N ∩ S) ∩ closure (S \ (N ∩ S))
  ext p
  constructor
  · rintro ⟨hpfr, hpS⟩
    have hpN : p ∈ N := hNcl.frontier_subset hpfr
    have hpr : p ∈ ball 0 r := (hsub hpN).1
    refine ⟨⟨hpN, hpS⟩, ?_⟩
    by_cases hpk : p.2 ∈ C.closedCut
    · have hfix : p.1 ∈ Cube nr := mem_closedBall_zero_iff.2
        (((le_max_left _ _).trans_lt (mem_ball_zero_iff.1 hpr)).le.trans hr1.le)
      refine closure_mono ?_ (C.mem_closure_moving_fiber hfix hpS hpk)
      exact fun y hy => ⟨hy.1, fun h => (C.mem_carrier_iff.1 h.1.1).2 hy.2⟩
    · have hpint : p ∈ interior M := by
        apply mem_interior.2
        exact ⟨ball 0 r ∩ Prod.snd ⁻¹' C.closedCutᶜ,
          fun _ ⟨hyb, hyk⟩ => C.mem_carrier_iff.2 ⟨ball_subset_closedBall hyb, fun hi => hyk (interior_subset hi)⟩,
          isOpen_ball.inter (C.isCompactPolyhedron_closedCut.isClosed.isOpen_compl.preimage continuous_snd), hpr, hpk⟩
      have hfp := hpfr
      rw [frontier_eq_closure_inter_closure] at hfp
      have hcM : p ∈ closure (M \ N) := closure_mono (inter_subset_inter_left _ interior_subset)
        (isOpen_interior.inter_closure ⟨hpint, hfp.2⟩)
      have heq : ψ p = ε := ((Set.ext_iff.1 hfr p).1 ⟨hpN, hcM⟩).2
      have hcp : p ∈ P ∩ closure (Y \ P) := (Set.ext_iff.1 hfrY p).2 ⟨⟨hpN.1, hpS⟩, heq⟩
      rw [← hP]
      exact closure_mono (sdiff_subset_sdiff_left inter_subset_right) hcp.2
  · rintro ⟨⟨hpN, hpS⟩, hc⟩
    refine ⟨?_, hpS⟩
    rw [frontier_eq_closure_inter_closure]
    have hcom : S \ (N ∩ S) ⊆ Nᶜ := fun _ hy hyN => hy.2 ⟨hyN, hy.1⟩
    exact ⟨subset_closure hpN, closure_mono hcom hc⟩

/-- A compact simultaneous neighborhood of the spine in any prescribed open set. -/
theorem exists_commonNeighborhood {Z W : Set ((Fin nr → ℝ) × (Fin (d - nr) → ℝ))}
    (hZ : IsCompactPolyhedron Z) (hZE : Z ⊆ C.exterior) (hW : IsOpen W) (hZW : Z ⊆ W) :
    Nonempty (C.CommonNeighborhood Z W) := by
  obtain ⟨B, _⟩ := C.exists_commonNeighborhood_with hZ hZE hW hZW (fun _ _ _ => True)
    (fun _ _ _ _ _ _ _ _ => Filter.Eventually.of_forall fun _ => trivial)
  exact ⟨B⟩

namespace CommonNeighborhood

variable {C} {Z W : Set ((Fin nr → ℝ) × (Fin (d - nr) → ℝ))}
variable (B : C.CommonNeighborhood Z W)

/-- The compact upper sublevel. -/
def upper : Set ((Fin nr → ℝ) × (Fin (d - nr) → ℝ)) :=
  {x ∈ C.carrier B.radius | B.fn x ≤ B.level}

/-- Its trace on the actual moving sheet. -/
def trace : Set ((Fin nr → ℝ) × (Fin (d - nr) → ℝ)) := B.upper ∩ D.fi '' Cube ni

theorem upper_poly : IsCompactPolyhedron B.upper :=
  isCompactPolyhedron_sublevel (C.isCompactPolyhedron_carrier B.cut_sub) B.nbhdFn.1 B.nbhdFn.2.1 B.level

theorem trace_poly : IsCompactPolyhedron B.trace :=
  B.upper_poly.inter ((isCell_closedBall_zero 1).isCompactPolyhedron.image D.fi_pl.isPLOn)

theorem spine_subset : Z ⊆ B.upper := fun _ hz =>
  ⟨B.spine_sub hz, ((B.nbhdFn.2.2 _ (B.spine_sub hz)).2 hz).trans_le B.level_pos.le⟩

theorem upper_subset_exterior : B.upper ⊆ C.exterior := fun _ hp =>
  ⟨ball_subset_ball B.radius_lt.le (B.sublevel_sub hp).1, (C.mem_carrier_iff.1 hp.1).2⟩

/-- The sheet restriction uses the very same function, with zero set exactly
the trace of the spine. -/
theorem trace_nbhdFn : IsNbhdFn (C.carrier B.radius ∩ D.fi '' Cube ni) (Z ∩ D.fi '' Cube ni) B.fn :=
  ⟨B.nbhdFn.1.mono inter_subset_left, fun p hp => B.nbhdFn.2.1 p hp.1, fun p hp =>
    ⟨fun h => ⟨(B.nbhdFn.2.2 p hp.1).1 h, hp.2⟩, fun h => (B.nbhdFn.2.2 p hp.1).2 h.1⟩⟩

/-- Each point of the spine on the cut wall belongs to the upper frontier. -/
theorem spine_cut_frontier {p : (Fin nr → ℝ) × (Fin (d - nr) → ℝ)}
    (hp : p ∈ Z) (hk : p.2 ∈ C.closedCut) : p ∈ frontier B.upper :=
  C.mem_frontier_of_mem_closedCut B.upper_subset_exterior (B.spine_subset hp) hk

/-- Ball recognition for both sublevels implies properness, including contact
at the seam. The dimension and boundary of the moving sheet come from the
input embedding and its properness in the ambient cube. -/
theorem proper_of_balls (hN : IsPLBallE d B.upper) (hP : IsPLBallE ni B.trace) :
    IsProperBallPair d ni B.upper B.trace := by
  let S := D.fi '' Cube ni
  let e : PLEquiv (Cube ni) S := PLEquiv.ofInjOn' (isCell_closedBall_zero 1).isCompactPolyhedron
    D.fi_pl.isPLOn D.fi_inj rfl
  have he : ∀ x : Cube ni, (e.toHomeomorph x : _) = D.fi x := fun x =>
    PLEquiv.ofInjOn'_apply _ _ _ _ x
  have hS : IsPLBallE ni S := (isPLBall_closedBall ni).of_plEquiv e
  have hf : Module.finrank ℝ ((Fin nr → ℝ) × (Fin (d - nr) → ℝ)) = d := by
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun]
    have := D.whitney_r
    omega
  refine ⟨⟨hN, hP, inter_subset_left⟩, ?_⟩
  have hBd : B.trace ∩ plBoundary d B.upper = frontier B.upper ∩ S := by
    rw [plBoundary_eq_frontier_of_finrank hf hN B.upper_poly.isClosed]
    exact Set.ext fun x => ⟨fun h => ⟨h.2, h.1.2⟩,
      fun h => ⟨⟨B.upper_poly.isClosed.frontier_subset h.1, h.2⟩, h.1⟩⟩
  rw [hBd]
  refine B.frontier_trace.trans ?_
  change B.trace ∩ closure (S \ B.trace) = plBoundary ni B.trace
  have hni : ni ≠ 0 := by
    have := D.whitney_r
    have := D.pair
    omega
  obtain ⟨m, hm'⟩ := Nat.exists_eq_succ_of_ne_zero hni
  have hm : ni = m + 1 := hm'
  have hS' : IsPLBallE (m + 1) S := by rwa [← hm]
  have hP' : IsPLBallE (m + 1) B.trace := by rwa [← hm]
  have hoff : B.trace ∩ plManifoldBoundary m S = ∅ := by
    rw [hS'.plManifoldBoundary_eq, ← hm]
    apply eq_empty_iff_forall_notMem.2
    rintro p ⟨hp, hpbd⟩
    obtain ⟨x, hx, rfl⟩ := hp.2
    have hxbd : D.fi x ∈ plBoundary ni S ↔ x ∈ plBoundary ni (Cube ni) := by
      rw [← he ⟨x, hx⟩]
      exact e.image_plBoundary (isPLBall_closedBall ni) _
    have hxunit : x ∈ CubeBd ni := by
      change x ∈ sphere 0 1
      rw [← plBoundary_closedBall ni]
      exact hxbd.1 hpbd
    have hxo := (D.fi_proper x hx).2 hxunit
    exact (ne_of_lt (mem_ball_zero_iff.1 ((B.upper_subset_exterior hp.1).1)))
      (mem_sphere_zero_iff_norm.1 hxo)
  have hboundary := UKCollar.inter_closure_sdiff_eq hS'.isPLManifold hP' (show B.trace ⊆ S from inter_subset_right) hoff
  rwa [← hm] at hboundary

end CommonNeighborhood

end CutCoordinates
end TopComb.MW.LinearFrame.LML
