module

public import TopComb.MW.LML.FixedSheet
public import TopComb.MW.LML.GeneralPosition
public import TopComb.MW.LML.UpperCollapse
public import TopComb.MW.PLB.Support
public import TopComb.Unknot.CubeForms
public import TopComb.Unknot.CornerC2
public import TopComb.Unknot.PairNbhdCollar
public import TopComb.Unknot.SublevelBall

@[expose] public section

/-!
# A regular neighborhood of the fixed-sheet spine

Adjoin the spanning disk to the parametrized tube. Their intersection is exactly the
core, so the fiberwise collapse extends over the disk. A small sublevel neighborhood
of this spine is a ball disjoint from the obstacle. The same level on the slice gives
its trace, with the ambient ball boundary at exactly that level.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric TauCeti Topology Filter

variable {d ni nr k : ℕ} {D : SurgeryData d ni nr k}
  {A : (Fin (k+1) → ℝ) × ℝ → Fin nr → ℝ}

/-- The embedded tube collapses onto the original parametrized core. -/
theorem ParametrizedTube.collapses_to_core (T : ParametrizedTube D A)
    (hend : ∀ x ∈ CubeBd (k+1), A (x,1) = D.u x) :
    Collapses (T.tube '' tubeDomain k D.q') (D.u '' CubeBd (k+1)) := by
  have hc := collapses_prod_cube_zero (L4.isCompactPolyhedron_sphere (k+1))
    (by norm_num : (0:ℝ) < 2) D.q'
  have h := hc.image ((isCompact_sphere _ _).prod isCompact_singleton) T.pl T.inj
  have he (x : Fin (k+1) → ℝ) (hx : x ∈ CubeBd (k+1)) : T.tube (x,0) = D.u x := by
    simpa [hend x hx] using T.ray ⟨x,hx⟩ 0 ⟨by norm_num, by norm_num⟩
  have hi : T.tube '' (CubeBd (k+1) ×ˢ {(0 : Fin D.q' → ℝ)}) = D.u '' CubeBd (k+1) := by
    ext p
    constructor
    · rintro ⟨⟨x,y⟩, ⟨hx, rfl : y=0⟩, rfl⟩
      exact ⟨x,hx,(he x hx).symm⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨(x,0), ⟨hx,rfl⟩, he x hx⟩
  change Collapses _ (T.tube '' (CubeBd (k+1) ×ˢ {(0 : Fin D.q' → ℝ)})) at h
  rwa [hi] at h

/-- A collapsible spine in the open fixed sheet. Its trace on the slice is the entire
tube, and every point of the spine avoids the fixed-sheet obstacle. -/
structure FixedSpine (T : ParametrizedTube D A) where
  carrier : Set (Fin nr → ℝ)
  collapse : ∃ x ∈ carrier, Collapses carrier {x}
  inside : carrier ⊆ ball 0 1
  off : ∀ x ∈ carrier, (x, (0 : Fin (d-nr) → ℝ)) ∉ D.Ξ
  trace : carrier ∩ D.M = T.tube '' tubeDomain k D.q'

theorem exists_fixedSpine (T : ParametrizedTube D A) (hm : 2*k+3 ≤ ni+nr-d)
    (hend : ∀ x ∈ CubeBd (k+1), A (x,1) = D.u x) : Nonempty (FixedSpine T) := by
  obtain ⟨B,hB,hbd,hinside,hM,hoff⟩ := TopComb.MW.LML.exists_fixedSheetDisk D hm
  let X := T.tube '' tubeDomain k D.q'
  let S := D.u '' CubeBd (k+1)
  have hXS : Collapses X S := T.collapses_to_core hend
  have hXM : X ⊆ D.M := fun _ ⟨p,hp,he⟩ => he ▸ (T.mapsTo hp).1
  have hBS : B ∩ X ⊆ S := (inter_subset_inter_right _ hXM).trans hM.le
  have hSB : S ⊆ B := by
    change D.u '' CubeBd (k+1) ⊆ B
    rw [← hbd]
    exact plBoundary_subset _ _
  have hXB := hXS.union_right hB.isPLManifold.1.isClosed hBS
  rw [union_eq_right.2 hSB] at hXB
  obtain ⟨x,hx,hBx⟩ := PairCollar.exists_collapses_of_isPLBall hB
  refine ⟨⟨X ∪ B, ⟨x, Or.inr hx, hXB.trans hBx⟩, union_subset ?_ hinside, ?_, ?_⟩⟩
  · rintro _ ⟨p,hp,rfl⟩
    exact (T.mapsTo hp).2
  · rintro x (⟨p,hp,rfl⟩ | hx)
    · exact T.off p hp
    · exact disjoint_left.1 hoff ⟨x,hx,rfl⟩
  · rw [union_inter_distrib_right, inter_eq_left.2 hXM, hM]
    exact union_eq_left.2 hXS.subset

/-- The ambient ball and its defining function. The zero set on the slice is exactly
the tube, and its level set is the ambient ball boundary. -/
structure FixedSublevel (T : ParametrizedTube D A) where
  fn : (Fin nr → ℝ) → ℝ
  level : ℝ
  level_pos : 0 < level
  ballSet : Set (Fin nr → ℝ)
  isBall : IsPLBallE nr ballSet
  inside : ballSet ⊆ ball 0 1
  off : ∀ x ∈ ballSet, (x, (0 : Fin (d-nr) → ℝ)) ∉ D.Ξ
  eq_sublevel : ballSet = {x ∈ Cube nr | fn x ≤ level}
  boundary : ∀ x ∈ ballSet, x ∈ plBoundary nr ballSet ↔ fn x = level
  sliceFn : IsNbhdFn D.M (T.tube '' tubeDomain k D.q') fn

/-- Build the fixed-sheet ball. An arbitrary extra condition on the level and function
may be imposed if it eventually holds for every neighborhood function of the tube on
the slice. This allows simultaneous comparison with the enlarged normal chart. -/
theorem FixedSpine.exists_sublevel_with (T : ParametrizedTube D A) (S : FixedSpine T)
    (P : ((Fin nr → ℝ) → ℝ) → ℝ → Prop)
    (hP : ∀ f, IsNbhdFn (Cube nr) S.carrier f → IsNbhdFn D.M (T.tube '' tubeDomain k D.q') f → ∀ᶠ e in 𝓝[>] (0:ℝ), P f e) :
    ∃ N : FixedSublevel T, P N.fn N.level := by
  obtain ⟨x₀,h₀,hc⟩ := S.collapse
  have hSC := S.inside.trans ball_subset_closedBall
  have hCube := isPLBall_closedBall nr
  obtain ⟨f,hf⟩ := exists_isNbhdFn hCube.isPLManifold.1 (isCompactPolyhedron_of_collapses_point hc) hSC
  have hfM : IsNbhdFn D.M (T.tube '' tubeDomain k D.q') f := by
    refine ⟨hf.1.mono D.M_sub, fun x hx => hf.2.1 x (D.M_sub hx), fun x hx => ?_⟩
    rw [hf.2.2 x (D.M_sub hx), ← S.trace]
    exact ⟨fun h => ⟨h,hx⟩, And.left⟩
  have hint : ∀ x ∈ S.carrier, IsPLInteriorPoint nr (Cube nr) x := by
    intro x hx
    refine ⟨Cube nr, subset_rfl, hCube, self_mem_nhdsWithin, ?_⟩
    rw [plBoundary_closedBall, mem_sphere_zero_iff_norm]
    exact (mem_ball_zero_iff.1 (S.inside hx)).ne
  have hball := collapsibleSublevelBall supportedC2Stmt hCube.isPLManifold ⟨x₀,h₀,hc⟩ hSC hint
    (hf.1.isPiecewiseAffineOn_of_isCompact_of_finiteDimensional (isCompact_closedBall _ _)) hf.2.1 hf.2.2
  let W := ball (0 : Fin nr → ℝ) 1 ∩ (fun x => (x, (0 : Fin (d-nr) → ℝ))) ⁻¹' D.Ξᶜ
  have hW : IsOpen W := isOpen_ball.inter (D.Ξ_cpt.isClosed.isOpen_compl.preimage (continuous_id.prodMk continuous_const))
  have hsmall := eventually_sublevel_subset (isCompact_closedBall (0 : Fin nr → ℝ) 1)
    hf.1.continuousOn hf.2.1 hW fun x hx he => by
      have h := (hf.2.2 x hx).1 he
      exact ⟨S.inside h, S.off x h⟩
  obtain ⟨ε, ⟨⟨hballε, hWε⟩, hp⟩, hε⟩ := (((hball.and hsmall).and (hP f hf hfM)).and self_mem_nhdsWithin).exists
  obtain ⟨g,hpl,hinj,himg,hle⟩ := hballε
  let N := {x ∈ Cube nr | f x ≤ ε}
  let e := PLEquiv.ofInjOn' hCube.isPLManifold.1 hpl.isPLOn hinj himg
  have he (z : Cube nr) : (e.toHomeomorph z : Fin nr → ℝ) = g z := PLEquiv.ofInjOn'_apply _ _ _ _ z
  refine ⟨⟨f,ε,hε,N,hCube.of_plEquiv e,fun _ h => (hWε h).1, fun _ h => (hWε h).2,
    rfl, ?_,hfM⟩,hp⟩
  intro x hx
  have hx' : x ∈ g '' Cube nr := by rw [himg]; exact hx
  obtain ⟨z,hz,rfl⟩ := hx'
  change g z ∈ plBoundary nr N ↔ f (g z) = ε
  rw [← he ⟨z,hz⟩, e.image_plBoundary hCube, plBoundary_closedBall, he, hle z hz]

/-- Choose a level using only the induced function on the slice. -/
theorem FixedSpine.exists_sublevel (T : ParametrizedTube D A) (S : FixedSpine T)
    (P : ((Fin nr → ℝ) → ℝ) → ℝ → Prop)
    (hP : ∀ f, IsNbhdFn D.M (T.tube '' tubeDomain k D.q') f → ∀ᶠ e in 𝓝[>] (0:ℝ), P f e) :
    ∃ N : FixedSublevel T, P N.fn N.level :=
  S.exists_sublevel_with T P fun f _ => hP f

end TopComb.MW.LinearFrame.LML
