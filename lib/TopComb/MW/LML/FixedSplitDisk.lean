module

public import TopComb.MW.LML.FixedSplitTube

@[expose] public section

/-!
# The marked meridians inside the two fixed-sheet halves

A separating face that misses the moving slice misses the entire wide ribbon.
Each of its two endpoint disks stays on the strict side containing its center.
It is consequently a proper disk of that half with the original parametrization.
-/

noncomputable section
open Set Metric Topology TauCeti

namespace TopComb.MW.LinearFrame.LML

variable {d ni nr k : ℕ} {D : SurgeryData d ni nr k}
  {A : (Fin (k+1) → ℝ) × ℝ → Fin nr → ℝ} {T : ParametrizedTube D A}

theorem CollaredTube.wide_zero (C : CollaredTube T)
    (hend : ∀ x ∈ CubeBd (k+1), A (x,1) = D.u x) (θ : CubeBd (k+1)) :
    C.wide (θ.val,0) = D.u θ := by
  rw [C.extendsTube (show (θ.val,0) ∈ tubeDomain k D.q' from
    ⟨θ.2,mem_closedBall_self (by norm_num)⟩)]
  simpa [hend _ θ.2] using T.ray θ 0 ⟨le_rfl,by norm_num⟩

/-- The entire wide disk stays on the strict side of a cut disjoint from the slice. -/
theorem CollaredTube.meridian_strictSide (C : CollaredTube T) (θ : CubeBd (k+1))
    (ℓ : (Fin nr → ℝ) →L[ℝ] ℝ) (t : ℝ)
    (hface : Disjoint (C.ballSet ∩ {z | ℓ z = t}) D.M)
    (hcenter : t < ℓ (C.wide (θ.val,0))) :
    ∀ y ∈ closedBall (0 : Fin D.q' → ℝ) C.radius, t < ℓ (C.wide (θ.val,y)) := by
  let X := closedBall (0 : Fin D.q' → ℝ) C.radius
  let f (y : Fin D.q' → ℝ) := ℓ (C.wide (θ.val,y))
  have hm : MapsTo (fun y : Fin D.q' → ℝ => (θ.val,y)) X (ribbonDomain k D.q' C.radius) :=
    fun _ hy => ⟨θ.2,hy⟩
  have hcont : ContinuousOn f X := ℓ.continuous.comp_continuousOn
    (C.proper.pl.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn hm)
  have avoid (y : Fin D.q' → ℝ) (hy : y ∈ X) : f y ≠ t := by
    have hyM : C.wide (θ.val,y) ∈ C.ballSet ∩ D.M := C.trace ▸ mem_image_of_mem _ (hm hy)
    exact fun e => disjoint_left.1 hface ⟨hyM.1,e⟩ hyM.2
  have hzero : (0 : Fin D.q' → ℝ) ∈ X := mem_closedBall_self (by linarith [C.two_lt])
  intro y hy
  by_contra! hle
  obtain ⟨z,hz,he⟩ := (convex_closedBall (0 : Fin D.q' → ℝ) C.radius).isPreconnected.intermediate_value
    hy hzero hcont (show t ∈ Icc (f y) (f 0) from ⟨hle,hcenter.le⟩)
  exact avoid z hz he

/-- Restricting an ambient ball to a closed half-space preserves its boundary at
every point of the open half-space. -/
theorem boundary_at_strictSide {n : ℕ} {B : Set (Fin n → ℝ)} (hB : IsPLBallE n B)
    (ℓ : (Fin n → ℝ) →L[ℝ] ℝ) {t : ℝ} (hH : IsPLBallE n (B ∩ {z | t ≤ ℓ z}))
    {x : Fin n → ℝ} (hx : t < ℓ x) :
    x ∈ plBoundary n (B ∩ {z | t ≤ ℓ z}) ↔ x ∈ plBoundary n B := by
  have hbc := hB.isCompactPolyhedron'.isClosed
  have hhc := hH.isCompactPolyhedron'.isClosed
  rw [plBoundary_eq_frontier_of_finrank (by simp) hH hhc,plBoundary_eq_frontier_of_finrank (by simp) hB hbc,
    hhc.frontier_eq,hbc.frontier_eq,interior_inter]
  have hsub : ℓ ⁻¹' Ioi t ⊆ {z | t ≤ ℓ z} := fun _ hz => le_of_lt hz
  have hi : x ∈ interior {z | t ≤ ℓ z} :=
    interior_maximal hsub (isOpen_Ioi.preimage ℓ.continuous) hx
  change ((x ∈ B ∧ t ≤ ℓ x) ∧ ¬ (x ∈ interior B ∧ x ∈ interior {z | t ≤ ℓ z})) ↔ _
  simp only [hx.le,hi,and_true]
  rfl

/-- A complete meridian is a parametrized proper disk in the cut half that contains it. -/
theorem CollaredTube.exists_proper_halfMeridian (C : CollaredTube T) (θ : CubeBd (k+1))
    (ℓ : (Fin nr → ℝ) →L[ℝ] ℝ) {t : ℝ}
    (hH : IsPLBallE nr (C.ballSet ∩ {z | t ≤ ℓ z}))
    (hface : Disjoint (C.ballSet ∩ {z | ℓ z = t}) D.M)
    (hcenter : t < ℓ (C.wide (θ.val,0))) :
    ∃ (M : Set (Fin nr → ℝ)) (e : PLEquiv (Cube D.q') M),
      IsProperBallPair nr D.q' (C.ballSet ∩ {z | t ≤ ℓ z}) M ∧
      (∀ z ∈ M, t < ℓ z) ∧ ∀ y : Cube D.q', (e.toHomeomorph y : Fin nr → ℝ) =
        C.wide (θ.val,C.radius • y.val) := by
  let r := C.radius
  have hr : 0 < r := by change 0 < C.radius; linarith [C.two_lt]
  let s := (ContinuousAffineMap.const ℝ (Fin D.q' → ℝ) θ.val).prod
    (r • ContinuousAffineMap.id ℝ (Fin D.q' → ℝ))
  have hnorm (y : Fin D.q' → ℝ) : ‖(s y).2‖ = r * ‖y‖ := by
    change ‖r • y‖ = _
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr]
  have hs : MapsTo s (Cube D.q') (ribbonDomain k D.q' r) := by
    refine fun y hy => ⟨θ.2,mem_closedBall_zero_iff.2 ?_⟩
    rw [hnorm]
    simpa using mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hy) hr.le
  let f := C.wide ∘ s
  have hi : InjOn f (Cube D.q') := by
    intro x hx y hy h
    exact smul_right_injective (Fin D.q' → ℝ) hr.ne' (congrArg Prod.snd (C.proper.inj (hs hx) (hs hy) h))
  let M := f '' Cube D.q'
  let e : PLEquiv (Cube D.q') M := PLEquiv.ofInjOn' (isCell_closedBall _).isCompactPolyhedron
    (C.proper.pl.isPLOn.comp (isPLOn_continuousAffineMap s _) hs) hi rfl
  have he (y : Cube D.q') : (e.toHomeomorph y : Fin nr → ℝ) = f y := PLEquiv.ofInjOn'_apply _ _ _ _ y
  have strict (y : Fin D.q' → ℝ) (hy : y ∈ Cube D.q') : t < ℓ (f y) :=
    C.meridian_strictSide θ ℓ t hface hcenter _ (hs hy).2
  have hb (y : Cube D.q') : (e.toHomeomorph y : Fin nr → ℝ) ∈ plBoundary nr (C.ballSet ∩ {z | t ≤ ℓ z}) ↔
      y.val ∈ CubeBd D.q' := by
    rw [he,boundary_at_strictSide C.isBall ℓ hH (strict _ y.2)]
    change C.wide (s y) ∈ plBoundary nr C.ballSet ↔ y.val ∈ sphere 0 1
    rw [C.proper.boundary _ (hs y.2),hnorm,mem_sphere_zero_iff_norm]
    change r * ‖y.val‖ = r ↔ _
    constructor <;> intro h <;> nlinarith
  refine ⟨M,e,⟨⟨hH,(isPLBall_closedBall _).of_plEquiv e,?_⟩,?_⟩,?_,he⟩
  · rintro _ ⟨y,hy,rfl⟩
    exact ⟨C.proper.mapsTo (hs hy),(strict y hy).le⟩
  · rw [e.plBoundary_target (isPLBall_closedBall _),plBoundary_closedBall]
    ext z
    constructor
    · rintro ⟨hz,hzb⟩
      let y := e.toHomeomorph.symm ⟨z,hz⟩
      have ey : (e.toHomeomorph y : Fin nr → ℝ) = z := congrArg Subtype.val (e.toHomeomorph.apply_symm_apply _)
      exact ⟨y,(hb y).1 (ey ▸ hzb),ey.symm⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨(e.toHomeomorph y).2,(hb y).2 hy⟩
  · rintro _ ⟨y,hy,rfl⟩
    exact strict y hy

end TopComb.MW.LinearFrame.LML
