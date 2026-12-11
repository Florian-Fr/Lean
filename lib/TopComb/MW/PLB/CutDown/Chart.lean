module

public import TopComb.MW.Global.Ball.Stmt
public import TopComb.PLTop.PLKit.PLOps

@[expose] public section

/-!
# The cube chart of the cut-down ball (for `CutDownStmt`)

`exists_plHomeo_gauge'`: `exists_plHomeo_gauge` (Global/Ball/Stmt.lean) with the inverse chart
`[-1,1]^d → q + {γ ≤ 1}` PL as well (it is `q + φ ∘ S` for the PL ball map `φ` of
`RegNbhd.isPLBall_gauge`); `CutDownStmt` asks for both charts PL. The proof is that of
`exists_plHomeo_gauge`, with the continuity bullet replaced.
-/

noncomputable section

open Set Finset Filter Topology TopComb TopComb.RegNbhd

namespace TopComb.MW.L4.CutDown

/-- **A PL homeomorphism of a star body onto the cube, both ways PL** (`exists_plHomeo_gauge`,
with the inverse chart PL as well). For a homogeneous PL gauge `γ`, positive off `0`, the body
`q + {γ ≤ 1}` is PL homeomorphic to `[-1,1]^d`, interiors matching. -/
theorem exists_plHomeo_gauge' {d : ℕ} {γ : (Fin d → ℝ) → ℝ}
    (hγ : TauCeti.IsPiecewiseAffineOn γ univ) (hhom : ∀ (t : ℝ) x, 0 ≤ t → γ (t • x) = t * γ x)
    (hpos : ∀ x, x ≠ 0 → 0 < γ x) (q : Fin d → ℝ) :
    ∃ h h' : (Fin d → ℝ) → Fin d → ℝ,
      TauCeti.IsPiecewiseAffineOn h {y | γ (y - q) ≤ 1} ∧ TauCeti.IsPiecewiseAffineOn h' (Cube d) ∧
      MapsTo h {y | γ (y - q) ≤ 1} (Cube d) ∧ MapsTo h' (Cube d) {y | γ (y - q) ≤ 1} ∧
      (∀ y, γ (y - q) ≤ 1 → h' (h y) = y) ∧ (∀ u ∈ Cube d, h (h' u) = u) ∧
      ∀ y, γ (y - q) ≤ 1 → (‖h y‖ < 1 ↔ γ (y - q) < 1) := by
  obtain ⟨⟨φ, hφ, hinj, him, hint⟩, hint'⟩ := isPLBall_gauge hγ hhom hpos
  set B : Set (Fin d → ℝ) := {x | γ x ≤ 1}
  set S := scaleShift (1 / 2 : ℝ) (by norm_num) (fun _ : Fin d => (1 / 2 : ℝ))
  have hS : S '' Metric.closedBall 0 1 = unitCube d := image_closedBall_scaleShift d
  have hSint : S '' Metric.ball 0 1 = interior (unitCube d) := by
    rw [← hS, ← interior_closedBall (0 : Fin d → ℝ) one_ne_zero]
    exact S.toHomeomorph.image_interior _
  set φi := Function.invFunOn φ (unitCube d)
  have hφiB : ∀ x ∈ B, φi x ∈ unitCube d ∧ φ (φi x) = x := fun x hx => by
    rw [← him] at hx
    exact ⟨Function.invFunOn_mem hx, Function.invFunOn_eq hx⟩
  have hφiφ : ∀ u ∈ unitCube d, φi (φ u) = u := fun u hu =>
    hinj (Function.invFunOn_mem ⟨u, hu, rfl⟩) hu (Function.invFunOn_eq ⟨u, hu, rfl⟩)
  have hBc : IsCompact B := him ▸ (isCompact_unitCube d).image_of_continuousOn hφ.continuousOn
  have hφic : ContinuousOn φi B :=
    him ▸ continuousOn_of_leftInvOn_isCompact (isCompact_unitCube d) hφ.continuousOn hφiφ
  have hpoly : TauCeti.IsConvexPolyhedron (unitCube d) := by
    rw [unitCube, ← pi_univ_Icc]; exact TauCeti.isConvexPolyhedron_pi_Icc 0 1
  have hφiPL : TauCeti.IsPiecewiseAffineOn φi B := by
    refine TauCeti.IsPLOn.isPiecewiseAffineOn_of_isCompact
      (TauCeti.isPLOn_iff_forall_isPLWithinAt.2 fun a ha => ?_) hBc
    exact TauCeti.IsPLWithinAt.of_local_left_inverse hpoly
      (hφ.isPLOn.isPLWithinAt (hφiB a ha).1) (hφic a ha) ha
      (eventually_nhdsWithin_of_forall fun y hy => hφiB y hy)
      (eventually_nhdsWithin_of_forall fun z hz => hφiφ z hz)
  have hSsymm : ∀ v ∈ unitCube d, S.symm v ∈ Metric.closedBall 0 1 := fun v hv => by
    rw [← hS] at hv
    obtain ⟨w, hw, rfl⟩ := hv
    rwa [S.symm_apply_apply]
  have hβB : ∀ y, γ (y - q) ≤ 1 → y - q ∈ B := fun y hy => hy
  refine ⟨fun y => S.symm (φi (y - q)), fun u => q + φ (S u), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- PL
    have ht : TauCeti.IsPiecewiseAffineOn (fun y : Fin d → ℝ => y - q) {y | γ (y - q) ≤ 1} :=
      (isPiecewiseAffineOn_affineMap (AffineMap.id ℝ (Fin d → ℝ) -
        AffineMap.const ℝ (Fin d → ℝ) q) _).congr fun y _ => by simp
    exact (TauCeti.isPiecewiseAffineOn_continuousAffineMap S.symm.toContinuousAffineMap
      univ).comp (hφiPL.comp ht hβB) (mapsTo_univ _ _)
  · exact (TauCeti.isPiecewiseAffineOn_vconst q _).vadd
      (hφ.comp (TauCeti.isPiecewiseAffineOn_continuousAffineMap S.toContinuousAffineMap _)
        fun u hu => hS ▸ mem_image_of_mem S hu)
  · exact fun y hy => hSsymm _ (hφiB _ (hβB y hy)).1
  · intro u hu
    have : φ (S u) ∈ B := him ▸ mem_image_of_mem φ (hS ▸ mem_image_of_mem S hu)
    show γ (q + φ (S u) - q) ≤ 1
    rw [add_sub_cancel_left]
    exact this
  · intro y hy
    simp only [S.apply_symm_apply, (hφiB _ (hβB y hy)).2, add_sub_cancel]
  · intro u hu
    simp only [add_sub_cancel_left, hφiφ _ (hS ▸ mem_image_of_mem S hu), S.symm_apply_apply]
  · intro y hy
    have h1 : ‖S.symm (φi (y - q))‖ < 1 ↔ φi (y - q) ∈ interior (unitCube d) := by
      rw [← hSint, ← mem_ball_zero_iff, ← S.injective.mem_set_image, S.apply_symm_apply]
    rw [h1]
    constructor
    · intro hm
      have : φ (φi (y - q)) ∈ interior B := hint ▸ mem_image_of_mem φ hm
      rw [(hφiB _ (hβB y hy)).2, hint'] at this
      exact this
    · intro hlt
      have : y - q ∈ φ '' interior (unitCube d) := by rw [hint, hint']; exact hlt
      obtain ⟨v, hv, hφv⟩ := this
      rw [← hφv, hφiφ v (interior_subset hv)]
      exact hv


end TopComb.MW.L4.CutDown
