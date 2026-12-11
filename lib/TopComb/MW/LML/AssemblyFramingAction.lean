module

public import TopComb.MW.LML.AssemblyFraming
public import TopComb.MW.LML.MovingFraming

@[expose] public section

/-!
# Stabilization on the actual rim of the moving disk

The lower ribbon is parametrized at radius two. The disk trivialization uses a unit
fiber combining the horizontal and vertical directions. Normalizing the radii and
adjoining the identity on the vertical block gives the change of framing seen by
the disk transition, including any motion of the base off the zero section.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric TauCeti Model SwapModel

local notation "V" => fun n : ℕ => Fin n → ℝ

variable {k q ca : ℕ}

/-- Split off the unchanged vertical directions of the moving disk. -/
def rimVerticalSplit (q ca : ℕ) : V (q+ca) ≃ₗᵢ[ℝ] V ca × V q where
  toFun := fun z => (split z).swap
  invFun := fun j => Fin.append j.2 j.1
  left_inv z := injective_split (by rw [split_append]; rfl)
  right_inv j := by rcases j with ⟨a,v⟩; simp [split_append]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' z := (max_comm _ _).trans (norm_split_eq z)

/-- Adjoin the identity on the vertical variables of the moving sheet. -/
def RibbonChange.verticalStabilize (b : RibbonChange k q) (ca : ℕ) : RibbonChange k (q+ca) :=
  let s := rimVerticalSplit q ca
  b.stabilize s.toEquiv s.norm_map
    (isPiecewiseAffineOn_continuousAffineMap s.toContinuousLinearMap.toContinuousAffineMap univ)
    (isPiecewiseAffineOn_continuousAffineMap s.symm.toContinuousLinearMap.toContinuousAffineMap univ)

/-- Scale only the disk factor of the ribbon. -/
def rimDilationLinear (k n : ℕ) (t : ℝ) : V (k+1) × V n →ₗ[ℝ] V (k+1) × V n :=
  (LinearMap.fst ℝ _ _).prod (t • LinearMap.snd ℝ _ _)

private theorem half_double {n : ℕ} (z : V n) : (1/2 : ℝ) • (2 : ℝ) • z = z := by
  rw [smul_smul]; norm_num

private theorem double_half {n : ℕ} (z : V n) : (2 : ℝ) • (1/2 : ℝ) • z = z := by
  rw [smul_smul]; norm_num

/-- Passage between the unit rim of the disk trivialization and the template ribbon. -/
def rimDilation (k n : ℕ) : PLEquiv (diskRim k n) (tubeDomain k n) :=
  PLEquiv.ofInverse (rimDilationLinear k n 2) (rimDilationLinear k n (1/2))
    (isPLOn_continuousAffineMap (rimDilationLinear k n 2).toContinuousLinearMap.toContinuousAffineMap _)
    (isPLOn_continuousAffineMap (rimDilationLinear k n (1/2)).toContinuousLinearMap.toContinuousAffineMap _)
    (by
      intro p hp
      refine ⟨hp.1, mem_closedBall_zero_iff.2 ?_⟩
      change ‖(2 : ℝ) • p.2‖ ≤ 2
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos two_pos]
      linarith [mem_closedBall_zero_iff.1 hp.2])
    (by
      intro p hp
      refine ⟨hp.1, mem_closedBall_zero_iff.2 ?_⟩
      change ‖(1/2 : ℝ) • p.2‖ ≤ 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : 0 < (1/2 : ℝ))]
      linarith [mem_closedBall_zero_iff.1 hp.2])
    (by intro x _; exact Prod.ext rfl (half_double x.2))
    (by intro x _; exact Prod.ext rfl (double_half x.2))

private theorem poly_tube (k n : ℕ) : IsCompactPolyhedron (tubeDomain k n) :=
  UKCollar.isCompactPolyhedron_prod (TopComb.MW.L4.isCompactPolyhedron_sphere _)
    (isCell_closedBall_zero 2).isCompactPolyhedron

/-- The PL automorphism of the radius-two ribbon determined by its forward change. -/
def RibbonChange.toEquiv {n : ℕ} (b : RibbonChange k n) :
    PLEquiv (tubeDomain k n) (tubeDomain k n) :=
  PLEquiv.ofInjOn' (by exact poly_tube _ _) b.pl.isPLOn b.bij.injOn b.bij.image_eq

theorem RibbonChange.toEquiv_apply {n : ℕ} (b : RibbonChange k n) (z : tubeDomain k n) :
    (b.toEquiv.toHomeomorph z : V (k+1) × V n) = b.map z :=
  PLEquiv.ofInjOn'_apply _ _ _ _ _

/-- The very same framing change acting on the unit rim of the moving disk. -/
def RibbonChange.onDiskRim (b : RibbonChange k q) (ca : ℕ) :
    PLEquiv (diskRim k (q+ca)) (diskRim k (q+ca)) :=
  let d := rimDilation k (q+ca)
  (d.trans (b.verticalStabilize ca).toEquiv).trans d.symm

/-- The horizontal component is the framing change itself and the vertical component is fixed. -/
theorem RibbonChange.onDiskRim_coords (b : RibbonChange k q) (p : diskRim k (q+ca)) :
    let v := split (q := q) (ca := ca) ((2 : ℝ) • p.val.2)
    let y := b.map (p.val.1, v.1)
    let p' := (b.onDiskRim ca).toHomeomorph p
    p'.val.1 = y.1 ∧ split ((2 : ℝ) • p'.val.2) = (y.2, v.2) := by
  let d := rimDilation k (q+ca)
  let t := (b.verticalStabilize ca).toEquiv.toHomeomorph (d.toHomeomorph p)
  have he : (t : V (k+1) × V (q+ca)) = (b.verticalStabilize ca).map (p.val.1, (2 : ℝ) • p.val.2) :=
    (b.verticalStabilize ca).toEquiv_apply _
  change t.val.1 = _ ∧ split ((2 : ℝ) • (1/2 : ℝ) • t.val.2) = _
  rw [double_half, he]
  change _ = _ ∧ split (Fin.append _ _) = _
  exact ⟨rfl, split_append _ _⟩

variable {d ni nr : ℕ} {D : SurgeryData d ni nr k}
  {A : V (k+1) × ℝ → V nr} {T : ParametrizedTube D A}

/-- Installing the tube change in either lower chart changes the prescribed normalized
rim parametrization by exactly its stabilization through the vertical coordinates. -/
theorem seamRibbonEquiv_reparametrize (Q : FixedChart T) (C : VerticalCut D)
    (b : RibbonChange k D.q') (hb : b.FixesRay) (Q' : FixedChart (T.reparametrize b hb))
    (p : diskRim k (D.q'+D.ca)) :
    ((seamRibbonEquiv Q' C).toHomeomorph p : V nr × V (d-nr)) =
      (seamRibbonEquiv Q C).toHomeomorph ((b.onDiskRim D.ca).toHomeomorph p) := by
  let p' := (b.onDiskRim D.ca).toHomeomorph p
  let v := split (q := D.q') (ca := D.ca) ((2 : ℝ) • p.val.2)
  let w := split (q := D.q') (ca := D.ca) ((2 : ℝ) • p'.val.2)
  obtain ⟨hx, hw⟩ := b.onDiskRim_coords p
  change p'.val.1 = (b.map (p.val.1, v.1)).1 at hx
  change w = ((b.map (p.val.1, v.1)).2, v.2) at hw
  have hw₁ := congrArg Prod.fst hw
  have hw₂ := congrArg Prod.snd hw
  have h : (p.val.1, v.1) ∈ tubeDomain k D.q' := by
    refine ⟨p.2.1, mem_closedBall_zero_iff.2 ?_⟩
    have hs : max ‖v.1‖ ‖v.2‖ = 2 * ‖p.val.2‖ := by
      rw [norm_split_eq, norm_smul, Real.norm_eq_abs, abs_of_pos two_pos]
    calc
      ‖v.1‖ ≤ max ‖v.1‖ ‖v.2‖ := le_max_left _ _
      _ ≤ 2 := by linarith [mem_closedBall_zero_iff.1 p.2.2]
  have h' : (p'.val.1, w.1) ∈ tubeDomain k D.q' := by
    rw [hx, hw₁, Prod.eta]
    exact b.bij.mapsTo h
  rw [seamRibbonEquiv_apply, seamRibbonEquiv_apply]
  change (Q'.map (p.val.1, v.1, 0), C.ψ (1/2,v.2)) = (Q.map (p'.val.1, w.1, 0), C.ψ (1/2,w.2))
  rw [Q'.ribbon _ h, Q.ribbon _ h', hx, hw₁, hw₂]
  rfl

end TopComb.MW.LinearFrame.LML
