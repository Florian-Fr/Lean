module

public import TopComb.Unknot.CubeForms
public import TopComb.Unknot.RelExtension
public import TopComb.MW.Main.Unknotting
public import TopComb.MW.R2.Basic

@[expose] public section

/-!
# Relative PL unknotting in the cube

`TopComb.HW.exists_relUnknot_cube`: two proper PL embeddings `φ, ψ : [-1,1]^p → [-1,1]^{p+c}`
(`p ≥ 1`, `c ≥ 3`) that agree on the boundary sphere differ by a PL self-homeomorphism `Φ` of the
cube that is the identity on its boundary sphere: `Φ ∘ φ = ψ`. This is Zeeman's unknotting of ball
pairs rel boundary, in the cube model of the globalization. It is the "ambient move" of the
nondegenerate cell step ([Sk06, §8]): the faces of the complex that contain a moved disk are
carried along by `Φ`, which keeps them embedded.

Proof: both pairs `([-1,1]^{p+c}, φ [-1,1]^p)`, `([-1,1]^{p+c}, ψ [-1,1]^p)` are proper ball pairs,
hence standard (`TopComb.MW.unknotBallStmt_all'`), and the PL homeomorphism `ψ ∘ φ⁻¹` between the
two disks, the identity on their common boundary, extends rel boundary
(`TopComb.exists_relHomeo_of_isStdBallPair`).

## References

* [Sk06] A. Skopenkov, arXiv:math/0604045, §8.
* E. C. Zeeman, *Seminar on combinatorial topology*, Ch. IV.
-/

noncomputable section

open Set Metric TauCeti

namespace TopComb.HW

/-- A proper PL embedding of a cube into a cube gives a proper ball pair, with the image of the
boundary sphere as the boundary of the disk. -/
theorem isProperBallPair_image_cube {p c : ℕ} {φ : (Fin p → ℝ) → Fin (p + c) → ℝ}
    (hφm : MapsTo φ (closedBall 0 1) (closedBall 0 1))
    (hφb : ∀ u ∈ closedBall (0 : Fin p → ℝ) 1,
      φ u ∈ sphere (0 : Fin (p + c) → ℝ) 1 ↔ u ∈ sphere (0 : Fin p → ℝ) 1)
    (hφ : IsPiecewiseAffineOn φ (closedBall 0 1)) (hinj : InjOn φ (closedBall 0 1)) :
    IsProperBallPair (p + c) p (closedBall 0 1) (φ '' closedBall 0 1) ∧
      plBoundary p (φ '' closedBall 0 1) = φ '' sphere 0 1 := by
  set Cp : Set (Fin p → ℝ) := closedBall 0 1 with hCp
  have hCpoly : IsCompactPolyhedron Cp := (isCell_closedBall p).isCompactPolyhedron
  set D := φ '' Cp with hD
  let eφ : PLEquiv Cp D := PLEquiv.ofInjOn' hCpoly hφ.isPLOn hinj rfl
  have heφ : ∀ x : Cp, (eφ.toHomeomorph x : Fin (p + c) → ℝ) = φ x := fun x =>
    PLEquiv.ofInjOn'_apply _ _ _ _ x
  have hbdD : plBoundary p D = φ '' sphere 0 1 := by
    rw [eφ.plBoundary_target (isPLBall_closedBall p), plBoundary_closedBall]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, (heφ x).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, sphere_subset_closedBall hx⟩, hx, (heφ ⟨x, sphere_subset_closedBall hx⟩).symm⟩
  refine ⟨⟨⟨isPLBall_closedBall _, (isPLBall_closedBall p).of_plEquiv eφ, hφm.image_subset⟩, ?_⟩,
    hbdD⟩
  rw [plBoundary_closedBall, hbdD]
  ext y
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hy⟩
    exact ⟨x, (hφb x hx).1 hy, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, sphere_subset_closedBall hx, rfl⟩, (hφb x (sphere_subset_closedBall hx)).2 hx⟩

/-- A PL inverse of a PL embedding of the cube, on its image. -/
theorem exists_plInverse_cube {p m : ℕ} {φ : (Fin p → ℝ) → Fin m → ℝ}
    (hφ : IsPiecewiseAffineOn φ (closedBall 0 1)) (hinj : InjOn φ (closedBall 0 1)) :
    ∃ φi : (Fin m → ℝ) → Fin p → ℝ, TauCeti.IsPLOn φi (φ '' closedBall 0 1) ∧
      (∀ y ∈ φ '' closedBall 0 1, φi y ∈ closedBall (0 : Fin p → ℝ) 1 ∧ φ (φi y) = y) ∧
      ∀ x ∈ closedBall (0 : Fin p → ℝ) 1, φi (φ x) = x := by
  set Cp : Set (Fin p → ℝ) := closedBall 0 1 with hCp
  have hCpoly : IsCompactPolyhedron Cp := (isCell_closedBall p).isCompactPolyhedron
  let eφ : PLEquiv Cp (φ '' Cp) := PLEquiv.ofInjOn' hCpoly hφ.isPLOn hinj rfl
  have heφ : ∀ x : Cp, (eφ.toHomeomorph x : Fin m → ℝ) = φ x := fun x =>
    PLEquiv.ofInjOn'_apply _ _ _ _ x
  obtain ⟨-, φi, -, hφi, -, hφie⟩ := eφ.exists_maps
  refine ⟨φi, hφi, fun y hy => ?_, fun x hx => ?_⟩
  · rw [hφie ⟨y, hy⟩]
    refine ⟨Subtype.coe_prop _, ?_⟩
    rw [← heφ]
    simp
  · have := hφie (eφ.toHomeomorph ⟨x, hx⟩)
    rw [heφ] at this
    rw [this]
    simp

/-- **Relative PL unknotting in the cube.** Two proper PL embeddings
`φ, ψ : [-1,1]^p → [-1,1]^{p+c}` (`p ≥ 1`, `c ≥ 3`) that agree on the boundary sphere differ by a
PL self-homeomorphism `Φ` of the cube (inverse `Φ'`) that is the identity on its boundary sphere. -/
theorem exists_relUnknot_cube {p c : ℕ} (hp : 0 < p) (hc : 3 ≤ c)
    {φ ψ : (Fin p → ℝ) → Fin (p + c) → ℝ} (hφ : MW.R2.IsProperMap φ) (hψ : MW.R2.IsProperMap ψ)
    (hφpl : IsPiecewiseAffineOn φ (closedBall 0 1)) (hψpl : IsPiecewiseAffineOn ψ (closedBall 0 1))
    (hφi : InjOn φ (closedBall 0 1)) (hψi : InjOn ψ (closedBall 0 1))
    (hb : EqOn φ ψ (sphere 0 1)) :
    ∃ Φ Φ' : (Fin (p + c) → ℝ) → Fin (p + c) → ℝ,
      IsPiecewiseAffineOn Φ (closedBall 0 1) ∧ IsPiecewiseAffineOn Φ' (closedBall 0 1) ∧
      MapsTo Φ (closedBall 0 1) (closedBall 0 1) ∧ MapsTo Φ' (closedBall 0 1) (closedBall 0 1) ∧
      LeftInvOn Φ' Φ (closedBall 0 1) ∧ LeftInvOn Φ Φ' (closedBall 0 1) ∧
      (∀ y ∈ sphere (0 : Fin (p + c) → ℝ) 1, Φ y = y) ∧
      ∀ x ∈ closedBall (0 : Fin p → ℝ) 1, Φ (φ x) = ψ x := by
  obtain ⟨hpairφ, hbdφ⟩ := isProperBallPair_image_cube hφ.2.1 hφ.2.2 hφpl hφi
  obtain ⟨hpairψ, -⟩ := isProperBallPair_image_cube hψ.2.1 hψ.2.2 hψpl hψi
  have hstdφ := MW.unknotBallStmt_all' p (p + c) (by omega) _ _ _ hpairφ
  have hstdψ := MW.unknotBallStmt_all' p (p + c) (by omega) _ _ _ hpairψ
  obtain ⟨φi, hφipl, hφiD, hφiφ⟩ := exists_plInverse_cube hφpl hφi
  obtain ⟨ψi, hψipl, hψiD, hψiψ⟩ := exists_plInverse_cube hψpl hψi
  obtain ⟨H, H', hH, hH', hHm, hH'm, hHl, hHr, hHfix, hHg⟩ :=
    exists_relHomeo_of_isStdBallPair hp (by omega) hstdφ hstdψ
      (g := fun y => ψ (φi y)) (g' := fun y => φ (ψi y))
      (hψpl.isPLOn.comp hφipl fun y hy => (hφiD y hy).1)
      (hφpl.isPLOn.comp hψipl fun y hy => (hψiD y hy).1)
      (fun y hy => ⟨φi y, (hφiD y hy).1, rfl⟩) (fun y hy => ⟨ψi y, (hψiD y hy).1, rfl⟩)
      (fun y hy => by
        obtain ⟨x, hx, rfl⟩ := hy
        simp only [hφiφ x hx, hψiψ x hx])
      (fun y hy => by
        obtain ⟨x, hx, rfl⟩ := hy
        simp only [hψiψ x hx, hφiφ x hx])
      (fun y hy => by
        rw [hbdφ] at hy
        obtain ⟨x, hx, rfl⟩ := hy
        show ψ (φi (φ x)) = φ x
        rw [hφiφ x (sphere_subset_closedBall hx), hb hx])
  refine ⟨H, H', hH.isPiecewiseAffineOn_of_isCompact (isCompact_closedBall _ _),
    hH'.isPiecewiseAffineOn_of_isCompact (isCompact_closedBall _ _), hHm, hH'm, hHl, hHr,
    fun y hy => hHfix y (by rw [plBoundary_closedBall]; exact hy), fun x hx => ?_⟩
  rw [hHg _ ⟨x, hx, rfl⟩]
  simp only [hφiφ x hx]

end TopComb.HW
