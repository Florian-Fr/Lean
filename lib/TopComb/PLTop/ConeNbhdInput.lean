module

public import TopComb.PLTop.PLVocab
public import TopComb.PLTop.GenericCone

@[expose] public section

/-!
# C3(b) for cone disks

The disk of each step of the proof of Thm 6.1 is the cone from a generic apex over a closed
polygonal curve (`PLTop/Disk.lean`, `PLTop/DisjDisk.lean`). `RegNbhdConeStatement d` is C3(b), the
existence of regular neighbourhoods [RS72, Ch. 3], for such disks (`IsConeDisk D`), in sublevel
form: a PL function `h` on `ℝ^d` whose sublevel set `{h ≤ 0}` is a PL `d`-ball around the disk,
and whose pull-backs along finitely many given PL maps on cubes are PL balls. It is proved:
`exists_regNbhd_of_isConeDisk` (`RegNbhd/Input.lean`).

`IsConeDisk D`: `D` is the cone from `a` over the image of a PL curve `ℓ : [0,1] → ℝ^d`, with `a`
on no line through two points of the curve. Neither closedness nor injectivity of `ℓ` is needed.
-/

noncomputable section

open Set

namespace TopComb

/-- `D` is the cone from `a` over a PL curve `ℓ([0,1])`, with `a` on no line through two points
of the curve (the genericity of `PLTop/Disk.lean`, `ConeDisk.curve_radius`). -/
def IsConeDisk {d : ℕ} (D : Set (Fin d → ℝ)) : Prop :=
  ∃ (a : Fin d → ℝ) (ℓ : ℝ → Fin d → ℝ), TauCeti.IsPiecewiseAffineOn ℓ (Icc 0 1) ∧
    (∀ z ∈ ℓ '' Icc 0 1, ∀ z' ∈ ℓ '' Icc 0 1, ∀ r : ℝ, a ≠ AffineMap.lineMap z' z r) ∧
    D = coneOver a (ℓ '' Icc 0 1)

/-- **C3(b) for cone disks** (regular neighbourhoods, [RS72, Ch. 3]). Let `D` be a cone disk inside
an open set `O`, and let `g i` be finitely many PL maps on cubes `I^{m i}`, each meeting `D` in a
point or a PL arc in the interior of its cube. Then there is a PL function `h` on `ℝ^d` such that
`{h ≤ 0}` is a PL `d`-ball inside `O` with interior `{h < 0} ⊇ D`, and each
`{u ∈ I^{m i} | h (g i u) ≤ 0}` is a PL `m i`-ball in the interior of the cube, with interior
`{u ∈ I^{m i} | h (g i u) < 0}`. Proved: `exists_regNbhd_of_isConeDisk`. -/
def RegNbhdConeStatement (d : ℕ) : Prop :=
  ∀ (D O : Set (Fin d → ℝ)), IsConeDisk D → IsOpen O → D ⊆ O →
  ∀ (ι : Type) [Finite ι] (m : ι → ℕ) (g : ∀ i, (Fin (m i) → ℝ) → Fin d → ℝ),
    (∀ i, TauCeti.IsPiecewiseAffineOn (g i) (unitCube (m i))) →
    (∀ i, ∃ j ≤ 1, IsPLBallIn j (g i ⁻¹' D ∩ unitCube (m i))) →
    (∀ i, g i ⁻¹' D ∩ unitCube (m i) ⊆ interior (unitCube (m i))) →
  ∃ h : (Fin d → ℝ) → ℝ, TauCeti.IsPiecewiseAffineOn h univ ∧
    IsPLBall d {z | h z ≤ 0} ∧ {z | h z ≤ 0} ⊆ O ∧ D ⊆ {z | h z < 0} ∧
    interior {z | h z ≤ 0} = {z | h z < 0} ∧
    ∀ i, IsPLBall (m i) {u | u ∈ unitCube (m i) ∧ h (g i u) ≤ 0} ∧
      {u | u ∈ unitCube (m i) ∧ h (g i u) ≤ 0} ⊆ interior (unitCube (m i)) ∧
      interior {u | u ∈ unitCube (m i) ∧ h (g i u) ≤ 0} =
        {u | u ∈ unitCube (m i) ∧ h (g i u) < 0}

@[deprecated (since := "2026-12-13")] alias RegNbhdConeInput := RegNbhdConeStatement

end TopComb
