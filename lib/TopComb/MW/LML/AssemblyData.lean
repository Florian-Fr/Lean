module

public import TopComb.MW.LinearFrame.SurgeryData
public import TauCeti.Topology.PL.Product

@[expose] public section

/-!
# Chart data for the relative local model

The tube is parametrized on the annulus supplied by the caller. A fixed-sheet chart
extends that parametrization over its entire box. An upper chart agrees with the
lower product on their common face and lies outside the open vertical cut.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric TauCeti Model

variable {d ni nr k : ℕ}

/-- The coordinates of the fixed-sheet box, in the order used by `SurgeryData.qPart`. -/
abbrev QPoint (k q β : ℕ) := (Fin (k + 1) → ℝ) × (Fin q → ℝ) × (Fin β → ℝ)

/-- The closed domain of the chart in the fixed sheet. -/
def qBox (k q β : ℕ) : Set (QPoint k q β) :=
  {p | ‖p.1‖ ≤ 2 ∧ ‖p.2.1‖ ≤ 2 ∧ ‖p.2.2‖ ≤ 1}

/-- Domain of the parametrized ribbon in the fixed sheet. -/
def tubeDomain (k q : ℕ) : Set ((Fin (k + 1) → ℝ) × (Fin q → ℝ)) :=
  CubeBd (k + 1) ×ˢ closedBall 0 2

/-- A tube around the end of the given annulus, with its parametrized ray and exact
intersection. Both sides of the terminal intersection contain the endpoint `1 - 2ε`. -/
structure ParametrizedTube (D : SurgeryData d ni nr k)
    (A : (Fin (k + 1) → ℝ) × ℝ → Fin nr → ℝ) where
  tube : (Fin (k + 1) → ℝ) × (Fin D.q' → ℝ) → Fin nr → ℝ
  ε : ℝ
  ε_pos : 0 < ε
  ε_le : ε ≤ 1 / 4
  pl : IsPiecewiseAffineOn tube (tubeDomain k D.q')
  inj : InjOn tube (tubeDomain k D.q')
  mapsTo : MapsTo tube (tubeDomain k D.q') (D.M ∩ ball 0 1)
  off : ∀ p ∈ tubeDomain k D.q', (tube p, (0 : Fin (d - nr) → ℝ)) ∉ D.Ξ
  ray : ∀ x : CubeBd (k + 1), ∀ t ∈ Icc (0 : ℝ) 2,
    tube ((x : Fin (k + 1) → ℝ), t • (fun _ => (1 : ℝ))) = A (x, 1 - ε * t)
  terminal : tube '' tubeDomain k D.q' ∩ A '' (CubeBd (k + 1) ×ˢ Icc 0 1) =
    A '' (CubeBd (k + 1) ×ˢ Icc (1 - 2 * ε) 1)

variable {D : SurgeryData d ni nr k} {A : (Fin (k + 1) → ℝ) × ℝ → Fin nr → ℝ}

/-- A fixed-sheet chart has prescribed values on the whole ribbon and meets the
slice manifold in exactly the image of the ribbon. -/
structure FixedChart (T : ParametrizedTube D A) where
  map : QPoint k D.q' D.β → Fin nr → ℝ
  pl : IsPiecewiseAffineOn map (qBox k D.q' D.β)
  inj : InjOn map (qBox k D.q' D.β)
  mapsTo : MapsTo map (qBox k D.q' D.β) (ball 0 1)
  off : ∀ p ∈ qBox k D.q' D.β, (map p, (0 : Fin (d - nr) → ℝ)) ∉ D.Ξ
  ribbon : ∀ p ∈ tubeDomain k D.q', map (p.1, p.2, 0) = T.tube p
  trace_eq : map '' qBox k D.q' D.β ∩ D.M = T.tube '' tubeDomain k D.q'

/-- The scaled vertical linear map and the interior of the cut. The closed upper
box avoids the cut, whereas every point strictly below the seam maps into it. -/
structure VerticalCut (D : SurgeryData d ni nr k) where
  ψ : ℝ × (Fin D.ca → ℝ) →ₗ[ℝ] Fin (d - nr) → ℝ
  ψ_inj : Function.Injective ψ
  cut : Set (Fin (d - nr) → ℝ)
  lower_mem : ∀ z ∈ modelSlab k D.q' D.ca D.β, ψ (SurgeryData.uPart z) ∈ D.U ∩ ball 0 1
  below_mem_cut : ∀ z ∈ modelSlab k D.q' D.ca D.β, z.s < 1 / 2 → ψ (SurgeryData.uPart z) ∈ cut
  window : ψ '' U1 D.ca ⊆ cut

/-- The product prescribed below the seam. -/
def lowerMap {T : ParametrizedTube D A} (Q : FixedChart T) (C : VerticalCut D)
    (z : D.ModelPt) : (Fin nr → ℝ) × (Fin (d - nr) → ℝ) :=
  (Q.map (SurgeryData.qPart z), C.ψ (SurgeryData.uPart z))

/-- The upper closed part of the model. Its intersection with `modelSlab` is the
whole face at `s = 1/2`. -/
def upperBox (D : SurgeryData d ni nr k) : Set D.ModelPt :=
  modelBox k D.q' D.ca D.β ∩ {z | 1 / 2 ≤ z.s}

/-- Parametrization of the upper ball pair extending the final face map. -/
structure UpperChart {T : ParametrizedTube D A} (Q : FixedChart T) (C : VerticalCut D) where
  map : D.ModelPt → (Fin nr → ℝ) × (Fin (d - nr) → ℝ)
  pl : IsPiecewiseAffineOn map (upperBox D)
  inj : InjOn map (upperBox D)
  mapsTo : MapsTo map (upperBox D) (ball 0 1)
  outside : ∀ z ∈ upperBox D, (map z).2 ∉ C.cut
  off : ∀ z ∈ upperBox D, map z ∉ D.others
  moving : ∀ z ∈ upperBox D, map z ∈ D.fi '' Cube ni ↔ z ∈ P0 k D.q' D.ca D.β
  seam : ∀ z ∈ modelBox k D.q' D.ca D.β, z.s = 1 / 2 → map z = lowerMap Q C z

end TopComb.MW.LinearFrame.LML
