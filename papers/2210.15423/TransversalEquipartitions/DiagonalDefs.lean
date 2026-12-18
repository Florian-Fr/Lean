module

public import TransversalEquipartitions.NonfreeHomotopy

/-!
# Homotopy predicates for the non-free part and the diagonal

The product and join predicates record the conclusions of Propositions 5.3 and 6.2.
On the diagonal the action of simultaneous negation is given by `diagCrdNeg`.
-/

@[expose] public section

noncomputable section

open Set TopComb TopComb.Dihedral

namespace TransversalEquipartitions

variable {N m e : ℕ}

/-- The Walsh coordinates of the product map on the diagonal in the swap-fixed target. -/
def diagRestriction (f : Pt N → Fin m → (Fin 2 → ZMod 2) → ℝ)
    (g : Pt N → Fin 2 → Fin e → ℝ) (x : Examples.Sphere N) : DiagCrd m e :=
  diagCrdProj m e (coordMap f g (nonFreeDiag x))

/-- Equivariant homotopy through nonzero maps to the swap-fixed target. -/
def DiagHomotopic (a b : Examples.Sphere N → DiagCrd m e) : Prop :=
  ∃ H : unitInterval × Examples.Sphere N → DiagCrd m e, Continuous H ∧
    (∀ x, H (0, x) = a x) ∧ (∀ x, H (1, x) = b x) ∧
    (∀ t x, H (t, -x) = diagCrdNeg m e (H (t, x))) ∧ ∀ t x, H (t, x) ≠ 0

variable (f₁ f₂ : Pt N → Fin m → (Fin 2 → ZMod 2) → ℝ)
  (g₁ g₂ : Pt N → Fin 2 → Fin e → ℝ)

/-- The homotopy in Proposition 5.3 for maps on the product. -/
def ProductHomotopic : Prop :=
  ∃ K : ℝ × Pt N → Crd m e, Continuous K ∧
    (∀ x, K (0, x) = coordMap f₁ g₁ x) ∧ (∀ x, K (1, x) = coordMap f₂ g₂ x) ∧
    (∀ t x i, K (t, Function.update x i (-x i)) = crdNeg m e i (K (t, x))) ∧
    (∀ t x, K (t, x ∘ Equiv.swap 0 1) = crdSwap m e (K (t, x))) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, NonFree x → K (t, x) ≠ 0

/-- The homotopy in Proposition 5.3 for maps on the non-free part of the product. -/
def ProductHomotopicOn : Prop :=
  ∃ K : ℝ × Pt N → Crd m e, ContinuousOn K (Icc 0 1 ×ˢ nonFreePart N) ∧
    (∀ x ∈ nonFreePart N, K (0, x) = coordMap f₁ g₁ x) ∧
    (∀ x ∈ nonFreePart N, K (1, x) = coordMap f₂ g₂ x) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ nonFreePart N, ∀ i,
      K (t, Function.update x i (-x i)) = crdNeg m e i (K (t, x))) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ nonFreePart N,
      K (t, x ∘ Equiv.swap 0 1) = crdSwap m e (K (t, x))) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ nonFreePart N, K (t, x) ≠ 0

/-- The homotopy in Proposition 6.2(b). -/
def JoinHomotopic : Prop :=
  ∃ H : ℝ × Amb N → Tgt m e, IsJoinHomotopy f₁ f₂ g₁ g₂ H

/-- The homotopy in Proposition 6.2(a). -/
def JoinHomotopicOn : Prop :=
  ∃ H : ℝ × Amb N → Tgt m e, ContinuousOn H (Icc 0 1 ×ˢ joinNonFreePart N) ∧
    (∀ z ∈ joinNonFreePart N, H (0, z) = joinMap f₁ g₁ z) ∧
    (∀ z ∈ joinNonFreePart N, H (1, z) = joinMap f₂ g₂ z) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ joinNonFreePart N, ∀ i,
      H (t, Function.update z i (-z i)) = tgtNeg m e i (H (t, z))) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ joinNonFreePart N,
      H (t, z ∘ Equiv.swap 0 1) = tgtSwap m e (H (t, z))) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ joinNonFreePart N, H (t, z) ≠ 0

end TransversalEquipartitions
