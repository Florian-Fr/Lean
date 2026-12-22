module

public import TopComb.Cech.TorusDimensionInteger
public import TopComb.Cech.TorusDimensionModel

/-!
# The compact rational formula for an abstract torus

A compact connected abelian Lie group can be put in circle coordinates.
The fixed dimensions in the original action are the dimensions on the
corresponding subgroups of the coordinate torus. In particular no choice of
a stationary point or of the dimension of its fixed space is required.
-/

@[expose] public section

noncomputable section

namespace TopComb.Cech.TorusDimension

open MulAction BorelFormula
open scoped Classical

variable {G : Type*} [CommGroup G] [TopologicalSpace G]
  {k n : ℕ} {X : Type*} [TopologicalSpace X] [MulAction G X]

/-- A codimension-one subtorus in the original coordinates. -/
abbrev kernel (e : G ≃ₜ* (Fin k → Circle)) (H : Subtorus k) : Subgroup G :=
  H.val.comap e.toMulEquiv.toMonoidHom

section Coordinates

variable (e : G ≃ₜ* (Fin k → Circle))

variable [MulAction (Fin k → Circle) X]
  (he : ∀ (t : Fin k → Circle) (x : X), t • x = e.symm t • x)
include he

omit [TopologicalSpace X] in
theorem coordinate_fixed (B : Subgroup (Fin k → Circle)) :
    fixedPoints B X = fixedPoints (B.comap e.toMulEquiv.toMonoidHom) X := by
  ext x
  constructor
  · intro h g
    have hc := h ⟨e g.val, g.property⟩
    change e g.val • x = x at hc
    rw [he] at hc
    rwa [e.symm_apply_apply] at hc
  intro h t
  change t.val • x = x
  rw [he]
  exact h ⟨e.symm t.val, show e (e.symm t.val) ∈ B by rw [e.apply_symm_apply]; exact t.property⟩

omit [TopologicalSpace X] in
theorem coordinate_stationary :
    fixedPoints (Fin k → Circle) X = fixedPoints G X := by
  ext x
  constructor
  · intro h g
    have hc := h (e g)
    rw [he] at hc
    rwa [e.symm_apply_apply] at hc
  intro h t
  rw [he]
  exact h (e.symm t)

omit [TopologicalSpace X] in
theorem coordinate_stabilizers
    (hfin : (Set.range fun x : X => stabilizer G x).Finite) :
    (Set.range fun x : X => stabilizer (Fin k → Circle) x).Finite := by
  apply (hfin.image fun A => A.comap e.symm.toMulEquiv.toMonoidHom).subset
  rintro _ ⟨x, rfl⟩
  refine ⟨_, ⟨x, rfl⟩, Subgroup.ext fun t => ?_⟩
  simp only [Subgroup.mem_comap, mem_stabilizer_iff, he]
  rfl

end Coordinates

variable [CompactSpace G] [ConnectedSpace G] [CompactSpace X] [T2Space X]
  [ContinuousSMul G X]

/-- The compact rational formula on a torus, including all connected
subgroups and the case of an empty stationary set. -/
theorem compact (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hfin : (Set.range fun x : X => stabilizer G x).Finite)
    (hS : IsRatCohomologySphere X n) :
    ∃ (k : ℕ) (e : G ≃ₜ* (Fin k → Circle)) (r : ℕ) (m : Subtorus k →₀ ℕ),
      ShiftedSphere (fixedPoints G X) r ∧
      (∀ H, ShiftedSphere (fixedPoints (kernel e H) X) (r + 2 * m H)) ∧
      (∀ H, dimension (fixedPoints G X) < dimension (fixedPoints (kernel e H) X) ↔
        ∃ J ∈ m.support, Ideal.span {(torusForms k).s H} = Ideal.span {(torusForms k).s J}) ∧
      (n : ℤ) - dimension (fixedPoints G X) =
        ∑ H ∈ m.support, (dimension (fixedPoints (kernel e H) X) - dimension (fixedPoints G X)) ∧
      ∀ A : Subgroup G, IsConnected (A : Set G) → ShiftedSphere (fixedPoints A X)
        (r + ∑ H ∈ m.support with A ≤ kernel e H, 2 * m H) := by
  obtain ⟨d, ⟨e⟩⟩ := exists_continuousMulEquiv_pi_circle hG
  let : MulAction (Fin d → Circle) X := MulAction.compHom X e.symm.toMulEquiv.toMonoidHom
  have : ContinuousSMul (Fin d → Circle) X :=
    MulAction.continuousSMul_compHom (M := G) (N := Fin d → Circle)
      (f := e.symm.toMulEquiv.toMonoidHom) e.symm.continuous
  have hX : TorusFinitistic d X := fun _ _ _ => finitistic_of_compactSpace
  have heq : ∀ (t : Fin d → Circle) (x : X), t • x = e.symm t • x := fun _ _ => rfl
  have hf := coordinate_stabilizers e heq hfin
  obtain ⟨r, m, h⟩ := exists_table hX hf hS
  refine ⟨d, e, r, m, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← coordinate_stationary e heq]
    exact h.stationary
  · intro H
    rw [kernel, ← coordinate_fixed e heq]
    exact h.piece H
  · intro H
    rw [kernel, ← coordinate_fixed e heq, ← coordinate_stationary e heq]
    exact h.ideal H
  · rw [← coordinate_stationary e heq, h.integer]
    exact Finset.sum_congr rfl fun H _ => by rw [kernel, ← coordinate_fixed e heq]
  intro A hn
  let φ := e.toMulEquiv.toMonoidHom
  have hc : IsConnected (A.map φ : Set (Fin d → Circle)) :=
    hn.image e e.continuous.continuousOn
  have hu := h.connected hX hf hS (A.map φ) hc
  have he : (A.map φ).comap φ = A := Subgroup.comap_map_eq_self_of_injective e.injective A
  rw [coordinate_fixed e heq, he] at hu
  simpa only [Subgroup.map_le_iff_le_comap, kernel] using hu

end TopComb.Cech.TorusDimension
