module

public import Mathlib.RepresentationTheory.FinGroupCharZero
public import TauCeti.Algebra.Category.FGModuleCat.Semisimple
public import TauCeti.CategoryTheory.Semisimple.Finite
public import TauCeti.CategoryTheory.Semisimple.Split
public import TauCeti.RepresentationTheory.RepresentationRing.Basic

/-!
# The category of complex representations of a finite group is semisimple

For a finite group `G` the category `FDRep ℂ G` is a finite semisimple category in the sense of
`TauCeti.IsFiniteSemisimpleCategory`, and it has finitely many isomorphism classes of simple
objects.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti

namespace TopComb.BurnsideRing

universe u

variable (G : Type u) [Group G] [Finite G]

/-- **Maschke's theorem** for a group in the lowest universe. -/
theorem isFiniteSemisimpleCategory_fdRep (H : Type) [Group H] [Finite H] :
    IsFiniteSemisimpleCategory (FDRep ℂ H) := by
  have : NeZero (Nat.card H : ℂ) := ⟨Nat.cast_ne_zero.2 Nat.card_pos.ne'⟩
  have : SplitMonoCategory (FDRep ℂ H) := ⟨fun {V W} f _ ↦
    ⟨⟨⟨Injective.factorThru (𝟙 _) f, Injective.comp_factorThru _ _⟩⟩⟩⟩
  exact IsFiniteSemisimpleCategory.of_faithful (forget₂ (FDRep ℂ H) (FGModuleCat ℂ))

/-- **Maschke's theorem.** -/
instance fdRepSemisimple : IsFiniteSemisimpleCategory (FDRep ℂ G) := by
  have : Small.{0} G := Countable.toSmall G
  have : Finite (Shrink.{0} G) := .of_equiv _ (equivShrink G)
  have := isFiniteSemisimpleCategory_fdRep (Shrink.{0} G)
  let m : G ≃* Shrink.{0} G := ((equivShrink G).symm.mulEquiv).symm
  let e : FDRep ℂ (Shrink.{0} G) ≌ FDRep ℂ G := Action.resEquiv _ m
  exact IsFiniteSemisimpleCategory.of_equivalence e

/-- The regular representation on the functions on `G`, as a representation on `ℂⁿ`, `n = |G|`. -/
def regularFDRep : FDRep ℂ G :=
  FDRep.of (V := Fin (Nat.card G) → ℂ)
    { toFun := fun g ↦ LinearMap.funLeft ℂ ℂ fun i ↦
        Finite.equivFin G (g⁻¹ * (Finite.equivFin G).symm i)
      map_one' := by
        ext f i
        simp
      map_mul' := fun g h ↦ by
        ext f i
        simp [mul_assoc] }

instance fdRepFiniteSimple : Finite (SimpleClasses (FDRep ℂ G)) := by
  refine finite_simpleClasses_of_forall_simple_exists_hom_ne_zero (ι := Unit)
    (fun _ ↦ regularFDRep G) fun S _ ↦ ⟨(), ?_⟩
  obtain ⟨v, hv⟩ : ∃ v : S.V, v ≠ 0 := by
    by_contra! h
    exact id_ne_zero S (Action.Hom.ext (FGModuleCat.hom_ext (LinearMap.ext fun v ↦ h v)))
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero ℂ hv
  let f : S.V →ₗ[ℂ] (Fin (Nat.card G) → ℂ) :=
    LinearMap.pi fun i ↦ φ.comp (S.ρ ((Finite.equivFin G).symm i)⁻¹)
  refine ⟨⟨FGModuleCat.ofHom f, fun g ↦ ?_⟩, fun h ↦ hφ ?_⟩
  · refine FGModuleCat.hom_ext (LinearMap.ext fun s ↦ funext fun i ↦ ?_)
    let x := (Finite.equivFin G).symm i
    change φ (S.ρ x⁻¹ (S.ρ g s)) =
      φ (S.ρ ((Finite.equivFin G).symm (Finite.equivFin G (g⁻¹ * x)))⁻¹ s)
    rw [Equiv.symm_apply_apply, mul_inv_rev, inv_inv, map_mul]
    rfl
  · have h1 := congrArg (fun m : S ⟶ regularFDRep G ↦ m.hom.hom.hom v (Finite.equivFin G 1)) h
    change φ (S.ρ ((Finite.equivFin G).symm (Finite.equivFin G 1))⁻¹ v) = 0 at h1
    rwa [Equiv.symm_apply_apply, inv_one, map_one] at h1

end TopComb.BurnsideRing
