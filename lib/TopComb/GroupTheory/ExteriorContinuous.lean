module

public import TopComb.GroupTheory.ExteriorPolynomial
public import TauCeti.RepresentationTheory.RepresentationRing.Continuous
public import TauCeti.RepresentationTheory.Semisimple
public import TauCeti.RepresentationTheory.Compact.Semisimple

/-!
# Exterior powers in the continuous representation ring

Continuity of the matrix coefficients passes to exterior powers by the
minor formula. Complete reducibility makes the character homomorphism on
the resulting representation ring injective for compact groups over the
real or complex numbers.
-/

@[expose] public section

noncomputable section

open TauCeti CategoryTheory Limits Module MonoidalCategory
open scoped Polynomial

namespace TopComb.ExteriorCharacters

section Continuous

variable {k G : Type*} [Field k] [TopologicalSpace k] [IsTopologicalRing k]
  [Monoid G] [TopologicalSpace G]

/-- Continuity can be checked on the coefficients in a fixed finite basis. -/
theorem continuous_of_entries {I : Type*} [Fintype I] [DecidableEq I] (V : FDRep k G)
    (b : Basis I k V.V)
    (h : ∀ i j, Continuous fun g => LinearMap.toMatrix b b (V.ρ g) i j) :
    FDRep.isContinuous k G V := by
  rw [FDRep.isContinuous_iff]
  intro f v
  have hc (j : I) : Continuous fun g => f (V.ρ g (b j)) := by
    have hh := continuous_finsetSum Finset.univ
      (fun i _ => (h i j).mul (continuous_const (y := f (b i))))
    apply hh.congr
    intro g
    simpa only [map_sum, map_smul, Pi.mul_apply, LinearMap.toMatrix_apply, smul_eq_mul] using
      congrArg f (b.sum_repr (V.ρ g (b j)))
  rw [← b.sum_repr v]
  simp only [map_sum, map_smul, smul_eq_mul]
  exact continuous_finsetSum _ fun j _ => continuous_const.mul (hc j)

/-- Exterior powers of continuous representations have continuous matrix coefficients. -/
theorem continuous_power (V : ContFDRep k G) (i : ℕ) :
    FDRep.isContinuous k G (power V.obj i) := by
  let b := Module.finBasis k V.obj.V
  apply continuous_of_entries _ (b.exteriorPower i)
  intro s t
  change Continuous (fun g =>
    LinearMap.toMatrix (b.exteriorPower i) (b.exteriorPower i)
      (Representation.exteriorPower V.obj.ρ i g) s t)
  simp only [Representation.exteriorPower_apply, Basis.toMatrix_exteriorPower_map]
  apply Continuous.matrix_det
  apply continuous_matrix
  intro a c
  simpa only [Basis.coord_apply, Matrix.of_apply, LinearMap.toMatrix_apply] using
    FDRep.isContinuous_iff.mp V.property
      (b.coord (Set.powersetCard.ofFinEmbEquiv.symm s c))
      (b (Set.powersetCard.ofFinEmbEquiv.symm t a))

/-- The continuous representation on the `i`th exterior power. -/
def contPower (V : ContFDRep k G) (i : ℕ) : ContFDRep k G :=
  ⟨power V.obj i, continuous_power V i⟩

/-- The character homomorphism of the continuous representation ring. -/
def character (k : Type*) (G : Type*) [Field k] [TopologicalSpace k] [IsTopologicalRing k]
    [Monoid G] [TopologicalSpace G] : contRepRing k G →+* (G → k) :=
  (repRingCharacter k G).comp (contRepRingToRepRing k G)

@[simp] theorem character_of (V : ContFDRep k G) :
    character k G (SplitK0.of V) = V.obj.character := by
  rw [character, RingHom.comp_apply, contRepRingToRepRing_of, repRingCharacter_of]

/-- The character of a categorical direct sum is the sum of the two characters. -/
theorem character_biprod (V W : ContFDRep k G) :
    (V ⊞ W).obj.character = V.obj.character + W.obj.character := by
  rw [← character_of, SplitK0.of_biprod, map_add, character_of, character_of]

/-- The signed exterior polynomial in the continuous representation ring. -/
def contPoly (V : ContFDRep k G) : (contRepRing k G)[X] :=
  signed (finrank k V.obj.V) fun i => SplitK0.of (contPower V i)

/-- The representation-ring Euler class `λ_{−1}`. -/
def contLambda (V : ContFDRep k G) : contRepRing k G := (contPoly V).eval 1

/-- The alternating sum of exterior powers, tom Dieck II (5.4). -/
theorem contLambda_eq (V : ContFDRep k G) :
    contLambda V = ∑ i ∈ Finset.range (finrank k V.obj.V + 1),
        (-1)^i * SplitK0.of (contPower V i) :=
  signed_one _ _

@[simp] theorem forget_contPoly (V : ContFDRep k G) :
    (contPoly V).map (contRepRingToRepRing k G) = poly V.obj := by
  simp only [contPoly, signed_map, contRepRingToRepRing_of]
  rfl

@[simp] theorem forget_contLambda (V : ContFDRep k G) :
    contRepRingToRepRing k G (contLambda V) = lambda V.obj := by
  rw [contLambda, ← Polynomial.eval₂_at_apply, Polynomial.eval₂_eq_eval_map, map_one,
    forget_contPoly, lambda]

/-- Character of the alternating sum. -/
theorem character_contLambda (V : ContFDRep k G) (g : G) :
    character k G (contLambda V) g = LinearMap.det (1 - V.obj.ρ g) := by
  rw [character, RingHom.comp_apply, forget_contLambda, character_lambda]

/-- This character is nonzero exactly when the element fixes no nonzero vector. -/
theorem character_contLambda_ne_zero (V : ContFDRep k G) (g : G) :
    character k G (contLambda V) g ≠ 0 ↔
      ∀ v : V.obj.V, V.obj.ρ g v = v → v = 0 := by
  rw [character, RingHom.comp_apply, forget_contLambda, character_lambda_ne_zero]

/-- Every virtual continuous representation is a difference. -/
theorem exists_difference (x : contRepRing k G) :
    ∃ V W : ContFDRep k G, x = SplitK0.of V - SplitK0.of W := by
  let T := 𝟙_ (ContFDRep k G)
  induction x using SplitK0.induction_on with
  | zero => exact ⟨T, T, (sub_self _).symm⟩
  | of V => exact ⟨V ⊞ T, T, by rw [SplitK0.of_biprod, add_sub_cancel_right]⟩
  | add _ _ h h' =>
    obtain ⟨V, W, rfl⟩ := h
    obtain ⟨X, Y, rfl⟩ := h'
    refine ⟨V ⊞ X, W ⊞ Y, ?_⟩
    rw [SplitK0.of_biprod, SplitK0.of_biprod]
    abel
  | neg _ h =>
    obtain ⟨V, W, rfl⟩ := h
    exact ⟨W, V, neg_sub _ _⟩

end Continuous

section Compact

variable {k G : Type*} [RCLike k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]

/-- Character detection for continuous representations of a compact group. -/
theorem iso_of_character {V W : ContFDRep k G} (h : V.obj.character = W.obj.character) :
    Nonempty (V ≅ W) := by
  have := Representation.isSemisimpleRepresentation_of_continuous V.obj.ρ
    (FDRep.isContinuous_iff.mp V.property)
  have := Representation.isSemisimpleRepresentation_of_continuous W.obj.ρ
    (FDRep.isContinuous_iff.mp W.property)
  obtain ⟨e⟩ :=
    Representation.nonempty_equiv_of_character_eq_of_isSemisimpleRepresentation V.obj.ρ W.obj.ρ h
  exact ⟨ObjectProperty.isoMk _ (e.toLinearEquiv.toFDRepIso
    (Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap))⟩

/-- Virtual continuous representations of compact groups are detected by characters. -/
theorem character_injective : Function.Injective (character k G) := by
  intro x y h
  apply sub_eq_zero.mp
  obtain ⟨V, W, hvw⟩ := exists_difference (x - y)
  have he : character k G (x - y) = 0 := by rw [map_sub, h, sub_self]
  rw [hvw, map_sub, character_of, character_of, sub_eq_zero] at he
  obtain ⟨e⟩ := iso_of_character he
  rw [hvw, SplitK0.of_congr e, sub_self]

theorem forget_injective : Function.Injective (contRepRingToRepRing k G) :=
  fun _ _ h => character_injective (congrArg (repRingCharacter k G) h)

end Compact

end TopComb.ExteriorCharacters
