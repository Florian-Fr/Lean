module

public import TopComb.GCW.Lefschetz.RepresentationSphereClass

/-!
# Chapter IV, Section 2: units of the Burnside ring from representation spheres (finite groups)

T. tom Dieck, *Transformation Groups*, IV (2.10), pp. 242–243, for a finite group `G`.

* A real representation is `ρ : Representation ℝ G V` with `V` finite-dimensional, and
  `repFixedSpace ρ H = V^H`. The unit sphere `S(V)` is formed for an orthogonal representation.
* The class `[S(V)] ∈ A(G)` is `representationSphereClass ρ`, the element with the marks
  `φ_H([S(V)]) = χ(S(V)^H)`, which determine it. Its existence is proved from Dress' congruences for
  the image of the mark homomorphism, IV (5.7) for finite `G`.
* `representationUnit ρ` is `e(V) = 1 - [S(V)]`, defined for all real representations by its marks,
  and `representationUnits ρ` is the same element as a unit.
* The real representation ring `R(G; ℝ)` is `repRing ℝ G`, and `unitHom G` is `ν`.
-/

@[expose] public section

open TopComb TopComb.BurnsideRing TauCeti Module

namespace TomDieck

section

variable {G : Type*} [Group G] [Finite G] {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (ρ : Representation ℝ G V)

/-- **IV(2.10)**, the element `e(V)`: `φ_H(e(V)) = 1 - χ(S(V)^H) = (-1)^(dim V^H)` for an orthogonal
representation `V` of a finite group, where `e(V) = 1 - [S(V)]` and `[S(V)]` is the only element of
`A(G)` with the marks `χ(S(V)^H)`. -/
theorem display_IV_2_10_marks (hρ : ∀ g v, ‖ρ g v‖ = ‖v‖) :
    letI := unitSphereAction ρ hρ
    ∃ _ : ∀ H : Subgroup G, FiniteCWType (fixedSubMulAction H (Metric.sphere (0 : V) 1)),
      (∀ H : Subgroup G, mark H (representationSphereClass ρ) =
        eulerChar (fixedSubMulAction H (Metric.sphere (0 : V) 1))) ∧
      (∀ x : BurnsideRing G, (∀ H : Subgroup G, mark H x =
        eulerChar (fixedSubMulAction H (Metric.sphere (0 : V) 1))) →
          x = representationSphereClass ρ) ∧
      representationUnit ρ = 1 - representationSphereClass ρ ∧
      ∀ H : Subgroup G,
        mark H (representationUnit ρ) =
          1 - eulerChar (fixedSubMulAction H (Metric.sphere (0 : V) 1)) ∧
        mark H (representationUnit ρ) = (-1) ^ finrank ℝ (repFixedSpace ρ H) := by
  let _ := unitSphereAction ρ hρ
  have hfin := finiteCWType_fixed_unitSphere ρ hρ
  refine ⟨hfin, mark_representationSphereClass ρ hρ,
    fun x hx => ext_mark fun H => (hx H).trans (mark_representationSphereClass ρ hρ H).symm,
    representationUnit_eq_one_sub ρ, fun H => ⟨?_, mark_representationUnit ρ H⟩⟩
  rw [representationUnit_eq_one_sub, map_sub, map_one, mark_representationSphereClass ρ hρ]

end

/-- **IV(2.10)**, the comparison with complexes: if `X` is a finite `G`-complex with
`X^H ≃ S(V)^H` for all `H`, in particular if `X` is `G`-homotopy equivalent to `S(V)`, then `[S(V)]`
is the class of `X`, the sum of `(-1)ⁿ [G/H]` over the cells `G/H × Dⁿ` of `X`. -/
theorem display_IV_2_10_complex.{u} {G V : Type u} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] [Finite G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (ρ : Representation ℝ G V) (hρ : ∀ g v, ‖ρ g v‖ = ‖v‖)
    (X : FiniteGComplex G)
    (h : letI := unitSphereAction ρ hρ
      ∀ H : Subgroup G, Nonempty (ContinuousMap.HomotopyEquiv (fixedSubMulAction H X.space)
        (fixedSubMulAction H (Metric.sphere (0 : V) 1)))) :
    X.cellSum orbitClass = representationSphereClass ρ :=
  cellSum_eq_representationSphereClass ρ hρ X h

/-- **IV(2.10)**, the relations: `e(V ⊕ W) = e(V) e(W)` and `e(V)² = 1` for real representations
`V`, `W` of a finite group. -/
theorem display_IV_2_10_relations {G : Type*} [Group G] [Finite G] {V W : Type*} [AddCommGroup V]
    [Module ℝ V] [FiniteDimensional ℝ V] [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (ρ : Representation ℝ G V) (σ : Representation ℝ G W) :
    representationUnit (ρ.prod σ) = representationUnit ρ * representationUnit σ ∧
      representationUnit ρ ^ 2 = 1 :=
  ⟨representationUnit_prod ρ σ, representationUnit_sq ρ⟩

/-- **IV(2.10)** for finite `G`: there is exactly one homomorphism `ν : R(G; ℝ) → A(G)*`, from the
additive group of the real representation ring to the multiplicative group of units of `A(G)`, with
`ν([V]) = e(V)` for all real representations `V`. -/
theorem display_IV_2_10 (G : Type*) [Group G] [Finite G] :
    ∃! ν : Multiplicative (repRing ℝ G) →* (BurnsideRing G)ˣ, ∀ V : FDRep ℝ G,
      (ν (Multiplicative.ofAdd (SplitK0.of V)) : BurnsideRing G) = representationUnit V.ρ := by
  refine ⟨AddMonoidHom.toMultiplicativeLeft (unitHom G), fun V => ?_, fun ν hν => ?_⟩
  · exact congrArg (fun x => ((Additive.toMul x : (BurnsideRing G)ˣ) : BurnsideRing G))
      (unitHom_of V)
  · refine AddMonoidHom.toMultiplicativeLeft.symm.injective (SplitK0.hom_ext fun V => ?_)
    rw [Equiv.symm_apply_apply, unitHom_of]
    exact congrArg Additive.ofMul (Units.ext (hν V))

end TomDieck
