module

public import TopComb.TransformationGroups.BundleGrothendieckGroup.CircleCharacters
public import TopComb.TransformationGroups.BundleGrothendieckGroup.FreeAction
public import Mathlib.Analysis.Complex.Basic

/-!
# Chapter I, Section 9: the group `K_G(X)` of free and of trivial `G`-spaces

Exercise 1 of (9.10) of Chapter I of T. tom Dieck, *Transformation Groups*
(p. 71). `K_G(X)` is `EquivariantVectorBundle.KGroup ℂ G X`, the Grothendieck group of the monoid of
the isomorphism classes of complex `G`-vector bundles over `X` with the Whitney sum, and `K(X/G)` is
`TopVectorBundle.KGroup ℂ (X/G)`. The representation ring is `R(G) = K_G(point)`. The first part, on
free `G`-spaces, holds for arbitrary spaces. In the second part, on trivial `G`-spaces, `G` is a
compact group; the homomorphism `R(G) ⊗ K(X) → K_G(X)` is always injective, and it is an isomorphism
if `X` is compact. The last theorem shows that a condition of this kind on `X` is needed for bundles
of arbitrary type.
-/

public section

open MulAction TopComb TopComb.EquivariantVectorBundle Algebra

open scoped TensorProduct

namespace TomDieck

universe u u₁ v t

variable {G : Type t} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {X : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  {Y : Type u₁} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]

/-- **Exercise I.(9.10) 1, free `G`-spaces** (p. 71). For a locally trivial free `G`-space `X`,
`[E] ↦ [E/G]` is an isomorphism `K_G(X) ≅ K(X/G)`. Its inverse sends `[D]` to `[q*D]`, where
`q : X → X/G` is the orbit map. -/
theorem exercise_I_9_10_1_free
    (h : HasEquivariantCharts G (Quotient.mk _ : X → orbitRel.Quotient G X)) :
    ∃ Φ : EquivariantVectorBundle.KGroup.{u, v, 0, t} ℂ G X ≃+
        TopVectorBundle.KGroup.{u, v, 0} ℂ (orbitRel.Quotient G X),
      (∀ E : EquivariantVectorBundle.{u, v, 0, t} ℂ G X,
        Φ (GrothendieckAddGroup.of E.cls) = GrothendieckAddGroup.of (E.orbitBundle h).cls) ∧
      ∀ D : TopVectorBundle.{u, v, 0} ℂ (orbitRel.Quotient G X),
        Φ.symm (GrothendieckAddGroup.of D.cls) = GrothendieckAddGroup.of
          (D.invariantPullback (G := G) ⟨Quotient.mk _, h.continuous_proj⟩ h.proj_smul).cls := by
  refine ⟨kGroupEquivOfFree ℂ h, fun E => mapGroupEquiv_of _ _, fun D => ?_⟩
  rw [AddEquiv.symm_apply_eq]
  refine Eq.trans ?_ (mapGroupEquiv_of _ _).symm
  exact congrArg _ ((isoClassesEquivOfFree ℂ h).apply_symm_apply D.cls).symm

/-- **Exercise I.(9.10) 1, naturality for free `G`-spaces** (p. 71). The isomorphism
`K_G(X) ≅ K(X/G)` is natural: for an equivariant map `f : Y → X` of locally trivial free `G`-spaces
and the induced map `f' : Y/G → X/G` it is compatible with the homomorphisms `[E] ↦ [f*E]` and
`[D] ↦ [f'*D]`. -/
theorem exercise_I_9_10_1_free_natural
    (h : HasEquivariantCharts G (Quotient.mk _ : X → orbitRel.Quotient G X))
    (h' : HasEquivariantCharts G (Quotient.mk _ : Y → orbitRel.Quotient G Y))
    (f : C(Y, X)) (hf : ∀ (g : G) (y : Y), f (g • y) = g • f y)
    (f' : C(orbitRel.Quotient G Y, orbitRel.Quotient G X))
    (hff' : ∀ y : Y, f' (Quotient.mk _ y) = Quotient.mk _ (f y))
    (a : EquivariantVectorBundle.KGroup.{u, v, 0, t} ℂ G X) :
    kGroupEquivOfFree ℂ h' (mapGroup (EquivariantVectorBundle.pullbackClasses f hf) a) =
      mapGroup (TopVectorBundle.pullbackClasses f') (kGroupEquivOfFree ℂ h a) :=
  kGroupEquivOfFree_natural h h' f hf f' hff' a

section Trivial

variable {G : Type t} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {X : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  {Y : Type u₁} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]

/-- **Exercise I.(9.10) 1, trivial `G`-spaces** (p. 71). For a compact group `G` and a compact space
`X` with the trivial action of `G` there is an isomorphism `K_G(X) ≅ R(G) ⊗ K(X)`, where
`R(G) = K_G(point)`. Its inverse sends `[V] ⊗ [F]` to `[F ⊗ V]`; the bundle `F ⊗ V` has the fibres
`F_x ⊗ V`, and `G` acts on `V`. -/
theorem exercise_I_9_10_1_trivial [CompactSpace X] (hX : ∀ (g : G) (x : X), g • x = x) :
    ∃ Φ : EquivariantVectorBundle.KGroup.{u, v, 0, t} ℂ G X ≃+
        EquivariantVectorBundle.KGroup.{0, v, 0, t} ℂ G PUnit ⊗[ℤ]
          TopVectorBundle.KGroup.{u, v, 0} ℂ X,
      ∀ (V : EquivariantVectorBundle.{0, v, 0, t} ℂ G PUnit) (F : TopVectorBundle.{u, v, 0} ℂ X),
        Φ.symm (GrothendieckAddGroup.of V.cls ⊗ₜ GrothendieckAddGroup.of F.cls) =
          GrothendieckAddGroup.of (tensorPoint hX F V).cls :=
  ⟨(tensorGroupEquiv hX).symm, fun V F => tensorGroup_tmul_cls hX V F⟩

/-- **Exercise I.(9.10) 1, naturality for trivial `G`-spaces** (p. 71). For a map `f : Y → X` of
compact trivial `G`-spaces the isomorphisms `R(G) ⊗ K(X) ≅ K_G(X)` and `R(G) ⊗ K(Y) ≅ K_G(Y)` are
compatible with the homomorphisms `[E] ↦ [f*E]` and `[V] ⊗ [F] ↦ [V] ⊗ [f*F]`. -/
theorem exercise_I_9_10_1_trivial_natural [CompactSpace X] [CompactSpace Y]
    (hX : ∀ (g : G) (x : X), g • x = x) (hY : ∀ (g : G) (y : Y), g • y = y) (f : C(Y, X))
    (hf : ∀ (g : G) (y : Y), f (g • y) = g • f y)
    (a : EquivariantVectorBundle.KGroup.{0, v, 0, t} ℂ G PUnit ⊗[ℤ]
      TopVectorBundle.KGroup.{u, v, 0} ℂ X) :
    mapGroup (EquivariantVectorBundle.pullbackClasses f hf) (tensorGroupEquiv hX a) =
      tensorGroupEquiv hY (TensorProduct.map .id
        (mapGroup (TopVectorBundle.pullbackClasses f)).toIntLinearMap a) :=
  tensorGroup_natural hX hY f hf a

/-- **Exercise I.(9.10) 1, trivial `G`-spaces, injectivity** (p. 71). For an arbitrary trivial
`G`-space `X` the homomorphism `R(G) ⊗ K(X) → K_G(X)`, `[V] ⊗ [F] ↦ [F ⊗ V]`, is injective. -/
theorem exercise_I_9_10_1_trivial_injective (hX : ∀ (g : G) (x : X), g • x = x) :
    Function.Injective (tensorGroup.{u, v, 0, t} (𝕜 := ℂ) hX) :=
  injective_tensorGroup hX

end Trivial

/-- **The compactness of `X` in `exercise_I_9_10_1_trivial`.** For an infinite discrete space `X`
with the trivial action of the circle group the homomorphism `R(S¹) ⊗ K(X) → K_{S¹}(X)` is not
surjective: there is an `S¹`-vector bundle over `X` in which infinitely many irreducible
representations occur. -/
theorem exercise_I_9_10_1_trivial_infinite {X : Type u} [TopologicalSpace X] [DiscreteTopology X]
    [Infinite X] [MulAction Circle X] [ContinuousSMul Circle X]
    (hX : ∀ (z : Circle) (x : X), z • x = x) :
    ¬ Function.Surjective (tensorGroup.{u, 0, 0, 0} (𝕜 := ℂ) hX) := by
  let ι := Infinite.natEmbedding X
  let d : C(X, ℤ) := ⟨fun x => ((Function.invFun ι x : ℕ) : ℤ),
    continuous_of_discreteTopology⟩
  refine not_surjective_tensorGroup hX d ?_
  refine (Set.infinite_range_of_injective Nat.cast_injective).mono ?_
  rintro _ ⟨n, rfl⟩
  exact ⟨ι n, congrArg Nat.cast (Function.leftInverse_invFun ι.injective n)⟩

end TomDieck
