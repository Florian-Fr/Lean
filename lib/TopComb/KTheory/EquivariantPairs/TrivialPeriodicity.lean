module

public import TopComb.KTheory.EquivariantPairs.ComplexBundles

/-!
# Periodicity of equivariant K-theory for trivial actions

For a finite group `G` and a compact Hausdorff space `Y` with trivial action the external product
with the K-theory of the two-sphere is an isomorphism `K_G(Y) ⊗ K(S²) ≅ K_G(Y × S²)`
(`TopComb.BurnsideRing.trivialActionBott`). It is obtained from `K_G(Y) ≅ R(G) ⊗ K(Y)` and from the
product theorem of complex K-theory.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti
open scoped TensorProduct

namespace TopComb.BurnsideRing

universe u

open KTheory

/-- The product theorem `K(Y) ⊗ K(S²) ≅ K(Y × S²)` for the rings of bundles. -/
def complexKBott (Y : Type) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] :
    ComplexK Y ⊗[ℤ] ComplexK Sphere2 ≃+* ComplexK (Y × Sphere2) :=
  ((Algebra.TensorProduct.congr (complexKEquiv Y).toIntAlgEquiv
    (complexKEquiv Sphere2).toIntAlgEquiv).toRingEquiv.trans (bottTensorEquiv Y).toRingEquiv).trans
      (complexKEquiv (Y × Sphere2)).symm

/-- The isomorphism is the external product. -/
theorem complexKBott_tmul (Y : Type) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (a : ComplexK Y) (b : ComplexK Sphere2) :
    complexKBott Y (a ⊗ₜ b) =
      complexKMap (Prod.fst : Y × Sphere2 → Y) continuous_fst a *
        complexKMap (Prod.snd : Y × Sphere2 → Sphere2) continuous_snd b := by
  refine (complexKEquiv (Y × Sphere2)).injective ?_
  have h1 := complexKEquiv_natural (Y := Y) (Z := Y × Sphere2) ⟨Prod.fst, continuous_fst⟩ a
  have h2 := complexKEquiv_natural (Y := Sphere2) (Z := Y × Sphere2) ⟨Prod.snd, continuous_snd⟩ b
  refine ((complexKEquiv (Y × Sphere2)).apply_symm_apply _).trans ?_
  refine Eq.trans ?_ (map_mul (complexKEquiv (Y × Sphere2)) _ _).symm
  exact congrArg₂ (· * ·) h1.symm h2.symm

variable (G : Type u) [Group G] [Finite G] (Y : Type) [TopologicalSpace Y] [CompactSpace Y]
  [T2Space Y]

/-- The projection `Y × S² → Y` of spaces with trivial action. -/
def trivialFst : TrivialGSpace G (Y × Sphere2) →ₑ[MonoidHom.id G] TrivialGSpace G Y :=
  trivialMap (MonoidHom.id G) Prod.fst

/-- The external product `K_G(Y) ⊗ K(S²) → K_G(Y × S²)`, `a ⊗ b ↦ pr₁^* a · pr₂^* b`, for a space
`Y` with trivial action. -/
def trivialExternal : ContinuousK G (TrivialGSpace G Y) ⊗[ℤ] ComplexK Sphere2 →+*
    ContinuousK G (TrivialGSpace G (Y × Sphere2)) :=
  (Algebra.TensorProduct.productMap
    (resK (trivialFst G Y) (continuous_trivialMap _ continuous_fst)).toIntAlgHom
    ((inflateK G (Y × Sphere2)).comp
      (complexKMap (Prod.snd : Y × Sphere2 → Sphere2) continuous_snd)).toIntAlgHom).toRingHom

omit [Finite G] [CompactSpace Y] [T2Space Y] in
theorem trivialExternal_tmul (a : ContinuousK G (TrivialGSpace G Y)) (b : ComplexK Sphere2) :
    trivialExternal G Y (a ⊗ₜ b) =
      resK (trivialFst G Y) (continuous_trivialMap _ continuous_fst) a *
        inflateK G (Y × Sphere2)
          (complexKMap (Prod.snd : Y × Sphere2 → Sphere2) continuous_snd b) :=
  Algebra.TensorProduct.productMap_apply_tmul _ _ _ _

/-- The isomorphism `R(G) ⊗ K(Y) ≅ K_G(Y)` as a linear isomorphism over the integers. -/
def trivialActionLinear :
    (repRing ℂ G ⊗[ℤ] ComplexK Y) ≃ₗ[ℤ] ContinuousK G (TrivialGSpace G Y) where
  __ := (trivialActionK G Y).toAddEquiv
  map_smul' c x := by
    change trivialActionK G Y (c • x) = c • trivialActionK G Y x
    exact (congrArg _ (int_smul_eq_zsmul _ c x)).trans (map_zsmul (trivialActionK G Y) c x)

/-- The product isomorphism for complex bundles as a linear isomorphism over the integers. -/
def complexKBottLinear : (ComplexK Y ⊗[ℤ] ComplexK Sphere2) ≃ₗ[ℤ] ComplexK (Y × Sphere2) where
  __ := (complexKBott Y).toAddEquiv
  map_smul' c x := by
    change complexKBott Y (c • x) = c • complexKBott Y x
    exact (congrArg _ (int_smul_eq_zsmul _ c x)).trans (map_zsmul (complexKBott Y) c x)

/-- The external product corresponds to the external product of the factor `K(Y)`. -/
theorem trivialExternal_trivialActionK (r : repRing ℂ G) (a : ComplexK Y) (b : ComplexK Sphere2) :
    trivialExternal G Y (trivialActionK G Y (r ⊗ₜ a) ⊗ₜ b) =
      trivialActionK G (Y × Sphere2) (r ⊗ₜ complexKBott Y (a ⊗ₜ b)) := by
  rw [trivialExternal_tmul, complexKBott_tmul, trivialActionK_tmul, trivialActionK_tmul]
  have h1 : resK (trivialFst G Y) (continuous_trivialMap _ continuous_fst) (r • inflateK G Y a) =
      r • inflateK G (Y × Sphere2) (complexKMap (Prod.fst : Y × Sphere2 → Y) continuous_fst a) :=
    (resK_smul _ _ r _).trans (congrArg₂ (· • ·)
      (DFunLike.congr_fun (repRingRes_id (k := ℂ) (G := G)) r)
      (resK_inflateK (MonoidHom.id G) Prod.fst continuous_fst a))
  rw [h1, map_mul, smul_mul_assoc]

theorem trivialExternal_bijective : Function.Bijective (trivialExternal G Y) := by
  let e₁ := TensorProduct.congr (trivialActionLinear G Y) (LinearEquiv.refl ℤ (ComplexK Sphere2))
  let e₂ := TensorProduct.assoc ℤ (repRing ℂ G) (ComplexK Y) (ComplexK Sphere2)
  let e₃ := TensorProduct.congr (LinearEquiv.refl ℤ (repRing ℂ G)) (complexKBottLinear Y)
  let e := e₂.trans (e₃.trans (trivialActionLinear G (Y × Sphere2)))
  have h : (trivialExternal G Y).toAddMonoidHom.toIntLinearMap ∘ₗ e₁.toLinearMap =
      e.toLinearMap := by
    refine TensorProduct.ext_threefold fun r a b ↦ ?_
    exact trivialExternal_trivialActionK G Y r a b
  have h' : (trivialExternal G Y : _ → _) = e ∘ e₁.symm := funext fun t ↦ by
    have := LinearMap.congr_fun h (e₁.symm t)
    refine Eq.trans ?_ this
    exact congrArg (trivialExternal G Y) (e₁.apply_symm_apply t).symm
  rw [h']
  exact e.bijective.comp e₁.symm.bijective

/-- **Periodicity for trivial actions**: the external product `K_G(Y) ⊗ K(S²) ≅ K_G(Y × S²)` for a
compact Hausdorff space `Y` on which the finite group `G` acts trivially. -/
def trivialActionBott : ContinuousK G (TrivialGSpace G Y) ⊗[ℤ] ComplexK Sphere2 ≃+*
    ContinuousK G (TrivialGSpace G (Y × Sphere2)) :=
  RingEquiv.ofBijective (trivialExternal G Y) (trivialExternal_bijective G Y)

theorem trivialActionBott_tmul (a : ContinuousK G (TrivialGSpace G Y)) (b : ComplexK Sphere2) :
    trivialActionBott G Y (a ⊗ₜ b) =
      resK (trivialFst G Y) (continuous_trivialMap _ continuous_fst) a *
        inflateK G (Y × Sphere2)
          (complexKMap (Prod.snd : Y × Sphere2 → Sphere2) continuous_snd b) :=
  trivialExternal_tmul G Y a b

end TopComb.BurnsideRing
