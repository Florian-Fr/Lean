/-
Copyright (c) 2026 TopComb contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TopComb.TransformationGroups.BundleExercises.ProductBundles
public import TopComb.TransformationGroups.SmoothBundles.VectorBundleClassification
public import TopComb.TransformationGroups.UnitaryOverDiskGroup

/-!
# External sums of the bundles over classifying spaces

Let `X₁ → B₁` be a `(Γ, U(k))`-bundle and `X₂ → B₂` a `(Γ, U(l))`-bundle. The product
`X₁ × X₂ → B₁ × B₂` is a `(Γ, U(k) × U(l))`-bundle, and the associated bundle with fibre `ℂᵏ × ℂˡ`
is the external sum of the associated bundles with fibres `ℂᵏ` and `ℂˡ`: its total space is the
product of the total spaces. It is numerable if both bundles are numerable
(`IsTwistedBundle.IsNumerable.exists_externalSum`).
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Bundle Matrix

namespace TopComb

open LinearBundle TwistedBundle EquivariantVectorBundle

universe t

/-- The representation of `U(k) × U(l)` on `ℂᵏ × ℂˡ`. -/
def unitaryProdRep (k l : ℕ) : Representation ℂ
    (unitaryGroup (Fin k) ℂ × unitaryGroup (Fin l) ℂ) ((Fin k → ℂ) × (Fin l → ℂ)) where
  toFun u := (unitaryRep k u.1).prodMap (unitaryRep l u.2)
  map_one' := by
    rw [Prod.fst_one, Prod.snd_one, map_one, map_one]
    rfl
  map_mul' u u' := by
    rw [Prod.fst_mul, Prod.snd_mul, map_mul, map_mul]
    rfl

theorem continuous_unitaryProdRep (k l : ℕ) :
    Continuous fun q : (unitaryGroup (Fin k) ℂ × unitaryGroup (Fin l) ℂ) ×
      ((Fin k → ℂ) × (Fin l → ℂ)) => unitaryProdRep k l q.1 q.2 :=
  ((continuous_unitaryRep k).comp ((continuous_fst.comp continuous_fst).prodMk
    (continuous_fst.comp continuous_snd))).prodMk ((continuous_unitaryRep l).comp
      ((continuous_snd.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd)))

variable {Γ : Type t} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
  {k l : ℕ} {X₁ B₁ X₂ B₂ : Type t} [TopologicalSpace X₁] [MulAction (unitaryGroup (Fin k) ℂ) X₁]
  [MulAction Γ X₁] [TopologicalSpace B₁] [MulAction Γ B₁] [ContinuousSMul Γ B₁]
  [TopologicalSpace X₂] [MulAction (unitaryGroup (Fin l) ℂ) X₂]
  [MulAction Γ X₂] [TopologicalSpace B₂] [MulAction Γ B₂] [ContinuousSMul Γ B₂]
  {p₁ : X₁ → B₁} {p₂ : X₂ → B₂}
  {h₁ : IsTwistedBundle (1 : Γ →* MulAut (unitaryGroup (Fin k) ℂ)) p₁}
  {h₂ : IsTwistedBundle (1 : Γ →* MulAut (unitaryGroup (Fin l) ℂ)) p₂}

/-- **The external sum** of the vector bundles of two numerable bundles: a numerable `Γ`-vector
bundle over `B₁ × B₂` whose total space is the product of the total spaces. -/
theorem IsTwistedBundle.IsNumerable.exists_externalSum
    (hΓ : TopologicalGroup.IsFiniteDimRealLieGroup Γ) (hn₁ : h₁.IsNumerable)
    (hn₂ : h₂.IsNumerable) :
    ∃ (Q : EquivariantVectorBundle.{t, t, 0, t} ℂ Γ (B₁ × B₂))
      (Θ : Q.Total ≃ₜ h₁.unitaryBundle.Total × h₂.unitaryBundle.Total), Q.IsNumerable ∧
        (∀ (γ : Γ) e, Θ (γ • e) = γ • Θ e) ∧
        ∀ b, ∃ L : Q.Fiber b ≃ₗ[ℂ] h₁.unitaryBundle.Fiber b.1 × h₂.unitaryBundle.Fiber b.2,
          ∀ v, Θ ⟨b, v⟩ = (⟨b.1, (L v).1⟩, ⟨b.2, (L v).2⟩) := by
  let := componentwiseAction (unitaryGroup (Fin k) ℂ) (unitaryGroup (Fin l) ℂ) X₁ X₂
  obtain ⟨h, hn⟩ := exists_isNumerable_prod hΓ (isFiniteDimRealLieGroup_unitaryGroup _)
    (isFiniteDimRealLieGroup_unitaryGroup _) h₁ h₂ hn₁ hn₂
  let ρ := unitaryProdRep k l
  have hρ := continuous_unitaryProdRep k l
  let Q := h.vectorBundle ρ hρ
  let q : C((X₁ × X₂) × ((Fin k → ℂ) × (Fin l → ℂ)), Q.Total) :=
    ⟨fun z => h.vectorPoint ρ hρ z.1 z.2, (h.isOpenQuotientMap_vectorPoint ρ hρ).continuous⟩
  have hq : IsQuotientMap q := (h.isOpenQuotientMap_vectorPoint ρ hρ).isQuotientMap
  let r : C((X₁ × X₂) × ((Fin k → ℂ) × (Fin l → ℂ)),
      h₁.unitaryBundle.Total × h₂.unitaryBundle.Total) :=
    ⟨fun z => (h₁.unitaryPoint z.1.1 z.2.1, h₂.unitaryPoint z.1.2 z.2.2),
      ((h₁.isOpenQuotientMap_vectorPoint _ _).continuous.comp ((continuous_fst.comp
        continuous_fst).prodMk (continuous_fst.comp continuous_snd))).prodMk
        ((h₂.isOpenQuotientMap_vectorPoint _ _).continuous.comp ((continuous_snd.comp
          continuous_fst).prodMk (continuous_snd.comp continuous_snd)))⟩
  have hr : IsQuotientMap r := (((h₁.isOpenQuotientMap_vectorPoint _ _).prodMap
    (h₂.isOpenQuotientMap_vectorPoint _ _)).comp
      (Homeomorph.prodProdProdComm X₁ X₂ (Fin k → ℂ) (Fin l → ℂ)).isOpenQuotientMap).isQuotientMap
  have hqr (z z') : q z = q z' ↔ r z = r z' := by
    obtain ⟨⟨x, y⟩, a, b⟩ := z
    obtain ⟨⟨x', y'⟩, a', b'⟩ := z'
    refine (h.principal.associatedPoint_eq_iff ρ).trans (Iff.trans ?_ (Prod.ext_iff.trans
      (and_congr (h₁.principal.associatedPoint_eq_iff (unitaryRep k))
        (h₂.principal.associatedPoint_eq_iff (unitaryRep l)))).symm)
    constructor
    · rintro ⟨⟨u, u'⟩, h1, h2⟩
      exact ⟨⟨u, congrArg Prod.fst h1, congrArg Prod.fst h2⟩,
        ⟨u', congrArg Prod.snd h1, congrArg Prod.snd h2⟩⟩
    · rintro ⟨⟨u, h1, h2⟩, ⟨u', h1', h2'⟩⟩
      exact ⟨(u, u'), Prod.ext h1 h1', Prod.ext h2 h2'⟩
  have hr' : Function.FactorsThrough r q := fun z z' hz => (hqr z z').1 hz
  have hq' : Function.FactorsThrough q r := fun z z' hz => (hqr z z').2 hz
  let T := hq.lift r hr'
  let S := hr.lift q hq'
  have hT (z) : T (q z) = r z := ContinuousMap.congr_fun (hq.lift_comp r hr') z
  have hS (z) : S (r z) = q z := ContinuousMap.congr_fun (hr.lift_comp q hq') z
  let Θ : Q.Total ≃ₜ h₁.unitaryBundle.Total × h₂.unitaryBundle.Total :=
    { toFun := T
      invFun := S
      left_inv := fun e => by
        obtain ⟨z, rfl⟩ := hq.surjective e
        rw [hT, hS]
      right_inv := fun e => by
        obtain ⟨z, rfl⟩ := hr.surjective e
        rw [hS, hT] }
  refine ⟨Q, Θ, hn.vectorBundle ρ hρ, fun γ e => ?_, fun b => ?_⟩
  · obtain ⟨⟨⟨x, y⟩, a, b⟩, rfl⟩ := hq.surjective e
    refine (congrArg T (h.smul_vectorPoint ρ hρ γ (x, y) (a, b))).trans
      ((hT ((γ • x, γ • y), (a, b))).trans ?_)
    refine Eq.trans ?_ (congrArg (γ • ·) (hT ((x, y), (a, b)))).symm
    exact Prod.ext (h₁.smul_vectorPoint _ _ γ x a).symm (h₂.smul_vectorPoint _ _ γ y b).symm
  · obtain ⟨⟨x, y⟩, rfl⟩ := h.principal.surjective b
    obtain ⟨L, hL⟩ := h.exists_vectorPoint_equiv ρ hρ (x, y)
    obtain ⟨L₁, hL₁⟩ := h₁.exists_vectorPoint_equiv (unitaryRep k) (continuous_unitaryRep k) x
    obtain ⟨L₂, hL₂⟩ := h₂.exists_vectorPoint_equiv (unitaryRep l) (continuous_unitaryRep l) y
    refine ⟨L.symm.trans (L₁.prodCongr L₂), fun v => ?_⟩
    have h1 := hL (L.symm v)
    rw [L.apply_symm_apply] at h1
    refine (congrArg T h1.symm).trans ((hT ((x, y), L.symm v)).trans ?_)
    exact Prod.ext (hL₁ _) (hL₂ _)

end TopComb
