module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.GroupTheory.GroupAction.Hom
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action

/-!
# The norm map from additive to equivariant homomorphisms

For a finite group `W` acting additively on abelian groups `M₁` and `M₂` (`ℤW`-modules), the
**norm** `N f = Σ_{w ∈ W} w f w⁻¹` sends an additive map `f : M₁ → M₂` to a `W`-equivariant one
(T. tom Dieck, *Transformation Groups*, de Gruyter 1987, p. 123). It is compatible with
composition by equivariant maps on both sides, `N(u f v) = u N(f) v`
(`normMap_comp_comp`), and it is onto when `M₁` is a free `ℤW`-module, given as a `ℤ`-basis
`(e_{w,i})` with `w e_{w',i} = e_{w w',i}` (`normMap_surjective`): tom Dieck's Lemma II(4.5),
used for the equivariant cellular cohomology of free complexes in II(4.6)–(4.9).
-/

@[expose] public section

open Finset

namespace TopComb

variable {W : Type*} [Group W] [Fintype W]
  {M₀ M₁ M₂ M₃ : Type*} [AddCommGroup M₀] [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup M₃]
  [DistribMulAction W M₀] [DistribMulAction W M₁] [DistribMulAction W M₂] [DistribMulAction W M₃]

/-- The underlying function of the norm of `f`: `x ↦ Σ_w w • f (w⁻¹ • x)`. -/
def normMapFun (f : M₁ →+ M₂) (x : M₁) : M₂ := ∑ w : W, w • f (w⁻¹ • x)

theorem normMapFun_smul (f : M₁ →+ M₂) (g : W) (x : M₁) :
    normMapFun (W := W) f (g • x) = g • normMapFun (W := W) f x := by
  unfold normMapFun
  rw [Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft g⁻¹) _ _ fun w ↦ ?_
  simp [mul_smul]

variable (W) in
/-- The **norm** `N f = Σ_w w f w⁻¹` of an additive map, a `W`-equivariant additive map
(tom Dieck, p. 123). -/
def normMap (f : M₁ →+ M₂) : M₁ →+[W] M₂ where
  toFun := normMapFun (W := W) f
  map_smul' g x := normMapFun_smul f g x
  map_zero' := by simp [normMapFun]
  map_add' x y := by simp [normMapFun, smul_add, Finset.sum_add_distrib]

theorem normMap_apply (f : M₁ →+ M₂) (x : M₁) :
    normMap W f x = ∑ w : W, w • f (w⁻¹ • x) :=
  rfl

/-- **The norm is compatible with equivariant maps** (tom Dieck, Lemma II(4.5)(i)): for
`W`-equivariant `u` and `v`, `N(u f v) = u N(f) v`. -/
theorem normMap_comp_comp (u : M₂ →+[W] M₃) (f : M₁ →+ M₂) (v : M₀ →+[W] M₁) (x : M₀) :
    normMap W ((u : M₂ →+ M₃).comp (f.comp (v : M₀ →+ M₁))) x = u (normMap W f (v x)) := by
  simp only [normMap_apply]
  rw [map_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  change w • u (f (v (w⁻¹ • x))) = u (w • f (w⁻¹ • v x))
  rw [map_smul v, map_smul u]

/-- On an equivariant map `f`, the norm is multiplication by `|W|`. -/
theorem normMap_of_equivariant (f : M₁ →+[W] M₂) (x : M₁) :
    normMap W (f : M₁ →+ M₂) x = Fintype.card W • f x := by
  simp [normMap_apply, Finset.card_univ]

/-- **The norm is onto for free modules** (tom Dieck, Lemma II(4.5)(ii)). Let `M₁` be a free
`ℤW`-module, given by a `ℤ`-basis `e` indexed by `W × ι` with `w • e (w', i) = e (w w', i)`. Then
every `W`-equivariant additive map `φ : M₁ → M₂` is the norm of an additive map. -/
theorem normMap_surjective {ι : Type*} (e : Module.Basis (W × ι) ℤ M₁)
    (he : ∀ (w w' : W) (i : ι), w • e (w', i) = e (w * w', i)) (φ : M₁ →+[W] M₂) :
    ∃ f : M₁ →+ M₂, normMap W f = φ := by
  classical
  let f : M₁ →+ M₂ :=
    (e.constr ℤ fun p : W × ι ↦ if p.1 = 1 then φ (e p) else 0).toAddMonoidHom
  have hf : ∀ p, f (e p) = if p.1 = 1 then φ (e p) else 0 := fun p ↦ by
    simp [f, Module.Basis.constr_basis]
  refine ⟨f, ?_⟩
  have key : ((normMap W f : M₁ →+ M₂).toIntLinearMap) =
      ((φ : M₁ →+ M₂).toIntLinearMap) := by
    refine e.ext fun p ↦ ?_
    obtain ⟨w', i⟩ := p
    show normMap W f (e (w', i)) = φ (e (w', i))
    rw [normMap_apply, Finset.sum_eq_single w']
    · rw [he, inv_mul_cancel, hf, ite_eq_left rfl, ← map_smul, he, mul_one]
    · intro w _ hw
      have : w⁻¹ * w' ≠ 1 := fun h ↦ hw (inv_mul_eq_one.1 h)
      rw [he, hf, ite_eq_right this, smul_zero]
    · simp
  ext x
  exact LinearMap.congr_fun key x

end TopComb
