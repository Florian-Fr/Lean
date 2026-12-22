module

public import TopComb.Cech.Transfer
public import TopComb.Cech.Homotopy
public import TopComb.Cech.FreeActions

/-!
# Transfer arguments for finite groups acting trivially on cohomology

Abstract forms of the proofs of Theorem V.9.4 and Corollary V.9.5 of G. E. Bredon, *Introduction
to Compact Transformation Groups* (Academic Press, 1972), pp. 279–280. A finite group `G` acts on
a paracompact Hausdorff space `X` so that each `x ↦ g x` is homotopic to the identity; then `G`
acts trivially on `Ȟ*(X; ℤ)`, and by the transfer (III.(7.1)) `π^* μ^* = |G|` on `Ȟ*(X; ℤ)`
and `μ^* π^* = |G|` on `Ȟ*(X/G; ℤ)`.

* `Cech.smulCohomologyMap_eq_id_of_homotopic`: `g^* = 1` when `x ↦ g x` is homotopic to the
  identity.
* `Cech.card_smul_eq_zero_of_subsingleton`: if `Ȟⁱ(X/G; ℤ) = 0`, then `|G| β = 0` for every
  `β ∈ Ȟⁱ(X; ℤ)`.
* `Cech.linearEquivInt_of_injective`: a `ℤ`-module with an injective, nonzero linear map to `ℤ`
  is isomorphic to `ℤ`.
* `Cech.isIntCohomologySphere_of_coprime`: if two finite groups of coprime orders act in this
  way and both orbit spaces are integral Čech cohomology `m`-spheres, `m > 0`, then so is `X`.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Limits MulAction
open scoped Pointwise

namespace TopComb.Cech

universe u

attribute [local instance 2000] ModuleCat.instLinear

section Linear

/-- **A `ℤ`-module with an injective nonzero linear map to `ℤ` is `ℤ`.** -/
theorem linearEquivInt_of_injective {H : Type*} [AddCommGroup H] [Module ℤ H] (f : H →ₗ[ℤ] ℤ)
    (hf : Function.Injective f) (hne : f ≠ 0) : Nonempty (H ≃ₗ[ℤ] ℤ) := by
  set I : Ideal ℤ := LinearMap.range f
  have hd : Submodule.IsPrincipal.generator I ≠ 0 := by
    intro h0
    refine hne (LinearMap.ext fun x => ?_)
    have hx : f x ∈ I := LinearMap.mem_range_self f x
    rw [← Ideal.span_singleton_generator I, h0, Ideal.span_singleton_eq_bot.2 rfl] at hx
    exact hx
  have hI : I = ℤ ∙ Submodule.IsPrincipal.generator I :=
    (Ideal.span_singleton_generator I).symm
  exact ⟨((LinearEquiv.ofInjective f hf).trans (LinearEquiv.ofEq _ _ hI)).trans
    (LinearEquiv.toSpanNonzeroSingleton ℤ ℤ _ hd).symm⟩

end Linear

/-- The empty set is invariant. -/
theorem smul_emptySet_subset {G X : Type*} [Group G] [MulAction G X] (g : G) :
    g • (∅ : Set X) ⊆ ∅ := by
  simp

section Transfer

variable {G : Type*} [Group G] [Fintype G] {X : Type u} [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] [ParacompactSpace X] [T2Space X]

omit [Fintype G] in
/-- **`g^* = 1` when `x ↦ g x` is homotopic to the identity.** -/
theorem smulCohomologyMap_eq_id_of_homotopic (g : G)
    (hg : ContinuousMap.Homotopic (ContinuousMap.id X) ⟨fun x => g • x, continuous_const_smul g⟩)
    (i : ℕ) : smulCohomologyMap intCoeff.{u} i (smul_emptySet_subset (X := X)) g = 𝟙 _ := by
  obtain ⟨F⟩ := hg
  exact ((cohomologyMap_eq_of_homotopy (k := .rel) (M := intCoeff.{u}) (n := i) F
    (A := ∅) (B := ∅) (fun _ _ h => h) (empty_subset _) (empty_subset _)).symm).trans
    (cohomologyMap_eq_id .rel intCoeff.{u} i continuous_id _ rfl _)

variable (hhom : ∀ g : G,
  ContinuousMap.Homotopic (ContinuousMap.id X) ⟨fun x => g • x, continuous_const_smul g⟩)
include hhom

omit [Fintype G] in
/-- Every class is invariant. -/
theorem mem_invariants_of_homotopic (i : ℕ) (x : cohomology PUnit.{1} X ∅ intCoeff.{u} i) :
    x ∈ (cohomologyRep intCoeff.{u} i (smul_emptySet_subset (X := X)) (G := G)).invariants :=
  (mem_cohomologyRep_invariants_iff _ _ _ x).2 fun g => by
    rw [smulCohomologyMap_eq_id_of_homotopic g (hhom g) i]
    rfl

/-- `π^* μ^* = |G|` on `Ȟⁱ(X; ℤ)`. -/
theorem quotientProj_transfer_eq (i : ℕ) (x : cohomology PUnit.{1} X ∅ intCoeff.{u} i) :
    (quotientProjCohomologyMap G ∅ intCoeff.{u} i).hom
        ((transferCohomology intCoeff.{u} i (smul_emptySet_subset (X := X)) (G := G)).hom x) =
      Fintype.card G • x := by
  rw [quotientProjCohomologyMap_transferCohomology_of_mem_invariants _ _ _
    (mem_invariants_of_homotopic hhom i x), Nat.cast_smul_eq_nsmul]

/-- **The order of `G` kills `Ȟⁱ(X; ℤ)` when `Ȟⁱ(X/G; ℤ) = 0`** (Bredon, *Introduction to Compact
Transformation Groups*, the proof of Theorem V.9.4, p. 279). -/
theorem card_smul_eq_zero_of_subsingleton {i : ℕ}
    (hQ : Subsingleton (cohomology PUnit.{1} (orbitRel.Quotient G X) ∅ intCoeff.{u} i))
    (x : cohomology PUnit.{1} X ∅ intCoeff.{u} i) : Fintype.card G • x = 0 := by
  have hQ' : Subsingleton (cohomology PUnit.{1} (orbitRel.Quotient G X)
      (Quotient.mk (orbitRel G X) '' (∅ : Set X)) intCoeff.{u} i) := by
    rw [image_empty]
    exact hQ
  rw [← quotientProj_transfer_eq hhom i x, Subsingleton.elim
    ((transferCohomology intCoeff.{u} i (smul_emptySet_subset (X := X)) (G := G)).hom x) 0,
    map_zero]

end Transfer

section Coprime

variable {G₁ G₂ : Type*} [Group G₁] [Fintype G₁] [Group G₂] [Fintype G₂] {X : Type u}
  [TopologicalSpace X] [MulAction G₁ X] [ContinuousConstSMul G₁ X] [MulAction G₂ X]
  [ContinuousConstSMul G₂ X] [ParacompactSpace X] [T2Space X]

/-- A class killed by two coprime numbers vanishes. -/
theorem eq_zero_of_coprime_smul {H : Type*} [AddCommGroup H] {a b : ℕ} (hab : Nat.Coprime a b)
    {x : H} (ha : a • x = 0) (hb : b • x = 0) : x = 0 := by
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.2 hab
  have : ((u * a + v * b : ℤ)) • x = 0 := by
    rw [add_smul, mul_smul, mul_smul, natCast_zsmul, natCast_zsmul, ha, hb, smul_zero, smul_zero,
      add_zero]
  rwa [huv, one_smul] at this

/-- `ℤ` coefficients in `Fin 1 → ℤ` have no torsion. -/
theorem eq_zero_of_smul_eq_zero_of_equiv {Q : Type*} [AddCommGroup Q] [Module ℤ Q]
    (e : Q ≃ₗ[ℤ] (Fin 1 → ℤ)) {c : ℕ} (hc : c ≠ 0) {y : Q} (hy : c • y = 0) : y = 0 := by
  have h := congrArg e hy
  rw [map_nsmul, map_zero] at h
  have : e y = 0 := by
    funext j
    have := congrFun h j
    simp only [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul] at this
    exact (mul_eq_zero.1 this).resolve_left (by exact_mod_cast hc)
  simpa using congrArg e.symm this

/-- **An integral cohomology sphere from two coprime quotients** (Bredon, *Introduction to
Compact Transformation Groups*, the proof of Corollary V.9.5, p. 280): let finite groups `G₁`,
`G₂` of coprime orders act on a paracompact Hausdorff space `X` so that every `x ↦ g x` is
homotopic to the identity, and let both orbit spaces `X/G₁` and `X/G₂` be integral Čech
cohomology `m`-spheres, `m > 0`. Then `X` is an integral Čech cohomology `m`-sphere. -/
theorem isIntCohomologySphere_of_coprime {m : ℕ} (hm : m ≠ 0)
    (hcop : Nat.Coprime (Fintype.card G₁) (Fintype.card G₂))
    (h₁ : ∀ g : G₁,
      ContinuousMap.Homotopic (ContinuousMap.id X) ⟨fun x => g • x, continuous_const_smul g⟩)
    (h₂ : ∀ g : G₂,
      ContinuousMap.Homotopic (ContinuousMap.id X) ⟨fun x => g • x, continuous_const_smul g⟩)
    (hS₁ : IsIntCohomologySphere (orbitRel.Quotient G₁ X) m)
    (hS₂ : IsIntCohomologySphere (orbitRel.Quotient G₂ X) m) :
    IsIntCohomologySphere X m := by
  intro i
  set d := (if i = 0 then 1 else 0) + (if i = m then 1 else 0) with hd
  have hd1 : d = 0 ∨ d = 1 := by
    rcases eq_or_ne i 0 with rfl | hi
    · simp [hd, Ne.symm hm]
    · by_cases him : i = m <;> simp [hd, hi, him, hm]
  -- the orbit spaces, relative to `π(∅)`
  have e₁ : cohomology PUnit.{1} (orbitRel.Quotient G₁ X) (Quotient.mk (orbitRel G₁ X) '' ∅)
      intCoeff.{u} i ≃ₗ[ℤ] (Fin d → ℤ) := by
    rw [image_empty]
    exact (hS₁ i).some
  have e₂ : cohomology PUnit.{1} (orbitRel.Quotient G₂ X) (Quotient.mk (orbitRel G₂ X) '' ∅)
      intCoeff.{u} i ≃ₗ[ℤ] (Fin d → ℤ) := by
    rw [image_empty]
    exact (hS₂ i).some
  set μ₁ := (transferCohomology intCoeff.{u} i (smul_emptySet_subset (X := X)) (G := G₁)).hom
  set μ₂ := (transferCohomology intCoeff.{u} i (smul_emptySet_subset (X := X)) (G := G₂)).hom
  have hπμ₁ := quotientProj_transfer_eq h₁ i
  have hπμ₂ := quotientProj_transfer_eq h₂ i
  have hc₁ : Fintype.card G₁ ≠ 0 := Fintype.card_ne_zero
  have hc₂ : Fintype.card G₂ ≠ 0 := Fintype.card_ne_zero
  rcases hd1 with hd0 | hd1
  · -- `Ȟⁱ(X/Gₖ) = 0`, so `|G₁|` and `|G₂|` kill `Ȟⁱ(X)`
    have hsub : ∀ {Q : Type u} [AddCommGroup Q] [Module ℤ Q], (Q ≃ₗ[ℤ] (Fin d → ℤ)) →
        Subsingleton Q := fun e => by
      have : Subsingleton (Fin d → ℤ) := by
        rw [hd0]
        infer_instance
      exact e.toEquiv.subsingleton
    have : Subsingleton (cohomology PUnit.{1} X ∅ intCoeff.{u} i) := ⟨fun x y => by
      have hx : ∀ z : cohomology PUnit.{1} X ∅ intCoeff.{u} i, z = 0 := fun z => by
        have := hsub e₁
        have := hsub e₂
        refine eq_zero_of_coprime_smul hcop ?_ ?_
        · rw [← hπμ₁ z, Subsingleton.elim (μ₁ z) 0, map_zero]
        · rw [← hπμ₂ z, Subsingleton.elim (μ₂ z) 0, map_zero]
      rw [hx x, hx y]⟩
    have : Subsingleton (Fin d → ℤ) := by
      rw [hd0]
      infer_instance
    exact ⟨LinearEquiv.ofSubsingleton _ _⟩
  · -- `Ȟⁱ(X/Gₖ) ≅ ℤ`: `μ₁^*` embeds `Ȟⁱ(X)` in `ℤ`
    have e₁' : _ ≃ₗ[ℤ] (Fin 1 → ℤ) := e₁.trans (LinearEquiv.funCongrLeft ℤ ℤ (finCongr hd1.symm))
    have e₂' : _ ≃ₗ[ℤ] (Fin 1 → ℤ) := e₂.trans (LinearEquiv.funCongrLeft ℤ ℤ (finCongr hd1.symm))
    let f : cohomology PUnit.{1} X ∅ intCoeff.{u} i →ₗ[ℤ] ℤ :=
      (LinearEquiv.funUnique (Fin 1) ℤ ℤ).toLinearMap ∘ₗ e₁'.toLinearMap ∘ₗ μ₁
    have hf : Function.Injective f := by
      refine (injective_iff_map_eq_zero f).2 fun x hx => ?_
      have hμ : μ₁ x = 0 := by
        have : e₁' (μ₁ x) = 0 := (LinearEquiv.funUnique (Fin 1) ℤ ℤ).injective
          (hx.trans (map_zero _).symm)
        simpa using congrArg e₁'.symm this
      have ha : Fintype.card G₁ • x = 0 := by rw [← hπμ₁ x, hμ, map_zero]
      have hμ₂ : μ₂ x = 0 := eq_zero_of_smul_eq_zero_of_equiv e₂' hc₁ (by rw [← map_nsmul, ha,
        map_zero])
      have hb : Fintype.card G₂ • x = 0 := by rw [← hπμ₂ x, hμ₂, map_zero]
      exact eq_zero_of_coprime_smul hcop ha hb
    have hne : f ≠ 0 := by
      intro hf0
      set y := e₁'.symm (fun _ => 1)
      have hy : y ≠ 0 := by
        simp only [y, ne_eq, LinearEquiv.map_eq_zero_iff]
        exact fun h => one_ne_zero (congrFun h 0)
      have h0 := LinearMap.congr_fun hf0
        ((quotientProjCohomologyMap G₁ ∅ intCoeff.{u} i).hom y)
      have hμy : μ₁ ((quotientProjCohomologyMap G₁ ∅ intCoeff.{u} i).hom y) =
          Fintype.card G₁ • y := by
        rw [transferCohomology_quotientProjCohomologyMap, Nat.cast_smul_eq_nsmul]
      have : μ₁ ((quotientProjCohomologyMap G₁ ∅ intCoeff.{u} i).hom y) = 0 := by
        have : e₁' (μ₁ ((quotientProjCohomologyMap G₁ ∅ intCoeff.{u} i).hom y)) = 0 :=
          (LinearEquiv.funUnique (Fin 1) ℤ ℤ).injective (h0.trans (map_zero _).symm)
        simpa using congrArg e₁'.symm this
      rw [hμy] at this
      exact hy (eq_zero_of_smul_eq_zero_of_equiv e₁' hc₁ this)
    obtain ⟨e⟩ := linearEquivInt_of_injective f hf hne
    exact ⟨e.trans ((LinearEquiv.funUnique (Fin 1) ℤ ℤ).symm.trans
      (LinearEquiv.funCongrLeft ℤ ℤ (finCongr hd1)))⟩

end Coprime

end TopComb.Cech
