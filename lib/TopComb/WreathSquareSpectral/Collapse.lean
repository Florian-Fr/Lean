module

public import TopComb.WreathSquareSpectral.EquivariantPages
public import TopComb.SerreGeneralGroups.BaseProducts
public import TopComb.SerreGeneralGroups.NormalizedCochains

/-!
# Collapse of the spectral sequence of a bundle associated with a double cover

Let `π : W → B` be the bundle with fibre `F` associated with a principal double cover `p : E → B`,
with coefficients in `𝔽₂`. The differentials starting in the column `n` of the Serre spectral
sequence vanish

* if every invariant class of `F` is the restriction of a class of `W` and every equivariant cocycle
  of degree `n` is cohomologous to the product of an invariant class with the power `wⁿ` of the
  characteristic class of `p`
  (`TopComb.WreathSquareSpectral.IsAssociatedBundle.columnDegenerates_of_power`);
* if the columns `m ≥ n + 2` of the second page are zero
  (`TopComb.WreathSquareSpectral.columnDegenerates_of_vanish`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory SSet TauCeti HomologicalComplex
  Convexity Topology TauCeti.LocalCoefficientSystem

namespace TopComb.WreathSquareSpectral

open Steenrod (LabelledInvolution firstVertex)

local notation "𝔽" => ZMod 2

variable {E B F W : Type} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace F]
  [TopologicalSpace W] [MulAction ℤˣ E] [MulAction ℤˣ F]

namespace IsAssociatedBundle

/-- The coboundary of a coboundary. -/
theorem simplexCobd_of_isRelCobd {K : SSet.{0}} {S : K.Subcomplex} {n : ℕ} {x : K _⦋n⦌ → 𝔽}
    (hx : IsRelCobd S x) : simplexCobd K n x = 0 := by
  cases n with
  | zero => rw [show x = 0 from hx, map_zero]
  | succ n =>
    obtain ⟨w, -, rfl⟩ := hx
    exact simplexCobd_simplexCobd w

variable {p : C(E, B)} {q : C(E × F, W)} {π : C(W, B)} (h : IsAssociatedBundle ℤˣ p q π)

/-- The projection on singular simplices. -/
abbrev down (n : ℕ) (e : (TopCat.toSSet.obj (TopCat.of E)) _⦋n⦌) :
    (TopCat.toSSet.obj (TopCat.of B)) _⦋n⦌ := (TopCat.toSSet.map (TopCat.ofHom p)).app _ e

include h in
theorem surjective_down (n : ℕ) : Function.Surjective (down (p := p) n) :=
  h.cover.toSSet_map_app_surjective (p := TopCat.ofHom p) (op ⦋n⦌)

/-- An invariant cochain with values in a vector space is the pullback of a cochain of the base. -/
theorem exists_descend {M : Type} {n : ℕ} {c : (TopCat.toSSet.obj (TopCat.of E)) _⦋n⦌ → M}
    (hc : ∀ e, c (h.sheetInvolution.map.app _ e) = c e) : ∃ a, a ∘ down (p := p) n = c := by
  refine ⟨fun σ ↦ c (h.surjective_down n σ).choose, funext fun e ↦ ?_⟩
  rcases h.eq_or_eq_of_proj_eq (h.surjective_down n (down n e)).choose_spec with he | he
  · exact congrArg c he
  · exact (congrArg c he).trans (hc e)

/-- The power `wⁿ` of the characteristic class of the double cover is represented by a normalized
cocycle of the base. -/
theorem exists_normalized_power (n : ℕ) : ∃ a : (TopCat.toSSet.obj (TopCat.of B)) _⦋n⦌ → 𝔽,
    IsNormalizedCochain a ∧ simplexCobd _ n a = 0 ∧
      IsEquivariantCobd h.sheetInvolution LinearMap.id
        (a ∘ down (p := p) n + stepPower h.sheetInvolution n) := by
  obtain ⟨a, ha⟩ := h.exists_descend (stepPower_map h.sheetInvolution n)
  have ha₀ : simplexCobd _ n a = 0 := by
    funext σ
    obtain ⟨e, rfl⟩ := h.surjective_down (n + 1) σ
    refine (congrFun (simplexCobd_comp (TopCat.toSSet.map (TopCat.ofHom p)) a) e).symm.trans ?_
    refine (congrFun (congrArg _ ha) e).trans ?_
    refine (congrFun (valueCobd_eq_simplexCobd _) e).symm.trans ?_
    rw [valueCobd_stepPower]
    rfl
  obtain ⟨a', h₁, h₂, h₃⟩ := exists_isNormalizedCochain ha₀
  refine ⟨a', h₁, h₂, ?_⟩
  rw [← ha]
  cases n with
  | zero =>
    have h₄ : a = a' := sub_eq_zero.1 h₃
    rw [h₄]
    exact cochain_add_self _
  | succ n =>
    obtain ⟨b, -, hb⟩ := h₃
    refine ⟨b ∘ down (p := p) n, funext fun e ↦ congrArg b (h.proj_sheetInvolution e), ?_⟩
    refine (valueCobd_eq_simplexCobd _).trans ?_
    refine (simplexCobd_comp (TopCat.toSSet.map (TopCat.ofHom p)) b).trans ?_
    rw [hb]
    refine funext fun e ↦ ?_
    change a _ - a' _ = a' _ + a _
    rw [CharTwo.sub_eq_add, add_comm]

/-- The product of an invariant cochain with values in `𝔽₂` and an invariant element. -/
theorem isEquivariantCobd_smul {K : SSet.{0}} {I : LabelledInvolution K} {M : Type}
    [AddCommGroup M] [Module 𝔽 M] {t : M →ₗ[𝔽] M} {n : ℕ} {a : K _⦋n⦌ → 𝔽}
    (ha : IsEquivariantCobd I LinearMap.id a) {u : M} (hu : t u = u) :
    IsEquivariantCobd I t (fun σ ↦ a σ • u) := by
  cases n with
  | zero =>
    rw [show a = 0 from ha]
    exact funext fun _ ↦ zero_smul 𝔽 u
  | succ n =>
    obtain ⟨w, hw, rfl⟩ := ha
    refine ⟨fun σ ↦ w σ • u, funext fun σ ↦ ?_, valueCobd_const n w u⟩
    change t (w (I.map.app _ σ) • u) = _
    rw [map_smul, hu]
    exact congrArg (· • u) (congrFun hw σ)

omit [MulAction ℤˣ E] [MulAction ℤˣ F] in
/-- A restriction of a class of `W` to the fibre, in terms of the relative cochain complexes. -/
theorem exists_relPullback_eq {s : ℕ} (e : E) {u : FibreCohomology F s}
    (hu : ∃ w, TopCat.singularCohomologyMap (R := ModuleCat.of 𝔽 𝔽) (k := 𝔽)
      (M := ModuleCat.of 𝔽 𝔽) (TopCat.ofHom (fibreMap q e)) s w = u) :
    ∃ w, relPullback 𝔽 (singularAbsoluteMap (fibreMap q e)) s w =
      (absoluteEquiv 𝔽 F s).symm u := by
  obtain ⟨w, rfl⟩ := hu
  obtain ⟨w, rfl⟩ := (absoluteEquiv 𝔽 W s).surjective w
  exact ⟨w, (LinearEquiv.eq_symm_apply _).2 (absoluteEquiv_relPullback _ _ _)⟩

variable [ContinuousConstSMul ℤˣ F] [PathConnectedSpace E]

/-- **Collapse in the columns generated by powers.** -/
theorem columnDegenerates_of_power (e₀ : E) (n : ℕ)
    (hr : ∀ (s : ℕ) (u : FibreCohomology F s), fibreInvolution F s u = u →
      ∃ w, TopCat.singularCohomologyMap (R := ModuleCat.of 𝔽 𝔽) (k := 𝔽)
        (M := ModuleCat.of 𝔽 𝔽) (TopCat.ofHom (fibreMap q e₀)) s w = u)
    (hp : ∀ (s : ℕ), ∀ c ∈ equivariantCocycles h.sheetInvolution (fibreInvolution F s) n,
      ∃ u, fibreInvolution F s u = u ∧ IsEquivariantCobd h.sheetInvolution (fibreInvolution F s)
        (c + powerSmul h.sheetInvolution n u)) :
    (serreTower 𝔽 π).ColumnDegenerates n := by
  refine (columnDegenerates_iff_filteredCochains n).2 fun r m hr₂ x hx ↦ ?_
  rcases lt_or_ge m n with hm | hm
  · have hx₀ := eq_zero_of_vanishesOn_stageSub hm hx.1
    exact ⟨0, fun _ _ ↦ rfl, by rw [hx₀, sub_zero, map_zero]; exact fun _ _ ↦ rfl⟩
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hm
  let x₂ : filteredCochains 𝔽 (singularProj π) 2 n (n + s) := ⟨x, filteredCochains_anti hr₂ hx⟩
  obtain ⟨u, hu, hxu⟩ := hp s _ (h.chartValues_mem (rfl : n + s = n + s) x₂)
  obtain ⟨w, hw⟩ := exists_relPullback_eq e₀ (hr s u hu)
  obtain ⟨z, rfl⟩ := surjective_relClass w
  obtain ⟨a, ha, ha', ha''⟩ := h.exists_normalized_power n
  have ha₁ : IsNormalizedCochain (simplexCobd _ n a) := by
    rw [ha']; exact fun _ _ ↦ rfl
  let y := productElt (k := 𝔽) (π := singularProj π) (rfl : n + s = n + s) ha ha₁ z
  have hy : simplexCobd _ (n + s) y.1 = 0 := 
    (baseProduct_mem_relCocycles (π := singularProj π) (rfl : n + s = n + s) ha' z.2).2
  let y₂ : filteredCochains 𝔽 (singularProj π) 2 n (n + s) :=
    ⟨y.1, y.2.1, by rw [hy]; exact fun _ _ ↦ rfl⟩
  have hv : h.chartValues (s := s) rfl (toOne one_le_two y₂) =
      fun e ↦ a (down (p := p) n e) • u := by
    refine funext fun e ↦ ?_
    refine (congrArg (absoluteEquiv 𝔽 F s) ((h.chartSystem 𝔽).valueClass_baseProduct rfl
      (h.isFibre_fibreMap e₀) e ha ha₁ z)).trans ?_
    rw [hw, map_smul, LinearEquiv.apply_symm_apply]
    rfl
  have key : IsEquivariantCobd h.sheetInvolution (fibreInvolution F s)
      (h.chartValues (s := s) rfl (toOne one_le_two (x₂ - y₂))) := by
    have h₁ := hxu.add (isEquivariantCobd_smul ha'' hu)
    refine cast (congrArg _ ?_) h₁
    rw [map_sub, map_sub, hv]
    refine funext fun e ↦ ?_
    change _ + stepPower _ n e • u + (a (down (p := p) n e) + stepPower _ n e) • u =
      _ - a (down (p := p) n e) • u
    rw [add_smul, sub_eq_add_neg, neg_eq_of_add_eq_zero_left (add_self_eq_zero' _)]
    generalize stepPower _ n e • u = v
    calc _ = h.chartValues (s := s) rfl (toOne one_le_two x₂) e +
        a (down (p := p) n e) • u + (v + v) := by abel
      _ = _ := by rw [add_self_eq_zero', add_zero]
  obtain ⟨v, hv, hxv⟩ := (h.exists_isRelCobd_iff rfl (x₂ - y₂)).2 key
  refine ⟨v, hv, ?_⟩
  have h₁ : simplexCobd _ (n + s) (x - y.1 - v) = 0 := simplexCobd_of_isRelCobd hxv
  have h₂ : simplexCobd _ (n + s) (x - v) = 0 := by
    rw [show x - v = x - y.1 - v + y.1 by abel, map_add, h₁, hy, add_zero]
  rw [h₂]
  exact fun _ _ ↦ rfl

end IsAssociatedBundle

omit [MulAction ℤˣ E] [MulAction ℤˣ F] in
open IsAssociatedBundle in
/-- **Collapse next to zero columns.** The differentials starting in the column `n` vanish if the
columns `m ≥ n + 2` of the second page are zero. -/
theorem columnDegenerates_of_vanish (π : C(W, B)) (n : ℕ) (hv : ∀ m ≥ n + 2, ∀ s : ℕ,
    Subsingleton (((serreTower 𝔽 π).spectralSequence.page 2).X ((m : ℤ), (s : ℤ)))) :
    (serreTower 𝔽 π).ColumnDegenerates n := by
  refine (columnDegenerates_iff_filteredCochains n).2 fun r m hr₂ x hx ↦ ?_
  have hdd : simplexCobd _ (m + 1) (simplexCobd _ m x) = 0 := simplexCobd_simplexCobd x
  rcases lt_or_ge (m + 1) (n + r) with hm | hm
  · refine ⟨0, fun _ _ ↦ rfl, ?_⟩
    rw [sub_zero, eq_zero_of_vanishesOn_stageSub hm hx.2]
    exact fun _ _ ↦ rfl
  obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le hm
  let x₂ : filteredCochains 𝔽 (singularProj π) 2 (n + r) (m + 1) :=
    ⟨simplexCobd _ m x, hx.2, by rw [hdd]; exact fun _ _ ↦ rfl⟩
  have := hv (n + r) (by omega) s
  obtain ⟨y, hy, w, hw, hwy⟩ := (filteredPageClass_eq_zero_iff 𝔽 (singularProj π) 2 one_le_two
    (n + r) s (m + 1) hs.symm x₂).1 (Subsingleton.elim _ _)
  refine ⟨w, hw.mono (stageSub_mono (by omega)), ?_⟩
  rw [map_sub, hwy]
  change VanishesOn _ (simplexCobd _ m x - (simplexCobd _ m x - y))
  rwa [sub_sub_cancel]

end TopComb.WreathSquareSpectral
