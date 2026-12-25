module

public import TopComb.WreathSquareSpectral.TwistedPages
public import TopComb.SerreSecondPageNatural.BaseModule

/-!
# The operation of the characteristic class on the second page

Let `π : W → B` be the bundle with fibre `F` associated with a principal double cover `p : E → B`
with characteristic class `w = w₁(p) ∈ H¹(B; 𝔽₂)`. The cohomology of `B` acts on the pages of the
Serre spectral sequence (`TopComb.baseAction`). For an invariant class `u` of the fibre,
`w · (wⁿ u) = w^{n+1} u` and `wᵐ · (wⁿ u) = w^{m+n} u` in `E₂`
(`TopComb.WreathSquareSpectral.IsAssociatedBundle.baseAction_w₁_powerClass`,
`TopComb.WreathSquareSpectral.IsAssociatedBundle.baseAction_mono_powerClass`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite Simplicial SSet TauCeti Module

namespace TopComb.WreathSquareSpectral

open Height (H Sing)
open Steenrod (firstVertex firstVertex_zero)
open Height.DoubleCover (w₁ chosenLabel parity parity_lift)

local notation "𝔽" => ZMod 2

local notation "kk" => ModuleCat.of (ZMod 2) (ZMod 2)

/-- The back face of codimension one. -/
theorem simplexBack_one {K : SSet.{0}} {n : ℕ} (σ : K _⦋n + 1⦌) :
    simplexBack 1 n (by omega) σ = K.δ 0 σ := by
  refine (map_map_eq_map (SimplexCategory.subinterval_comp_δ_of_le 0 (Nat.zero_le _)
    (zero_add n).le) σ).symm.trans ?_
  rw [SimplexCategory.subinterval_zero_eq_id, op_id, Functor.map_id_apply]
  rfl

/-- The label difference of a simplex is the one of its front edge. -/
theorem step_simplexFront {K : SSet.{0}} (I : Steenrod.LabelledInvolution K) {n : ℕ}
    (σ : K _⦋n + 1⦌) : I.step (simplexFront 1 (by omega) σ) = I.step σ := by
  have h₁ : K.δ 0 (simplexFront 1 (by omega) σ) = simplexFront 0 (by omega) (K.δ 0 σ) :=
    map_map_eq (SimplexCategory.δ_comp_subinterval_zero (p := 0) (n := n) 0 0 rfl
      (by omega)) σ
  have h₂ : firstVertex (simplexFront 1 (by omega) σ) = firstVertex σ :=
    map_map_eq_map (Steenrod.vtx_comp _ rfl) σ
  have h₃ : firstVertex (K.δ 0 (simplexFront 1 (by omega) σ)) = firstVertex (K.δ 0 σ) := by
    rw [h₁]
    exact map_map_eq_map (Steenrod.vtx_comp _ rfl) (K.δ 0 σ)
  exact congrArg₂ (fun v w ↦ I.label v + I.label w) h₂ h₃

namespace IsAssociatedBundle

variable {E B F W : Type} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace F]
  [TopologicalSpace W] [MulAction ℤˣ E] [MulAction ℤˣ F]
  {p : C(E, B)} {q : C(E × F, W)} {π : C(W, B)} (h : IsAssociatedBundle ℤˣ p q π)

/-- The cocycle of the sheet changes along the paths of the base. -/
def sheetChange : (Sing B) _⦋1⦌ → 𝔽 := parity h.cover (chosenLabel h.cover)

theorem sheetChange_down (e : (Sing E) _⦋1⦌) :
    h.sheetChange (down (p := p) 1 e) = h.sheetInvolution.step e := by
  refine (parity_lift h.cover (chosenLabel h.cover) e).trans ?_
  have h₀ : Height.DoubleCover.vertexAt (firstVertex e) 0 = Height.DoubleCover.vertexAt e 0 :=
    Height.DoubleCover.vertexAt_face e (Steenrod.vtx _) 0
  have h₁ : Height.DoubleCover.vertexAt (firstVertex ((Sing E).δ 0 e)) 0 =
      Height.DoubleCover.vertexAt e 1 :=
    (Height.DoubleCover.vertexAt_face _ (Steenrod.vtx _) 0).trans
      (Height.DoubleCover.vertexAt_face e (SimplexCategory.δ 0) 0)
  change _ = (chosenLabel h.cover).value (Height.DoubleCover.vertexAt (firstVertex e) 0) +
    (chosenLabel h.cover).value (Height.DoubleCover.vertexAt (firstVertex ((Sing E).δ 0 e)) 0)
  rw [h₀, h₁, CharTwo.sub_eq_add, add_comm]

theorem isNormalizedValue_sheetChange : IsNormalizedValue (M := kk) h.sheetChange := by
  intro σ hσ
  rw [SSet.degenerate_eq_iUnion_range_σ, Set.mem_iUnion] at hσ
  obtain ⟨i, v, rfl⟩ := hσ
  obtain ⟨v, rfl⟩ := h.surjective_down 0 v
  have hv : (SimplicialObject.σ (Sing B) i) (down (p := p) 0 v) =
      down (p := p) 1 ((SimplicialObject.σ (Sing E) i) v) :=
    (NatTrans.naturality_apply (TopCat.toSSet.map (TopCat.ofHom p)) _ v).symm
  rw [hv, sheetChange_down, Steenrod.LabelledInvolution.step]
  have h₁ : firstVertex ((SimplicialObject.σ (Sing E) i) v) = firstVertex v :=
    map_map_eq_map (Steenrod.vtx_comp _ (Subsingleton.elim (α := Fin 1) _ _)) v
  have h₂ : (SimplicialObject.δ (Sing E) 0 ((SimplicialObject.σ (Sing E) i) v)) = v := by
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact ConcreteCategory.congr_hom (SimplicialObject.δ_comp_σ_self (Sing E) (i := 0)) v
  rw [h₁, h₂]
  exact add_self_eq_zero' _

theorem moduleValues_parityCochain : moduleValues (Sing B) kk 1
    (Height.DoubleCover.parityCochain h.cover (chosenLabel h.cover)) = h.sheetChange :=
  (moduleValues_eq _).trans ((Height.valC (Sing B) 1).apply_symm_apply _)

theorem moduleCobd_sheetChange : moduleCobd (Sing B) kk 1 h.sheetChange = 0 := by
  rw [← moduleValues_parityCochain, ← moduleValues_d]
  exact (congrArg _ (Height.DoubleCover.parity_closed h.cover _)).trans (map_zero _)

/-- The normalized cocycle of the sheet changes. -/
def sheetCocycle : normalizedCocycles (Sing B) kk 1 :=
  ⟨h.sheetChange, h.isNormalizedValue_sheetChange, h.moduleCobd_sheetChange⟩

theorem normalizedClass_sheetCocycle : normalizedClass (Sing B) kk 1 h.sheetCocycle =
    w₁ h.cover := by
  refine kerClass_congr ((LinearEquiv.symm_apply_eq _).2 ?_) _
  exact h.moduleValues_parityCochain.symm

variable [ContinuousConstSMul ℤˣ F] [PathConnectedSpace E]

/-- **The operation of the characteristic class**: `w · (wⁿ u) = w^{n+1} u`. -/
theorem baseAction_w₁_powerClass {n R : ℕ} (hR : 1 + n = R) (s : ℕ)
    (u : fixedPart (fibreInvolution F s)) :
    baseAction 𝔽 (singularProj π) 2 le_rfl hR s (w₁ h.cover) (h.powerClass n s u) =
      h.powerClass R s u := by
  obtain rfl : R = n + 1 := by omega
  obtain ⟨x, hx⟩ := surjective_filteredPageClass 𝔽 (singularProj π) 2 one_le_two n s _ rfl
    (h.powerClass n s u)
  have h₁ : h.equivariantClass s n ⟨_, h.chartValues_mem rfl x⟩ =
      h.equivariantClass s n (h.powerCocycle n s u) := by
    rw [← h.pageEquiv_filteredPageClass rfl x, hx]
    exact LinearEquiv.apply_symm_apply _ _
  have h₂ : IsEquivariantCobd h.sheetInvolution (fibreInvolution F s)
      (h.chartValues rfl (toOne one_le_two x) + powerSmul h.sheetInvolution n u.1) := by
    refine (h.equivariantClass_eq_zero_iff (⟨_, h.chartValues_mem rfl x⟩ +
      h.powerCocycle n s u)).1 ?_
    rw [map_add, h₁]
    exact add_self_eq_zero' _
  rw [← hx, ← h.normalizedClass_sheetCocycle, baseAction_filteredPageClass 2 le_rfl hR rfl
    (rfl : 1 + (n + s) = _) (by omega) h.sheetCocycle x]
  refine (LinearEquiv.eq_symm_apply _).2 ?_
  rw [h.pageEquiv_filteredPageClass]
  refine eq_of_add_eq_zero' ((map_add (h.equivariantClass s (n + 1)) _ _).symm.trans ?_)
  refine (h.equivariantClass_eq_zero_iff _).2 (cast (congrArg _ ?_) h₂.stepMul)
  rw [map_add, ← powerSmul_succ]
  refine congrArg (· + powerSmul h.sheetInvolution (n + 1) u.1) (funext fun e ↦ ?_)
  refine Eq.symm ((congrArg (absoluteEquiv 𝔽 F s) ((h.chartSystem 𝔽).valueClass_baseAction hR rfl
      (rfl : 1 + (n + s) = _) (by omega) e h.sheetCocycle (toOne one_le_two x))).trans ?_)
  rw [map_smul]
  refine congrArg₂ (fun (r : 𝔽) v ↦ r • v) ?_ ?_
  · refine (congrArg h.sheetChange (simplexFront_app (TopCat.toSSet.map (TopCat.ofHom p)) 1
      (by omega) e)).trans ((h.sheetChange_down _).trans ?_)
    exact step_simplexFront _ e
  · exact congrArg (fun σ ↦ absoluteEquiv 𝔽 F s ((h.chart σ).valueClass rfl
      (toOne one_le_two x))) (simplexBack_one e)

/-- **The operation of the powers**: `wᵐ · (wⁿ u) = w^{m+n} u`. -/
theorem baseAction_mono_powerClass {m n R : ℕ} (hR : m + n = R) (s : ℕ)
    (u : fixedPart (fibreInvolution F s)) :
    baseAction 𝔽 (singularProj π) 2 le_rfl hR s (Height.mono (w₁ h.cover) m)
      (h.powerClass n s u) = h.powerClass R s u := by
  induction m generalizing R with
  | zero =>
    obtain rfl : n = R := by omega
    exact (congrArg (fun a ↦ baseAction 𝔽 (singularProj π) 2 le_rfl hR s a (h.powerClass n s u))
      (TopCat.singularCohomologyZeroOne_def (k := 𝔽) (TopCat.of B))).trans
        (baseAction_one 2 le_rfl (h.powerClass n s u))
  | succ m ih =>
    rw [Height.mono_succ]
    refine (baseAction_singularCup 2 le_rfl (by omega) (rfl : m + n = _) hR (w₁ h.cover)
      (Height.mono (w₁ h.cover) m) _).trans ?_
    rw [ih rfl, h.baseAction_w₁_powerClass]

end IsAssociatedBundle

end TopComb.WreathSquareSpectral
