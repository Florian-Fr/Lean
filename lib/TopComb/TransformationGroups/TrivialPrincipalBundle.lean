module

public import TopComb.TransformationGroups.CylinderBundle
public import TopComb.TransformationGroups.StructureReduction

/-!
# The trivial principal bundle

* `TopComb.TrivialPrincipal N Y`: the product `N × Y`, `N` acting by left translation of the first
  factor, a principal `N`-bundle over `Y` (`TopComb.TrivialPrincipal.hasEquivariantCharts`).
-/

@[expose] public section

noncomputable section

open Set Function MulAction Topology

namespace TopComb

/-- **The trivial principal `N`-bundle `N × Y → Y`**, `N` acting by left translation on the first
factor. -/
def TrivialPrincipal (N Y : Type*) : Type _ := N × Y

namespace TrivialPrincipal

variable {N Y : Type*}

instance [TopologicalSpace N] [TopologicalSpace Y] : TopologicalSpace (TrivialPrincipal N Y) :=
  inferInstanceAs (TopologicalSpace (N × Y))

instance [TopologicalSpace N] [TopologicalSpace Y] [T2Space N] [T2Space Y] :
    T2Space (TrivialPrincipal N Y) :=
  inferInstanceAs (T2Space (N × Y))

instance [Group N] : MulAction N (TrivialPrincipal N Y) :=
  prodFstMulAction N N Y

instance [Group N] [TopologicalSpace N] [TopologicalSpace Y] [ContinuousMul N] :
    ContinuousSMul N (TrivialPrincipal N Y) :=
  continuousSMul_prodFst (G := N) (X := N) (U := Y)

/-- The projection `N × Y → Y`. -/
def proj (p : TrivialPrincipal N Y) : Y :=
  Prod.snd (α := N) p

variable [TopologicalSpace N] [TopologicalSpace Y]

/-- The identification `N × Y ≅ TrivialPrincipal N Y`. -/
def homeomorph : N × Y ≃ₜ TrivialPrincipal N Y :=
  Homeomorph.refl _

theorem continuous_proj : Continuous (proj : TrivialPrincipal N Y → Y) :=
  continuous_snd

theorem homeomorph_mul [Group N] (k k' : N) (y : Y) :
    homeomorph (k * k', y) = k • homeomorph (k', y) :=
  rfl

theorem proj_homeomorph (k : N) (y : Y) : proj (homeomorph (k, y)) = y :=
  rfl

/-- **`N × Y → Y` is a principal `N`-bundle.** -/
theorem hasEquivariantCharts [Group N] [IsTopologicalGroup N] :
    HasEquivariantCharts N (proj : TrivialPrincipal N Y → Y) := by
  have hfree : ∀ (k : N) (x : TrivialPrincipal N Y), k • x = x → k = 1 := fun k x h =>
    mul_eq_right.1 (congrArg (Prod.fst (α := N) (β := Y)) h)
  refine hasEquivariantCharts_of_localSection continuous_snd (fun _ _ => rfl)
    (fun x y h => ⟨Prod.fst (α := N) y * (Prod.fst (α := N) x)⁻¹,
      Prod.ext (inv_mul_cancel_right _ _) h⟩) hfree ?_
    fun b => ⟨univ, isOpen_univ, mem_univ b, fun u => homeomorph (1, (u : Y)),
      continuous_const.prodMk continuous_subtype_val, fun _ => rfl⟩
  have he : translationFunction (G := N) (E := TrivialPrincipal N Y) =
      fun z : translationDomain N (TrivialPrincipal N Y) =>
      Prod.fst (α := N) (z : TrivialPrincipal N Y × TrivialPrincipal N Y).2 *
        (Prod.fst (α := N) (z : TrivialPrincipal N Y × TrivialPrincipal N Y).1)⁻¹ := by
    funext z
    refine translationFunction_eq hfree ?_
    obtain ⟨⟨x, y⟩, g, hg⟩ := z
    have hx : Prod.snd (α := N) (g • x) = Prod.snd (α := N) x := rfl
    have hy := congrArg (Prod.snd (α := N) (β := Y)) hg
    exact Prod.ext (inv_mul_cancel_right _ _) (hy.symm.trans hx).symm
  rw [he]
  have hf : Continuous fun p : TrivialPrincipal N Y => Prod.fst (α := N) (β := Y) p :=
    continuous_fst
  have hv : Continuous fun z : translationDomain N (TrivialPrincipal N Y) =>
      (z : TrivialPrincipal N Y × TrivialPrincipal N Y) := continuous_subtype_val
  exact (hf.comp (continuous_snd.comp hv)).mul (hf.comp (continuous_fst.comp hv)).inv

end TrivialPrincipal

end TopComb
