module

public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.Basic
public import TopComb.SerreSecondPageNatural.CosimplicialNormalization
public import Mathlib.AlgebraicTopology.SimplicialSet.Degenerate
import all TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.Basic

/-!
# Normalized cochains with local coefficients

Let `L` be a system of local coefficients on a space `Y`. A singular cochain of `Y` with values in
`L` is normalized if it vanishes on the degenerate simplices. The cohomology `Hᵖ(Y; L)` is the
quotient of the normalized cocycles of degree `p` by the coboundaries of the normalized cochains
(`TopComb.surjective_localClass`, `TopComb.localClass_eq_zero_iff`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite Simplicial AlgebraicTopology TauCeti TauCeti.LocalCoefficientSystem

namespace TopComb

variable {k : Type} [CommRing k] {Y : TopCat.{0}} (L : LocalCoefficientSystem.{0, 0, 0} k Y)

/-- A cochain with values in a system of local coefficients vanishes on the degenerate simplices. -/
def IsNormalizedLocal {p : ℕ} (c : (cochainComplex L).X p) : Prop :=
  ∀ σ ∈ (TopCat.toSSet.obj Y).degenerate p, cochainComplexEval L p σ c = 0

private theorem isNormalizedLocal_iff {p : ℕ} (c : (cochainComplex L).X p) :
    IsNormalizedLocal L c ↔ IsConormal (cochains L) (show (cochains L).obj ⦋p⦌ from c) := by
  cases p with
  | zero =>
    refine ⟨fun _ ↦ trivial, fun _ σ hσ ↦ ?_⟩
    rw [SSet.degenerate_zero] at hσ
    exact hσ.elim
  | succ p =>
    have h (i : Fin (p + 1)) (τ : (TopCat.toSSet.obj Y) _⦋p⦌) :
        cochainsEval L τ ((cochains L).σ i (show (cochains L).obj ⦋p + 1⦌ from c)) =
          L.map (inv (vertexTransport (SimplexCategory.σ i).op τ))
            (cochainComplexEval L (p + 1) ((TopCat.toSSet.obj Y).σ i τ) c) :=
      cochains_map_eval L (SimplexCategory.σ i) _ τ
    refine Iff.trans ⟨fun H i ↦ ?_, fun H σ hσ ↦ ?_⟩ (isConormal_succ _).symm
    · refine cochains_ext L fun τ ↦ ((h i τ).trans (congrArg _ (H _ ?_))).trans
        ((map_zero _).trans (map_zero _).symm)
      exact SSet.σ_mem_degenerate _ i τ
    · rw [SSet.degenerate_eq_iUnion_range_σ, Set.mem_iUnion] at hσ
      obtain ⟨i, τ, rfl⟩ := hσ
      have h₁ := (h i τ).symm.trans ((congrArg (cochainsEval L τ) (H i)).trans (map_zero _))
      exact (ModuleCat.mono_iff_injective
        (L.map (inv (vertexTransport (SimplexCategory.σ i).op τ)))).1 inferInstance
          (h₁.trans (map_zero _).symm)

private theorem cochainComplex_d_eq {p : ℕ} (c : (cochainComplex L).X p) :
    (cochainComplex L).d p (p + 1) c =
      AlternatingCofaceMapComplex.objD (cochains L) p (show (cochains L).obj ⦋p⦌ from c) :=
  ConcreteCategory.congr_hom (CochainComplex.of_d _ _ _) c

/-- The normalized cocycles with values in a system of local coefficients. -/
def localCocycles (p : ℕ) : Submodule k ((cochainComplex L).X p) where
  carrier := {c | IsNormalizedLocal L c ∧ (cochainComplex L).d p (p + 1) c = 0}
  add_mem' h h' := ⟨fun σ hσ ↦ by rw [map_add, h.1 σ hσ, h'.1 σ hσ, add_zero],
    by rw [map_add, h.2, h'.2, add_zero]⟩
  zero_mem' := ⟨fun _ _ ↦ map_zero _, map_zero _⟩
  smul_mem' r c h := ⟨fun σ hσ ↦ by rw [map_smul, h.1 σ hσ, smul_zero],
    by rw [map_smul, h.2, smul_zero]⟩

/-- The class in `Hᵖ(Y; L)` of a normalized cocycle. -/
def localClass (p : ℕ) : localCocycles L p →ₗ[k] cohomology L p where
  toFun c := kerClass c.1 c.2.2
  map_add' c c' := kerClass_add c.2.2 c'.2.2 (c + c').2.2
  map_smul' r c := kerClass_smul r c.2.2 (r • c).2.2

/-- Every class is the class of a normalized cocycle. -/
theorem surjective_localClass (p : ℕ) : Function.Surjective (localClass L p) := by
  intro u
  obtain ⟨c, hc, rfl⟩ := exists_kerClass u
  cases p with
  | zero => exact ⟨⟨c, (isNormalizedLocal_iff L c).2 trivial, hc⟩, rfl⟩
  | succ p =>
    obtain ⟨y, hy, hy', w, hw⟩ := exists_normalized_sub_eq (cochains L)
      (x := c) ((cochainComplex_d_eq L c).symm.trans hc)
    refine ⟨⟨y, (isNormalizedLocal_iff L y).2 hy, (cochainComplex_d_eq L y).trans hy'⟩, ?_⟩
    exact (kerClass_eq_iff _ _).2 ⟨w, (cochainComplex_d_eq L w).trans hw⟩

/-- The class of a normalized cocycle of positive degree is zero if and only if the cocycle is the
coboundary of a normalized cochain. -/
theorem localClass_eq_zero_iff {p : ℕ} (c : localCocycles L (p + 1)) : localClass L (p + 1) c = 0 ↔
    ∃ b, IsNormalizedLocal L b ∧ (cochainComplex L).d p (p + 1) b = c.1 := by
  refine (kerClass_eq_zero_iff _ _).trans ⟨?_, fun ⟨b, _, hb⟩ ↦ ⟨b, hb⟩⟩
  rintro ⟨w, hw⟩
  obtain ⟨v, hv, hv'⟩ := exists_normalized_objD_eq (cochains L)
    ((isNormalizedLocal_iff L c.1).1 c.2.1) ((cochainComplex_d_eq L w).symm.trans hw)
  exact ⟨v, (isNormalizedLocal_iff L v).2 hv, (cochainComplex_d_eq L v).trans hv'⟩

/-- The class of a cocycle of degree zero is zero if and only if the cocycle is zero. -/
theorem localClass_zero_eq_zero_iff (c : localCocycles L 0) : localClass L 0 c = 0 ↔ c = 0 := by
  refine (kerClass_eq_zero_iff _ _).trans ⟨?_, ?_⟩
  · rintro ⟨w, hw⟩
    rw [(cochainComplex L).shape _ _ (by simp)] at hw
    exact Subtype.ext hw.symm
  · rintro rfl
    exact ⟨0, map_zero _⟩

variable {L} {L' : LocalCoefficientSystem.{0, 0, 0} k Y} (η : L ⟶ L')

/-- The image of a normalized cocycle under a homomorphism of the coefficients. -/
def localCocyclesMap (p : ℕ) (c : localCocycles L p) : localCocycles L' p :=
  ⟨(cochainComplexCoefficientMap η).f p c.1, fun σ hσ ↦
    (cochainComplexCoefficientMap_eval η p c.1 σ).trans
      ((congrArg _ (c.2.1 σ hσ)).trans (map_zero _)),
    d_f_eq_zero _ c.2.2⟩

/-- The class of a normalized cocycle is natural in the coefficients. -/
theorem cohomologyCoefficientMap_localClass {p : ℕ} (c : localCocycles L p) :
    cohomologyCoefficientMap η p (localClass L p c) =
      localClass L' p (localCocyclesMap η p c) :=
  homologyMap_kerClass _ _ _

end TopComb
