module

public import TopComb.BorelCech.FiniteGroups
public import TopComb.CechBorel.ProjectiveReduction

/-!
# The Bockstein operation mod `p` and equivariant classes

* `Cech.modBockstein`: the Bockstein operation `β : Ȟⁿ(X, A; ℤ_p) → Ȟⁿ⁺¹(X, A; ℤ_p)`, the connecting
  map of `0 → ℤ → ℤ → ℤ_p → 0` followed by the reduction mod `p`.
* `CechBorel.exists_toCech_eq_modBockstein`: if `a ∈ Ȟⁿ(X; ℤ_p)` is the restriction to the fibre of
  an equivariant class, then so is `β(a)`.

For the second statement the equivariant class is regarded as a class of the space `EG ×_G X`, where
`β` is defined, and `β` is natural for the inclusion `X → EG ×_G X` of a fibre.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits TopComb.Smith

namespace TopComb

universe u

namespace Cech

variable (p : ℕ) [Fact p.Prime] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- **The Bockstein map `Ȟⁿ(X, A; ℤ_p) → Ȟⁿ⁺¹(X, A; ℤ)` is natural.** -/
theorem bockstein_naturality {f : X → Y} (hf : Continuous f) {A : Set X} {B : Set Y}
    (hAB : A ⊆ f ⁻¹' B) (n : ℕ) :
    cohomologyMap .rel (modCoeff.{u} p) n hf (fun _ : PUnit.{1} => fun _ => rfl) hAB ≫
        bockstein p .rel A n =
      bockstein p .rel B n ≫
        cohomologyMap .rel intCoeff.{u} (n + 1) hf (fun _ : PUnit.{1} => fun _ => rfl) hAB := by
  refine cohomology_hom_ext fun 𝒰 => ?_
  have hp := GCovering.isProjectionAlong_comapProjection (G := PUnit.{1}) hf (fun _ _ => rfl) 𝒰
  have h : ∀ (Z : Type u) [TopologicalSpace Z] (C : Set Z) (𝒱 : GCovering PUnit.{1} Z),
      toCohomology .rel C (modCoeff.{u} p) n 𝒱 ≫ bockstein p .rel C n =
        nerveBockstein p 𝒱.nerve (𝒱.subnerve .rel C) n ≫
          toCohomology .rel C intCoeff.{u} (n + 1) 𝒱 := fun Z _ C 𝒱 => ι_colimMap _ _
  rw [toCohomology_comp_cohomologyMap_assoc hf (fun _ _ => rfl) hp, h, reassoc_of% (h Y B 𝒰),
    toCohomology_comp_cohomologyMap hf (fun _ _ => rfl) hp, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ _) (nerveBockstein_naturality p _ n)

/-- **The Bockstein operation** `β : Ȟⁿ(X, A; ℤ_p) → Ȟⁿ⁺¹(X, A; ℤ_p)`: the connecting map of the
coefficient sequence `0 → ℤ → ℤ → ℤ_p → 0`, followed by the reduction `ℤ → ℤ_p`. -/
def modBockstein (A : Set X) (n : ℕ) : cohomology PUnit.{1} X A (fieldCoeff.{0, u} (ZMod p)) n →+
    cohomology PUnit.{1} X A (fieldCoeff.{0, u} (ZMod p)) (n + 1) :=
  (reduceHom p A (n + 1)).comp ((bockstein p .rel A n).hom ∘ₗ
    (modCohomologyIso (G := PUnit.{1}) p .rel A n).hom.hom).toAddMonoidHom

/-- **Reduction mod `p` is natural**, for pairs. -/
theorem reduceHom_cohomologyMap {f : X → Y} (hf : Continuous f) {A : Set X} {B : Set Y}
    (hAB : A ⊆ f ⁻¹' B) (n : ℕ) (x : cohomology PUnit.{1} Y B intCoeff.{u} n) :
    reduceHom p A n ((cohomologyMap .rel intCoeff.{u} n hf (fun _ _ => rfl) hAB).hom x) =
      (cohomologyMap .rel (fieldCoeff.{0, u} (ZMod p)) n hf (fun _ _ => rfl) hAB).hom
        (reduceHom p B n x) := by
  have h1 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (cohomologyMap_comp_coefficientMap (G := PUnit.{1}) (k := .rel) (A := A) (B := B) (n := n)
      (g := reductionCoeff.{u} p) hf (fun _ _ => rfl) hAB)) x
  have h2 := ConcreteCategory.congr_hom (modCohomologyIso_naturality (G := PUnit.{1}) p
    (k := .rel) (A := A) (B := B) (n := n) hf (fun _ _ => rfl) hAB) (reduceHom p B n x)
  have h3 : (modCohomologyIso (G := PUnit.{1}) p .rel B n).hom (reduceHom p B n x) =
      (coefficientMap .rel B (reductionCoeff.{u} p) n).hom x :=
    ConcreteCategory.congr_hom (modCohomologyIso (G := PUnit.{1}) p .rel B n).inv_hom_id _
  have h4 := h2.trans ((congrArg (fun z => (cohomologyMap .rel (modCoeff.{u} p) n hf
    (fun _ _ => rfl) hAB).hom z) h3).trans h1.symm)
  exact (congrArg (fun z => (modCohomologyIso (G := PUnit.{1}) p .rel A n).inv z)
    h4.symm).trans (ConcreteCategory.congr_hom
      (modCohomologyIso (G := PUnit.{1}) p .rel A n).hom_inv_id _)

/-- **The Bockstein operation is natural.** -/
theorem modBockstein_cohomologyMap {f : X → Y} (hf : Continuous f) {A : Set X} {B : Set Y}
    (hAB : A ⊆ f ⁻¹' B) (n : ℕ) (x : cohomology PUnit.{1} Y B (fieldCoeff.{0, u} (ZMod p)) n) :
    modBockstein p A n
        ((cohomologyMap .rel (fieldCoeff.{0, u} (ZMod p)) n hf (fun _ _ => rfl) hAB).hom x) =
      (cohomologyMap .rel (fieldCoeff.{0, u} (ZMod p)) (n + 1) hf (fun _ _ => rfl) hAB).hom
        (modBockstein p B n x) := by
  have h1 := ConcreteCategory.congr_hom (modCohomologyIso_naturality (G := PUnit.{1}) p
    (k := .rel) (A := A) (B := B) (n := n) hf (fun _ _ => rfl) hAB) x
  have h2 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (bockstein_naturality p hf hAB n))
    ((modCohomologyIso (G := PUnit.{1}) p .rel B n).hom.hom x)
  exact (congrArg (fun z => reduceHom p A (n + 1) ((bockstein p .rel A n).hom z)) h1).trans
    ((congrArg (reduceHom p A (n + 1)) h2).trans (reduceHom_cohomologyMap p hf hAB _ _))

end Cech

namespace CechBorel

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] {X : Type} [TopologicalSpace X] [T2Space X]
  [ParacompactSpace X] [MulAction G X] [ContinuousConstSMul G X]

/-- **The Bockstein operation of a class that lifts to an equivariant class lifts.** -/
theorem exists_toCech_eq_modBockstein [Finite G] {n : ℕ} (α : HG.{0} p G (∅ : Set X) n) :
    ∃ β : HG.{0} p G (∅ : Set X) (n + 1), (toCech (G := G) (∅ : Set X) (Fp.{0} p) (n + 1)).hom β =
      Cech.modBockstein p ∅ n ((toCech (G := G) (∅ : Set X) (Fp.{0} p) n).hom α) := by
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  refine ⟨(BorelCech.comparison isClosed_empty BorelCech.invariant_empty (Fp.{0} p) (n + 1)).symm
    (Cech.modBockstein p _ n
      (BorelCech.comparison isClosed_empty BorelCech.invariant_empty (Fp.{0} p) n α)), ?_⟩
  rw [← BorelCech.fibreMap_comparison isClosed_empty BorelCech.invariant_empty,
    LinearEquiv.apply_symm_apply,
    ← BorelCech.fibreMap_comparison isClosed_empty BorelCech.invariant_empty]
  exact (Cech.modBockstein_cohomologyMap p _ _ n _).symm

end CechBorel

end TopComb
