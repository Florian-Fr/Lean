module

public import TauCeti.RepresentationTheory.Compact.PeterWeyl
public import TauCeti.RepresentationTheory.Irreducible
public import TauCeti.RepresentationTheory.Compact.Semisimple
public import TauCeti.RepresentationTheory.Compact.UnitaryModel
public import TauCeti.RingTheory.Semisimple.IsotypicTensor
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RepresentationTheory.Intertwining
public import Mathlib.RepresentationTheory.Subrepresentation

/-!
# The isotypic decomposition of a representation of a compact group

Let `V_j` be a skeleton of the irreducible unitary representations of the compact group `G` and let
`ρ` be a finite-dimensional continuous complex representation of `G` on `W`. Evaluation
`f ⊗ v ↦ f v` is an isomorphism `⨁_j Hom_G(V_j, W) ⊗ V_j ≅ W`
(`Representation.bijective_isotypicSum`), and only finitely many of the spaces `Hom_G(V_j, W)` are
nonzero (`Representation.finite_nontrivial_intertwiningMap`). This is the fibrewise statement in
the isotypic decomposition of `G`-vector bundles (T. tom Dieck, *Transformation Groups*,
de Gruyter, 1987, I.(9.5)); the algebra is `TauCeti.directSumIsotypicTensorEquiv`.
-/

@[expose] public section

noncomputable section

open Function TauCeti
open scoped TensorProduct MonoidAlgebra

namespace Representation

variable {𝕜 : Type*} [Field 𝕜] {G : Type*} [Monoid G] {V W : Type*} [AddCommGroup V] [Module 𝕜 V]
  [AddCommGroup W] [Module 𝕜 W]

/-- Evaluation `Hom_G(V, W) ⊗ V → W`, `f ⊗ v ↦ f v`. -/
def homEval (σ : Representation 𝕜 G V) (ρ : Representation 𝕜 G W) :
    IntertwiningMap σ ρ ⊗[𝕜] V →ₗ[𝕜] W :=
  TensorProduct.lift
    { toFun := fun f => f.toLinearMap
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

@[simp]
theorem homEval_tmul (σ : Representation 𝕜 G V) (ρ : Representation 𝕜 G W)
    (f : IntertwiningMap σ ρ) (v : V) : homEval σ ρ (f ⊗ₜ[𝕜] v) = f v :=
  rfl

/-- Evaluation is equivariant for the action of `G` on the factor `V`. -/
theorem homEval_lTensor (σ : Representation 𝕜 G V) (ρ : Representation 𝕜 G W) (g : G)
    (t : IntertwiningMap σ ρ ⊗[𝕜] V) :
    homEval σ ρ (LinearMap.lTensor _ (σ g) t) = ρ g (homEval σ ρ t) := by
  induction t using TensorProduct.inductionOn with
  | tmul f v => simpa using f.isIntertwining _ _ g v
  | add s t hs ht => simp only [map_add, hs, ht]

variable {J : Type*} {S : J → Type*} [∀ j, AddCommGroup (S j)] [∀ j, Module 𝕜 (S j)]

/-- The sum of the evaluation maps, `⨁_j Hom_G(V_j, W) ⊗ V_j → W`. -/
def isotypicSum [DecidableEq J] (σ : ∀ j, Representation 𝕜 G (S j)) (ρ : Representation 𝕜 G W) :
    (Π₀ j, IntertwiningMap (σ j) ρ ⊗[𝕜] S j) →ₗ[𝕜] W :=
  DFinsupp.lsum ℕ fun j => homEval (σ j) ρ

theorem isotypicSum_single [DecidableEq J] (σ : ∀ j, Representation 𝕜 G (S j))
    (ρ : Representation 𝕜 G W) (j : J) (t : IntertwiningMap (σ j) ρ ⊗[𝕜] S j) :
    isotypicSum σ ρ (DFinsupp.single j t) = homEval (σ j) ρ t := by
  simp [isotypicSum]

/-- The sum of the evaluation maps over a finite set containing the support. -/
theorem isotypicSum_eq_sum [DecidableEq J] (σ : ∀ j, Representation 𝕜 G (S j))
    (ρ : Representation 𝕜 G W) (a : Π₀ j, IntertwiningMap (σ j) ρ ⊗[𝕜] S j) (s : Finset J)
    (hs : ∀ j ∉ s, a j = 0) : isotypicSum σ ρ a = ∑ j ∈ s, homEval (σ j) ρ (a j) := by
  classical
  have h : a = ∑ j ∈ s, DFinsupp.single j (a j) := by
    ext1 i
    rw [DFinsupp.finsetSum_apply]
    by_cases hi : i ∈ s
    · rw [Finset.sum_eq_single_of_mem i hi fun j _ hj => DFinsupp.single_eq_of_ne hj.symm,
        DFinsupp.single_eq_same]
    · rw [hs i hi, Finset.sum_eq_zero fun j hj =>
        DFinsupp.single_eq_of_ne (ne_of_mem_of_not_mem hj hi).symm]
  conv_lhs => rw [h]
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => isotypicSum_single σ ρ j _

/-- The sum of the evaluation maps is equivariant for the action of `G` on the factors `V_j`. -/
theorem isotypicSum_mapRange [DecidableEq J] (σ : ∀ j, Representation 𝕜 G (S j))
    (ρ : Representation 𝕜 G W) (g : G) (a : Π₀ j, IntertwiningMap (σ j) ρ ⊗[𝕜] S j) :
    isotypicSum σ ρ (DFinsupp.mapRange.linearMap (fun j => LinearMap.lTensor _ (σ j g)) a) =
      ρ g (isotypicSum σ ρ a) := by
  classical
  have h : ∀ j ∉ a.support, a j = 0 := fun j hj => DFinsupp.notMem_support_iff.1 hj
  rw [isotypicSum_eq_sum σ ρ a a.support h, isotypicSum_eq_sum σ ρ _ a.support fun j hj => by
    rw [DFinsupp.mapRange.linearMap_apply, DFinsupp.mapRange_apply, h j hj, map_zero], map_sum]
  exact Finset.sum_congr rfl fun j _ => homEval_lTensor (σ j) ρ g (a j)

/-! ### Comparison with modules over the group algebra -/

/-- The map `s ⊗ f ↦ f s` of modules over the group algebra. -/
theorem isotypicSum_eq_directSumIsotypicEval [DecidableEq J] {G : Type*} [Group G]
    (σ : ∀ j, Representation 𝕜 G (S j)) (ρ : Representation 𝕜 G W) :
    ∃ Θ : (Π₀ j, IntertwiningMap (σ j) ρ ⊗[𝕜] S j) ≃ₗ[𝕜]
        (Π₀ j, (σ j).asModule ⊗[𝕜] ((σ j).asModule →ₗ[𝕜[G]] ρ.asModule)),
      ∀ a, isotypicSum σ ρ a =
        directSumIsotypicEval 𝕜 𝕜[G] (fun j => (σ j).asModule) ρ.asModule (Θ a) := by
  let θ : ∀ j, IntertwiningMap (σ j) ρ ⊗[𝕜] S j ≃ₗ[𝕜]
      (σ j).asModule ⊗[𝕜] ((σ j).asModule →ₗ[𝕜[G]] ρ.asModule) := fun j =>
    (_root_.TensorProduct.congr (IntertwiningMap.equivLinearMapAsModule (σ j) ρ)
      (σ j).asModuleEquiv.symm).trans (_root_.TensorProduct.comm 𝕜 _ _)
  refine ⟨DFinsupp.mapRange.linearEquiv θ, fun a => ?_⟩
  induction a using DFinsupp.induction with
  | h0 => rw [map_zero, map_zero, map_zero]; rfl
  | ha j t a _ ht ih =>
    rw [map_add, map_add, map_add, ih]
    congr 1
    rw [isotypicSum_single]
    have h1 : DFinsupp.mapRange.linearEquiv θ (DFinsupp.single j t) =
        DFinsupp.single j (θ j t) := by
      simp
    rw [h1, directSumIsotypicEval_single]
    clear h1 ih ht
    induction t using TensorProduct.inductionOn with
    | tmul f v =>
      exact (isotypicEval_tmul 𝕜 (A := 𝕜[G]) (S := (σ j).asModule) (M := ρ.asModule) v
        (IntertwiningMap.equivLinearMapAsModule (σ j) ρ f)).symm
    | add s t hs ht =>
      rw [map_add, map_add, map_add, hs, ht]
      rfl

/-! ### Compact groups -/

section Compact

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

/-- An irreducible continuous representation is isomorphic to a member of a skeleton. -/
theorem exists_equiv_irrepModel {J : Type*} {models : J → IrrepModel ℂ G}
    (hm : IsIrrepSkeleton models) (τ : Representation ℂ G W) (hirr : τ.IsIrreducible)
    (hτ : ∀ (ℓ : Module.Dual ℂ W) (w : W), Continuous fun g => ℓ (τ g w)) :
    ∃ (j : J) (e : EuclideanSpace ℂ (Fin (models j).dim) ≃ₗ[ℂ] W),
      ∀ g v, e ((models j).rep g v) = τ g (e v) := by
  let b := Module.finBasis ℂ W
  let T : W ≃ₗ[ℂ] EuclideanSpace ℂ (Fin (Module.finrank ℂ W)) :=
    b.equivFun.trans (EuclideanSpace.equiv _ ℂ).symm.toLinearEquiv
  let π : ContRepresentation ℂ G (EuclideanSpace ℂ (Fin (Module.finrank ℂ W))) := .ofMonoidHom
    { toFun g := LinearMap.toContinuousLinearMap (T.conj (τ g))
      map_one' := by ext; simp
      map_mul' g h := by ext; simp }
  have hπT : ∀ g v, π g (T v) = T (τ g v) := fun g v =>
    congrArg (fun w => T (τ g w)) (T.symm_apply_apply v)
  have hπ : Continuous π := by
    refine continuous_clm_apply.mpr fun y => ?_
    refine (EuclideanSpace.equiv _ ℂ).symm.continuous.comp (continuous_pi fun i => ?_)
    exact hτ (b.coord i) (T.symm y)
  have hπirr : π.toRepresentation.IsIrreducible := by
    let e : Representation.Equiv τ π.toRepresentation :=
      .mk T fun g => LinearMap.ext fun v => (hπT g v).symm
    exact e.isIrreducible hirr
  obtain ⟨e, he⟩ := ContRepresentation.exists_isUnitary_congr_euclideanSpace π hπ
  obtain ⟨j, e', hj⟩ := hm.exists_congr_eq _ (ContinuousLinearEquiv.congr e π)
    (ContinuousLinearEquiv.continuous_congr _ hπ) he
    (ContinuousLinearEquiv.isIrreducible_congr _ hπirr)
  let R := (T.trans e.toLinearEquiv).trans e'.toLinearEquiv
  have hR : ∀ g w, (models j).rep g (R w) = R (τ g w) := by
    intro g w
    rw [← hj]
    simp [R, hπT]
  exact ⟨j, R.symm, fun g v => by
    rw [LinearEquiv.symm_apply_eq, ← hR, LinearEquiv.apply_symm_apply]⟩

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- Members of a skeleton with isomorphic modules over the group algebra are equal. -/
theorem eq_of_nonempty_asModule_equiv {J : Type*} {models : J → IrrepModel ℂ G}
    (hm : IsIrrepSkeleton models) (i j : J)
    (h : Nonempty ((models i).rep.toRepresentation.asModule ≃ₗ[ℂ[G]]
      (models j).rep.toRepresentation.asModule)) : i = j := by
  by_contra hij
  obtain ⟨e⟩ := h
  let f := (IntertwiningMap.equivLinearMapAsModule (models i).rep.toRepresentation
    (models j).rep.toRepresentation).symm e.toLinearMap
  have hf : Bijective f.toLinearMap := e.bijective
  let L := LinearEquiv.ofBijective f.toLinearMap hf
  refine (hm.pairwise_isEmpty_equiv hij).false
    (ContRepresentation.Equiv.mk L.toContinuousLinearEquiv fun g => ?_)
  ext1 v
  exact f.isIntertwining _ _ g v

/-- Every simple submodule of a continuous representation is isomorphic to a member of a
skeleton. -/
theorem exists_asModule_equiv_of_isSimpleModule {J : Type*} {models : J → IrrepModel ℂ G}
    (hm : IsIrrepSkeleton models) (ρ : Representation ℂ G W)
    (hρ : ∀ (ℓ : Module.Dual ℂ W) (w : W), Continuous fun g => ℓ (ρ g w))
    (m : Submodule ℂ[G] ρ.asModule) (h : IsSimpleModule ℂ[G] m) :
    ∃ j, Nonempty ((models j).rep.toRepresentation.asModule ≃ₗ[ℂ[G]] m) := by
  let N : Subrepresentation ρ := Subrepresentation.ofSubmodule' m
  let ι : IntertwiningMap N.toRepresentation ρ :=
    { toLinearMap := N.toSubmodule.subtype, isIntertwining' := fun g => rfl }
  let F := IntertwiningMap.equivLinearMapAsModule N.toRepresentation ρ ι
  have hF : Injective F := N.toSubmodule.injective_subtype
  have hrange : LinearMap.range F = m := by
    ext w
    constructor
    · rintro ⟨v, rfl⟩
      exact v.2
    · exact fun hw => ⟨(⟨w, hw⟩ : N.toSubmodule), rfl⟩
  let e : N.toRepresentation.asModule ≃ₗ[ℂ[G]] m :=
    (LinearEquiv.ofInjective F hF).trans (LinearEquiv.ofEq _ _ hrange)
  have hirr : N.toRepresentation.IsIrreducible :=
    (irreducible_iff_isSimpleModule_asModule _).2 (IsSimpleModule.congr e)
  have hcont : ∀ (ℓ : Module.Dual ℂ N.toSubmodule) (w : N.toSubmodule),
      Continuous fun g => ℓ (N.toRepresentation g w) := by
    intro ℓ w
    obtain ⟨ℓ', hℓ'⟩ := ℓ.exists_extend
    refine (hρ ℓ' w).congr fun g => ?_
    rw [← hℓ']
    rfl
  obtain ⟨j, θ, hθ⟩ := exists_equiv_irrepModel hm N.toRepresentation hirr hcont
  let θ' : IntertwiningMap (models j).rep.toRepresentation N.toRepresentation :=
    { toLinearMap := θ.toLinearMap, isIntertwining' := fun g => LinearMap.ext fun v => hθ g v }
  exact ⟨j, ⟨(LinearEquiv.ofBijective (IntertwiningMap.equivLinearMapAsModule _ _ θ')
    θ.bijective).trans e⟩⟩

/-- **The isotypic decomposition**: for a skeleton `V_j` of the irreducible representations of the
compact group `G` and a finite-dimensional continuous complex representation `W`, evaluation is an
isomorphism `⨁_j Hom_G(V_j, W) ⊗ V_j ≅ W`. -/
theorem bijective_isotypicSum {J : Type*} [DecidableEq J] {models : J → IrrepModel ℂ G}
    (hm : IsIrrepSkeleton models) (ρ : Representation ℂ G W)
    (hρ : ∀ (ℓ : Module.Dual ℂ W) (w : W), Continuous fun g => ℓ (ρ g w)) :
    Bijective (isotypicSum (fun j => (models j).rep.toRepresentation) ρ) := by
  have h1 : IsSemisimpleModule ℂ[G] ρ.asModule :=
    (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).1
      (isSemisimpleRepresentation_of_continuous ρ hρ)
  have h2 : ∀ j, FiniteDimensional ℂ (models j).rep.toRepresentation.asModule := fun j =>
    inferInstanceAs (FiniteDimensional ℂ (EuclideanSpace ℂ (Fin (models j).dim)))
  obtain ⟨Θ, hΘ⟩ := isotypicSum_eq_directSumIsotypicEval
    (fun j => (models j).rep.toRepresentation) ρ
  let E := directSumIsotypicTensorEquiv ℂ
    (fun j => (models j).rep.toRepresentation.asModule) (M := ρ.asModule)
    (eq_of_nonempty_asModule_equiv hm) (exists_asModule_equiv_of_isSimpleModule hm ρ hρ)
  have hE : ∀ a, E (Θ a) = isotypicSum (fun j => (models j).rep.toRepresentation) ρ a := fun a =>
    (directSumIsotypicTensorEquiv_apply ℂ (M := ρ.asModule) _ _ _ _).trans (hΘ a).symm
  refine ⟨fun a b hab => Θ.injective (E.injective ((hE a).trans (hab.trans (hE b).symm))),
    fun w => ?_⟩
  obtain ⟨c, hc⟩ := E.surjective w
  obtain ⟨a, rfl⟩ := Θ.surjective c
  exact ⟨a, (hE a).symm.trans hc⟩

/-- Only finitely many of the spaces `Hom_G(V_j, W)` are nonzero. -/
theorem finite_nontrivial_intertwiningMap {J : Type*} {models : J → IrrepModel ℂ G}
    (hm : IsIrrepSkeleton models) (ρ : Representation ℂ G W)
    (hρ : ∀ (ℓ : Module.Dual ℂ W) (w : W), Continuous fun g => ℓ (ρ g w)) :
    {j | Nontrivial (IntertwiningMap (models j).rep.toRepresentation ρ)}.Finite := by
  classical
  let F : J → Submodule ℂ W := fun j => LinearMap.range (homEval (models j).rep.toRepresentation ρ)
  have hinj := (bijective_isotypicSum hm ρ hρ).1
  have hind : iSupIndep F := by
    rw [iSupIndep_iff_dfinsupp_lsum_injective]
    intro a b hab
    choose t ht using fun j (w : F j) => w.2
    have key : ∀ c : Π₀ j, F j, ∃ c' : Π₀ j,
        IntertwiningMap (models j).rep.toRepresentation ρ ⊗[ℂ] EuclideanSpace ℂ
          (Fin (models j).dim), (∀ j, homEval _ ρ (c' j) = (c j : W)) ∧
        isotypicSum _ ρ c' = DFinsupp.lsum ℕ (fun j => (F j).subtype) c := by
      intro c
      induction c using DFinsupp.induction with
      | h0 => exact ⟨0, by simp, by simp⟩
      | ha j w c _ _ ih =>
        obtain ⟨c', h1, h2⟩ := ih
        refine ⟨DFinsupp.single j (t j w) + c', fun i => ?_, ?_⟩
        · by_cases hij : i = j
          · subst hij
            simp [h1, ht]
          · simp [h1, DFinsupp.single_eq_of_ne hij]
        · rw [map_add, map_add, h2, isotypicSum_single, ht]
          simp
    obtain ⟨a', ha', ha⟩ := key a
    obtain ⟨b', hb', hb⟩ := key b
    have hab' : a' = b' := hinj (by rw [ha, hb]; exact hab)
    ext j
    rw [← ha', ← hb', hab']
  refine (Submodule.finite_ne_bot_of_iSupIndep hind).subset fun j hj hbot => ?_
  obtain ⟨f, hf⟩ := @exists_ne _ hj 0
  refine hf (IntertwiningMap.ext (LinearMap.ext fun v => ?_))
  have : homEval (models j).rep.toRepresentation ρ (f ⊗ₜ v) ∈ F j := LinearMap.mem_range_self _ _
  rw [hbot] at this
  exact (Submodule.mem_bot ℂ).1 this

end Compact

end Representation
