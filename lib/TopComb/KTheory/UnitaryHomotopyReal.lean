module

public import TopComb.KTheory.UnitaryHomotopySpheres
public import TopComb.TransformationGroups.EquivariantJoinMapsTangent

@[expose] public section

/-!
# Real vector bundles with stably trivial complexification

The bundle underlying the complexification of a real vector bundle `E` is `E ⊕ E`. The statement is
used for bundles over a suspension, in terms of clutching functions.

* `TopComb.complexifiedEquiv`: the complex linear extension of an automorphism of a real vector
  space;
* `TopComb.IsClutching.exists_two_nsmul_eq`: if the bundle of the complex linear extensions of the
  clutching function of `D` is stably trivial, then `2 [D]` is a multiple of the class of the
  trivial line bundle;
* `TopComb.exists_two_nsmul_eq_suspension`: if all complex vector bundles over `SX` are stably
  trivial, then `2 a` is a multiple of the class of the trivial line bundle for all `a ∈ KO(SX)`.

Reference: G. E. Bredon, *Introduction to Compact Transformation Groups*, Section VI.11 (p. 360).
-/

noncomputable section

open Bundle Set Topology CategoryTheory Function
open Algebra (GrothendieckAddGroup)
open scoped unitInterval TensorProduct TauCeti.Complexification

namespace TopComb

open LinearBundle KTheory

section Complexification

variable {V : Type} [AddCommGroup V] [Module ℝ V]

/-- The complex linear extension of an automorphism of a real vector space. -/
def complexifiedEquiv (e : V ≃ₗ[ℝ] V) : ComplexifiedSpace V ≃ₗ[ℂ] ComplexifiedSpace V :=
  .ofLinearMap (complexifiedMap e.toLinearMap) (complexifiedMap e.symm.toLinearMap)
    (LinearMap.ext fun v => (complexifiedMap_comp _ _ v).trans (by
      rw [LinearEquiv.comp_symm]
      exact LinearMap.congr_fun LinearMap.baseChange_id v))
    (LinearMap.ext fun v => (complexifiedMap_comp _ _ v).trans (by
      rw [LinearEquiv.symm_comp]
      exact LinearMap.congr_fun LinearMap.baseChange_id v))

variable [TopologicalSpace V] {Y : Type} [TopologicalSpace Y]

theorem IsContinuousFamily.complexified {f : Y → V ≃ₗ[ℝ] V} (hf : IsContinuousFamily f) :
    IsContinuousFamily fun y => complexifiedEquiv (f y) :=
  continuous_complexifiedMap (L := fun y => (f y).toLinearMap) hf.continuous

variable [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]

variable (V) in
/-- The real vector space underlying `(ℂ ⊗ V) × ℂᵐ` is `(V × V) × ℝ²ᵐ`. -/
def complexifiedProdEquiv (m : ℕ) : (ComplexifiedSpace V × (Fin m → ℂ)) ≃L[ℝ]
    (V × V) × (Fin (Module.finrank ℝ (Fin m → ℂ)) → ℝ) :=
  (TauCeti.complexificationEquivProd V).prodCongr (.ofFinrankEq (by simp))

omit [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] in
theorem complexifiedProdEquiv_prodCongr (m : ℕ) (e : V ≃ₗ[ℝ] V)
    (w : ComplexifiedSpace V × (Fin m → ℂ)) :
    complexifiedProdEquiv V m ((complexifiedEquiv e).prodCongr (.refl ℂ _) w) =
      (e.prodCongr e).prodCongr (.refl ℝ _) (complexifiedProdEquiv V m w) := by
  refine Prod.ext ?_ rfl
  refine (TauCeti.complexificationEquivProd_apply _).trans (Prod.ext ?_ ?_)
  · exact (TauCeti.realPart_baseChange e.toLinearMap w.1).trans
      (congrArg (fun p : V × V => e p.1) (TauCeti.complexificationEquivProd_apply w.1).symm)
  · exact (TauCeti.imaginaryPart_baseChange e.toLinearMap w.1).trans
      (congrArg (fun p : V × V => e p.2) (TauCeti.complexificationEquivProd_apply w.1).symm)

end Complexification

section Bundles

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [Nonempty X]
  {V : Type} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V]

/-- **Bundles with stably trivial complexification**: let `D` be the real vector bundle over `SX`
with clutching function `f : X → GL(V)`. If the complex vector bundle with the clutching function
`x ↦ ℂ ⊗ f(x)` is stably trivial, then `2 [D]` is a multiple of the class of the trivial line
bundle. -/
theorem IsClutching.exists_two_nsmul_eq {D : TopVectorBundle.{0, 0, 0} ℝ (Suspension X)}
    {f : X → V ≃ₗ[ℝ] V} (h : IsClutching D f) {C : TopVectorBundle.{0, 0, 0} ℂ (Suspension X)}
    (hC : IsClutching C fun x => complexifiedEquiv (f x)) (hC' : C.IsStablyTrivial) :
    ∃ m : ℤ, 2 • (GrothendieckAddGroup.of D.cls : TopVectorBundle.KGroup.{0, 0, 0} ℝ _) =
      m • GrothendieckAddGroup.of (TopVectorBundle.lineClass ℝ _) := by
  obtain ⟨m, H, L, hH, h0, h1⟩ := hC.exists_homotopy_of_eq_zsmul
    ((TopVectorBundle.exists_of_eq_zsmul_iff C).2 hC')
  let k := Module.finrank ℝ (Fin m → ℂ)
  let e := complexifiedProdEquiv V m
  let T : ((ComplexifiedSpace V × (Fin m → ℂ)) ≃ₗ[ℂ] ComplexifiedSpace V × (Fin m → ℂ)) →
      ((V × V) × (Fin k → ℝ)) ≃ₗ[ℝ] (V × V) × (Fin k → ℝ) := fun F =>
    (e.symm.toLinearEquiv.trans (F.restrictScalars ℝ)).trans e.toLinearEquiv
  have hT : IsContinuousFamily fun p => T (H p) :=
    e.continuous.comp (hH.continuous.comp
      (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)))
  let P := TopVectorBundle.product ℝ (Suspension X) (Fin k → ℝ)
  have h2 : IsClutching ((D.whitneySum D).whitneySum P)
      fun x => ((f x).prodCongr (f x)).prodCongr (.refl ℝ (Fin k → ℝ)) :=
    (h.whitneySum h).whitneySum isClutching_product
  obtain ⟨i⟩ := h2.nonempty_iso_product hT (T L) (fun x => congrArg T (h0 x)) fun x =>
    LinearEquiv.ext fun w => by
      change e (H (x, 1) (e.symm w)) = _
      rw [h1]
      refine (complexifiedProdEquiv_prodCongr m (f x) _).trans ?_
      exact congrArg _ (e.apply_symm_apply w)
  have h3 := congrArg (GrothendieckAddGroup.of (M := TopVectorBundle.IsoClasses.{0, 0, 0} ℝ _))
    (TopVectorBundle.cls_eq_cls_iff.2 ⟨i⟩)
  rw [TopVectorBundle.cls_whitneySum, TopVectorBundle.cls_whitneySum, map_add, map_add,
    TopVectorBundle.cls_product, TopVectorBundle.cls_product, map_nsmul, map_nsmul,
    ← natCast_zsmul, ← natCast_zsmul] at h3
  exact ⟨_, (two_nsmul _).trans ((eq_sub_iff_add_eq.2 h3).trans (sub_smul _ _ _).symm)⟩

/-- **Real vector bundles over a suspension**: if all complex vector bundles over `SX` are stably
trivial, then `2 a` is a multiple of the class of the trivial line bundle for all
`a ∈ KO(SX)`. -/
theorem exists_two_nsmul_eq_suspension
    (hX : ∀ C : TopVectorBundle.{0, 0, 0} ℂ (Suspension X), C.IsStablyTrivial)
    (a : TopVectorBundle.KGroup.{0, 0, 0} ℝ (Suspension X)) :
    ∃ m : ℤ, 2 • a = m • GrothendieckAddGroup.of (TopVectorBundle.lineClass ℝ _) := by
  have h : ∀ D : TopVectorBundle.{0, 0, 0} ℝ (Suspension X), ∃ m : ℤ,
      2 • (GrothendieckAddGroup.of D.cls : TopVectorBundle.KGroup.{0, 0, 0} ℝ _) =
        m • GrothendieckAddGroup.of (TopVectorBundle.lineClass ℝ _) := fun D => by
    obtain ⟨n, f, hf, h⟩ := exists_isClutching_of_bundle D
    obtain ⟨C, hC⟩ := exists_isClutching hf.complexified
    exact h.exists_two_nsmul_eq hC (hX C)
  obtain ⟨b, c, rfl⟩ := GrothendieckAddGroup.exists_eq_sub_of a
  obtain ⟨D, rfl⟩ := TopVectorBundle.cls_surjective b
  obtain ⟨D', rfl⟩ := TopVectorBundle.cls_surjective c
  obtain ⟨m, hm⟩ := h D
  obtain ⟨m', hm'⟩ := h D'
  exact ⟨m - m', by rw [smul_sub, hm, hm', sub_smul]⟩

end Bundles

end TopComb
