module

public import TopComb.BorelCech.CircleExamples.SphereProductExtension
import TopComb.Cech.TopDegreeBasic
import PaperLib.Topology.Dimension.NobelingPontryagin
import TopComb.Dimension.PaperLib
import PaperLib.Topology.Dimension.CoveringDimension

/-!
# The extended actions are not equivalent to product actions

Let the circle `G` act on `X ≅ S⁵ × S³` as an extension of the action
`z (p, q) = (p, p z p⁻¹ q z⁻¹)` on `S³ × S³` that is free outside `S³ × S³` (Bredon,
*Introduction to Compact Transformation Groups*, Exercise VII.17, p. 430).

* `BorelCech.exists_ringCup_eq_zero`: let `G` act on `W ≅ S³`, and let `g : P → W` be an
  equivariant map of a space `P` with trivial action. Then `g^*(α) = 1 ⊗ v + t ⊗ u` with `u ∪ v = 0`
  for every class `α ∈ Ȟ³_G(W; ℤ)`.
* `BorelCech.TwistedProduct.Extension.not_exists_equiv_prod`: the space `X` is not equivalent to a
  product `X₁ × X₂` with actions of the circle on `X₁ ≅ S⁵` and `X₂ ≅ S³`.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Topology MulAction TopComb.Cech Quaternion

namespace TopComb.BorelCech

/-- A closed subspace `F` of the sphere of dimension three satisfies `Ȟ⁴(F; ℤ) = 0`. -/
theorem _root_.TopComb.Cech.IsRoundSphere.subsingleton_four_of_isClosed {W : Type}
    [TopologicalSpace W] (hW : IsRoundSphere 3 W) {F : Set W} (hF : IsClosed F) :
    Subsingleton (Cech.CohomologyGroup ℤ F 4) := by
  obtain ⟨e⟩ := hW
  have : CompactSpace W := e.symm.compactSpace
  have : T2Space W := e.symm.t2Space
  have hd : HasCoveringDimLE F 3 :=
    (e.isClosedEmbedding.comp hF.isClosedEmbedding_subtypeVal).hasCoveringDimLE
      (hasCoveringDimLE_sphere 3)
  have : CompactSpace F := isCompact_iff_compactSpace.1 hF.isCompact
  exact Cech.subsingleton_cohomology_of_coveringDimLE
    (coveringDimLE_iff_hasCoveringDimLE.2 hd) ∅ _ (by decide)

/-- **Classes from an action on the sphere of dimension three**: let the circle act on `W ≅ S³`,
and let `g : P → W` be an equivariant map of a space `P` with trivial action. For every class
`α ∈ Ȟ³_G(W; ℤ)` there are `u ∈ Ȟ¹(P; ℤ)` and `v ∈ Ȟ³(P; ℤ)` with `g^*(α) = 1 ⊗ v + t ⊗ u` and
`u ∪ v = 0`. The reason is that `g` maps to the fixed point set `W^G`, and `Ȟ⁴(W^G; ℤ) = 0`. -/
theorem exists_ringCup_eq_zero {W P : Type} [TopologicalSpace W] [TopologicalSpace P]
    [MulAction Circle W] [ContinuousSMul Circle W] (hW : IsRoundSphere 3 W)
    (g : C(TrivialSpace P, W)) (hg : ∀ (z : Circle) x, g (z • x) = z • g x)
    (α : CircleGroup ℤ W 3) :
    ∃ (u : Cech.CohomologyGroup ℤ P 1) (v : Cech.CohomologyGroup ℤ P 3),
      pull g hg 3 α = TrivialSpace.oneTensor 3 v + tMul rfl (TrivialSpace.oneTensor 1 u) ∧
        Cech.ringCup (rfl : 1 + 3 = 4) u v = 0 := by
  have : CompactSpace W := hW.some.symm.compactSpace
  have : T2Space W := hW.some.symm.t2Space
  have hF : IsClosed (fixedPoints Circle W) := by
    rw [show fixedPoints Circle W = ⋂ z : Circle, {x | z • x = x} by ext; simp]
    exact isClosed_iInter fun z => isClosed_eq (continuous_const_smul z) continuous_id
  have : CompactSpace (fixedPoints Circle W) := isCompact_iff_compactSpace.1 hF.isCompact
  have h4 := hW.subsingleton_four_of_isClosed hF
  let i : C(TrivialSpace (fixedPoints Circle W), W) := ⟨Subtype.val, continuous_subtype_val⟩
  have hi : ∀ (z : Circle) x, i (z • x) = z • i x := fun z x => (x.2 z).symm
  let k : C(P, fixedPoints Circle W) :=
    ⟨fun x => ⟨g x, fun z => (hg z x).symm⟩, g.continuous.subtype_mk _⟩
  obtain ⟨u, hu⟩ := TrivialSpace.exists_eq_three (pull i hi 3 α)
  refine ⟨Cech.groupMap (R := ℤ) k.continuous 1 u, Cech.groupMap (R := ℤ) k.continuous 3
    (TrivialSpace.fibre 3 (pull i hi 3 α)), ?_, ?_⟩
  · rw [← pull_pull (TrivialSpace.map k) (TrivialSpace.map_smul k) i hi g hg (fun _ => rfl)]
    conv_lhs => rw [hu]
    rw [map_add, pull_tMul, TrivialSpace.pull_oneTensor, TrivialSpace.pull_oneTensor]
  · refine (groupMap_cup k.continuous (rfl : 1 + 3 = 4) u _).symm.trans ?_
    exact (congrArg _ (Subsingleton.elim _ 0)).trans (map_zero _)

/-- **The product of generators** `u ∈ Ȟ¹(S¹ × S³; ℤ)` and `v ∈ Ȟ³(S¹ × S³; ℤ)` is not a torsion
element. -/
theorem eq_zero_of_ringCup_zsmul_eq_zero {u : Cech.CohomologyGroup ℤ (Circle × unitary ℍ[ℝ]) 1}
    {v : Cech.CohomologyGroup ℤ (Circle × unitary ℍ[ℝ]) 3} (hu : IsGenerator u)
    (hv : IsGenerator v) {k : ℤ} (h : Cech.ringCup (rfl : 1 + 3 = 4) (k • u) v = 0) : k = 0 := by
  have hC := WeightSphere.isRoundSphere_circle
  have hS := WeightSphere.isRoundSphere_unitary
  have b₁ := hC.bijective_fst one_ne_zero three_ne_zero hS one_ne_zero
    (by decide : 1 < 1 + 3) (by decide)
  have b₃ := hC.bijective_snd one_ne_zero three_ne_zero hS three_ne_zero
    (by decide : 3 < 1 + 3) (by decide)
  obtain ⟨a, rfl⟩ := b₁.2 u
  obtain ⟨b, rfl⟩ := b₃.2 v
  have h₁ : k • crossClass (rfl : 1 + 3 = 1 + 3) a b = 0 := by
    have e := congrArg (fun F => F (groupMap (R := ℤ) _root_.continuous_snd 3 b))
      (map_zsmul (Cech.ringCup (R := ℤ) (rfl : 1 + 3 = 4)) k
        (groupMap (R := ℤ) _root_.continuous_fst 1 a))
    exact e.symm.trans h
  have ha : IsGenerator a := IsGenerator.of_map
    (f := (groupMap (R := ℤ) _root_.continuous_fst 1).toAddMonoidHom) b₁.1 hu
  have hb : IsGenerator b := IsGenerator.of_map
    (f := (groupMap (R := ℤ) _root_.continuous_snd 3).toAddMonoidHom) b₃.1 hv
  obtain ⟨φ⟩ := hC.nonempty_topEquiv one_ne_zero
  obtain ⟨ψ⟩ := hS.nonempty_topEquiv three_ne_zero
  rcases hC.eq_zero_of_zsmul_cross one_ne_zero three_ne_zero hS h₁ with h₂ | h₂ | h₂
  · exact h₂
  · exact absurd (ha.eq_zero_of_zsmul φ.toAddEquiv (k := 1) (by rw [h₂, zsmul_zero])) one_ne_zero
  · exact absurd (hb.eq_zero_of_zsmul ψ.toAddEquiv (k := 1) (by rw [h₂, zsmul_zero])) one_ne_zero

/-- The formulas `1 ⊗ v + 2 t ⊗ u` with generators `u`, `v` and `1 ⊗ v' + t ⊗ u'` with `u' ∪ v' = 0`
do not give the same class on `S¹ × S³`. -/
theorem oneTensor_add_ne {u u' : Cech.CohomologyGroup ℤ (Circle × unitary ℍ[ℝ]) 1}
    {v v' : Cech.CohomologyGroup ℤ (Circle × unitary ℍ[ℝ]) 3} (hu : IsGenerator u)
    (hv : IsGenerator v) (h : Cech.ringCup (rfl : 1 + 3 = 4) u' v' = 0) :
    TrivialSpace.oneTensor 3 v' + tMul rfl (TrivialSpace.oneTensor 1 u') ≠
      TrivialSpace.oneTensor 3 v + (2 : ℤ) • tMul rfl (TrivialSpace.oneTensor 1 u) := by
  intro e
  have e₁ : tMul (i := 1) (n := 3) rfl (TrivialSpace.oneTensor 1 ((2 : ℤ) • u)) =
      (2 : ℤ) • tMul (i := 1) rfl (TrivialSpace.oneTensor 1 u) :=
    (congrArg _ (map_zsmul _ _ _)).trans (map_zsmul _ _ _)
  obtain ⟨rfl, rfl⟩ := TrivialSpace.oneTensor_add_tMul_inj (i := 1) (n := 3) rfl
    (e.trans (congrArg _ e₁.symm))
  exact two_ne_zero (eq_zero_of_ringCup_zsmul_eq_zero hu hv h)

namespace TwistedProduct.Extension

variable {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z] [MulAction Circle X]
  [ContinuousSMul Circle X] (E : Extension X Z)

include E in
/-- For an equivariant homeomorphism of `X` onto a product `X₁ × X₂` with `X₁ ≅ S⁵` and `X₂ ≅ S³` a
generator of `Ȟ³_G(X; ℤ)` is the pullback of a class of the factor `X₂`. -/
theorem exists_isGenerator_pull [T2Space X] [CompactSpace X] {X₁ X₂ : Type} [TopologicalSpace X₁]
    [TopologicalSpace X₂] [MulAction Circle X₂] [ContinuousSMul Circle X₂] [T2Space X₂]
    [CompactSpace X₂] (h₁ : IsRoundSphere 5 X₁) (h₂ : IsRoundSphere 3 X₂) (f : X ≃ₜ X₁ × X₂)
    (π : C(X, X₂)) (hπ : ∀ (z : Circle) x, π (z • x) = z • π x) (hf : ∀ x, (f x).2 = π x) :
    ∃ α₂ : CircleGroup ℤ X₂ 3, IsGenerator (pull π hπ 3 α₂) := by
  have : Nonempty X₁ := ⟨(f (E.incl (TwistedProduct.mk 1 1))).1⟩
  -- the equivariant classes of degree three come from the second factor
  have hb : Function.Bijective (groupMap (R := ℤ) π.continuous 3) := by
    have h := (bijective_groupMap_homeomorph (R := ℤ) f 3).comp
      (h₁.bijective_snd (by decide) three_ne_zero h₂ three_ne_zero (by decide : 3 < 5 + 3)
        (by decide))
    exact (congrArg Function.Bijective (funext fun x =>
      groupMap_groupMap f.continuous _root_.continuous_snd π.continuous hf x)).mp h
  have hs : Function.Surjective (toFibre (R := ℤ) (X := X₂) 3) :=
    surjective_toFibre_of_odd (x := π (E.fixedIncl (1, 1)))
      (fun z => (hπ z _).symm.trans (congrArg π (E.fixedIncl_smul z _).symm))
      (h₂.surjective_smul_one three_ne_zero) (by decide) fun j h0 hj _ =>
        h₂.subsingleton three_ne_zero h0.ne' hj.ne
  obtain ⟨φ⟩ := h₂.nonempty_topEquiv three_ne_zero
  obtain ⟨α₂, hα₂⟩ := hs (φ.symm 1)
  have hg : IsGenerator (toFibre 3 α₂) := fun y => ⟨φ y, φ.injective (by
    rw [hα₂, map_zsmul, φ.apply_symm_apply, smul_eq_mul, mul_one])⟩
  have hα : IsGenerator (pull π hπ 3 α₂) := by
    refine IsGenerator.of_map (f := (toFibre (R := ℤ) (X := X) 3).toAddMonoidHom)
      E.bijective_toFibre.1 ?_
    have h := hg.map (groupMap (R := ℤ) π.continuous 3).toAddMonoidHom hb.2
    rwa [show (toFibre (R := ℤ) (X := X) 3).toAddMonoidHom (pull π hπ 3 α₂) =
      (groupMap (R := ℤ) π.continuous 3).toAddMonoidHom (toFibre 3 α₂) from
        toFibre_pull π hπ 3 α₂]
  exact ⟨α₂, hα⟩

include E in
/-- **The extended actions are not equivalent to product actions** (Bredon,
*Introduction to Compact Transformation Groups*, Exercise VII.17, p. 430): let the circle act on
`X ≅ S⁵ × S³` such
that the action extends the action `z (p, q) = (p, p z p⁻¹ q z⁻¹)` on `S³ × S³` and is free outside
`S³ × S³`. For arbitrary actions of the circle on spaces `X₁ ≅ S⁵` and `X₂ ≅ S³` there is no
equivariant homeomorphism `X ≅ X₁ × X₂`. -/
theorem not_exists_equiv_prod {X₁ X₂ : Type} [TopologicalSpace X₁] [TopologicalSpace X₂]
    [MulAction Circle X₁] [MulAction Circle X₂] [ContinuousSMul Circle X₂]
    (h₁ : IsRoundSphere 5 X₁) (h₂ : IsRoundSphere 3 X₂) :
    ¬∃ f : X ≃ₜ X₁ × X₂, ∀ (z : Circle) x, f (z • x) = z • f x := by
  rintro ⟨f, hf⟩
  have : CompactSpace X₂ := h₂.some.symm.compactSpace
  have : T2Space X₂ := h₂.some.symm.t2Space
  have : CompactSpace X₁ := h₁.some.symm.compactSpace
  have : T2Space X₁ := h₁.some.symm.t2Space
  have : CompactSpace X := f.symm.compactSpace
  have : T2Space X := f.symm.t2Space
  let π : C(X, X₂) := ⟨fun x => (f x).2, _root_.continuous_snd.comp f.continuous⟩
  have hπ : ∀ (z : Circle) x, π (z • x) = z • π x := fun z x => congrArg Prod.snd (hf z x)
  obtain ⟨α₂, hα⟩ := E.exists_isGenerator_pull h₁ h₂ f π hπ fun _ => rfl
  -- the two formulas for the restriction to the fixed point set
  obtain ⟨u, v, hu, hv, huv, -⟩ := E.exists_generators hα
  let g : C(TrivialSpace (Circle × unitary ℍ[ℝ]), X₂) := π.comp E.fixedIncl
  have hg : ∀ (z : Circle) x, g (z • x) = z • g x := fun z x =>
    (congrArg π (E.fixedIncl_smul z x)).trans (hπ z _)
  obtain ⟨u', v', h₃, h₄⟩ := exists_ringCup_eq_zero h₂ g hg α₂
  have h₅ := (pull_pull E.fixedIncl E.fixedIncl_smul π hπ g hg (fun _ => rfl) 3 α₂).symm.trans huv
  exact oneTensor_add_ne hu hv h₄ (h₃.symm.trans h₅)

end TwistedProduct.Extension

end TopComb.BorelCech
