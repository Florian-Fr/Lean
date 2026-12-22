module

public import TopComb.TransformationGroups.NumerableCharts
public import TopComb.TransformationGroups.StructureReduction
public import Mathlib.Topology.Homotopy.Contractible

/-!
# Contractible coset spaces

For a subgroup `S` of a topological group `T` such that `T → T ⧸ S` has local cross sections and
`T ⧸ S` is paracompact Hausdorff, the coset space `T ⧸ S` is contractible as soon as the
inclusion `S ↪ T` is a homotopy equivalence. This connects the two readings of the hypothesis of
Theorem V.3.3 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), p. 237: "`T ⧸ S` contractible" in part (a) and "`S ↪ T` a homotopy equivalence" in
part (b).

The proof applies Dold's theorem (T. tom Dieck, *Transformation Groups*, I (8.16),
`TopComb.Dold.associated`) to the principal `S`-bundle `T → T ⧸ S` (with `S` acting by left
translation and the projection `t ↦ t⁻¹ S`) and the equivariant homotopy equivalence `S ↪ T`.
The bundle with fibre `S` is `T` itself, through `[t, s] ↦ t⁻¹ s`, so the map
`r : T ×_S T → T`, `[t, t'] ↦ t⁻¹ t'`, is a homotopy equivalence. The cross section
`t S ↦ [t⁻¹, t⁻¹]` of `T ×_S T → T ⧸ S` lies in a fibre of `r`, which deforms the identity of
`T ⧸ S` into a constant map.

* `TopComb.hasEquivariantCharts_cosetInv`: `T → T ⧸ S`, `t ↦ t⁻¹ S`, as a principal `S`-bundle
  for left translation.
* `TopComb.contractibleSpace_of_homotopyEquiv`: the contractibility of `T ⧸ S`.
-/

@[expose] public section

noncomputable section

open Set Topology Function MulAction TauCeti ContinuousMap

namespace TopComb

variable {T : Type*} [Group T] [TopologicalSpace T] [IsTopologicalGroup T] {S : Subgroup T}

/-- **The coset bundle.** If `T → T ⧸ S` has local cross sections, then `t ↦ t⁻¹ S` is a principal
`S`-bundle for the action of `S` on `T` by left translation. -/
theorem hasEquivariantCharts_cosetInv
    (hsec : ∀ q : T ⧸ S, ∃ U : Set (T ⧸ S), IsOpen U ∧ q ∈ U ∧
      ∃ τ : U → T, Continuous τ ∧ ∀ u, (τ u : T ⧸ S) = u) :
    HasEquivariantCharts S fun t : T => ((t⁻¹ : T) : T ⧸ S) := by
  have hfree : ∀ (s : S) (t : T), s • t = t → s = 1 := fun s t h =>
    Subtype.ext (mul_right_cancel (h.trans (one_mul t).symm))
  refine hasEquivariantCharts_of_localSection (QuotientGroup.continuous_mk.comp continuous_inv)
    (fun s t => ?_) (fun x y hxy => ?_) hfree ?_ (fun q => ?_)
  · show ((((s : T) * t)⁻¹ : T) : T ⧸ S) = ((t⁻¹ : T) : T ⧸ S)
    rw [mul_inv_rev, QuotientGroup.eq]
    simp
  · have h : x * y⁻¹ ∈ S := by
      have := QuotientGroup.eq.1 hxy
      simpa using this
    refine ⟨⟨y * x⁻¹, by simpa using S.inv_mem h⟩, ?_⟩
    show y * x⁻¹ * x = y
    group
  · let w : translationDomain S T → S := fun z => ⟨(z : T × T).2 * (z : T × T).1⁻¹, by
      obtain ⟨g, hg⟩ := z.2
      rw [← hg]
      show (g : T) * (z : T × T).1 * (z : T × T).1⁻¹ ∈ S
      simp⟩
    have hw : Continuous w := ((continuous_subtype_val.snd.mul
      continuous_subtype_val.fst.inv)).subtype_mk _
    refine hw.congr fun z => (translationFunction_eq hfree ?_).symm
    show (z : T × T).2 * (z : T × T).1⁻¹ * (z : T × T).1 = (z : T × T).2
    group
  · obtain ⟨U, hU, hq, τ, hτ, hτq⟩ := hsec q
    exact ⟨U, hU, hq, fun u => (τ u)⁻¹, hτ.inv, fun u => by
      show ((((τ u)⁻¹)⁻¹ : T) : T ⧸ S) = u
      rw [inv_inv, hτq]⟩

/-- **Contractible coset spaces** (the hypotheses of Bredon, *Introduction to Compact
Transformation Groups*, Theorem V.3.3 (p. 237)). Let `S` be a subgroup of the topological group
`T` such that `T → T ⧸ S` has local cross sections and `T ⧸ S` is paracompact Hausdorff. If the
inclusion `S ↪ T` is a homotopy equivalence, then `T ⧸ S` is contractible. -/
theorem contractibleSpace_of_homotopyEquiv [T2Space (T ⧸ S)] [ParacompactSpace (T ⧸ S)]
    (hsec : ∀ q : T ⧸ S, ∃ U : Set (T ⧸ S), IsOpen U ∧ q ∈ U ∧
      ∃ τ : U → T, Continuous τ ∧ ∀ u, (τ u : T ⧸ S) = u)
    (e : ContinuousMap.HomotopyEquiv S T) (he : ∀ s, e s = (s : T)) :
    ContractibleSpace (T ⧸ S) := by
  have hT := hasEquivariantCharts_cosetInv hsec
  obtain ⟨π, hi, hs⟩ := Dold.exists_partition_of_paracompact hT
  obtain ⟨F, hF⟩ := Dold.associated S π hi hs e fun g s => by
    rw [he, he]
    rfl
  let P := BalancedProduct S T S
  let Q := BalancedProduct S T T
  -- `[t, s] ↦ t⁻¹ s` and `[t, t'] ↦ t⁻¹ t'`
  let rP : C(P, T) := ⟨Quotient.lift (fun z : T × S => z.1⁻¹ * z.2) fun _ z ⟨g, h⟩ => by
      rw [← h]
      show ((g : T) * z.1)⁻¹ * ((g : T) * z.2) = z.1⁻¹ * z.2
      group,
    (continuous_fst.inv.mul (continuous_subtype_val.comp continuous_snd)).quotient_lift _⟩
  let rQ : C(Q, T) := ⟨Quotient.lift (fun z : T × T => z.1⁻¹ * z.2) fun _ z ⟨g, h⟩ => by
      rw [← h]
      show ((g : T) * z.1)⁻¹ * ((g : T) * z.2) = z.1⁻¹ * z.2
      group,
    (continuous_fst.inv.mul continuous_snd).quotient_lift _⟩
  let h₁ : C(T, P) := ⟨fun u => BalancedProduct.mk S u⁻¹ (1 : S),
    continuous_quotient_mk'.comp (continuous_inv.prodMk continuous_const)⟩
  let β : C(Q, T ⧸ S) := ⟨Quotient.lift (fun z : T × T => ((z.1⁻¹ : T) : T ⧸ S))
      fun _ z ⟨g, h⟩ => by
        rw [← h]
        exact hT.proj_smul g z.1,
    (QuotientGroup.continuous_mk.comp continuous_fst.inv).quotient_lift _⟩
  let sec : C(T ⧸ S, Q) := ⟨Quotient.lift (fun t : T => BalancedProduct.mk S t⁻¹ t⁻¹)
      fun a b hab => BalancedProduct.mk_eq_mk_iff.mpr
        ⟨⟨a⁻¹ * b, QuotientGroup.leftRel_apply.1 hab⟩, by
          show a⁻¹ * b * b⁻¹ = a⁻¹
          group, by
          show a⁻¹ * b * b⁻¹ = a⁻¹
          group⟩,
    (continuous_quotient_mk'.comp (continuous_inv.prodMk continuous_inv)).quotient_lift _⟩
  have hrQF : rQ.comp F.toFun = rP := ContinuousMap.ext fun z =>
    Quotient.inductionOn z fun w => by
      show rQ (F (BalancedProduct.mk S w.1 w.2)) = rP (BalancedProduct.mk S w.1 w.2)
      rw [hF, he]
      rfl
  have hh₁ : h₁.comp rP = ContinuousMap.id P := ContinuousMap.ext fun z =>
    Quotient.inductionOn z fun w => by
      show BalancedProduct.mk S (w.1⁻¹ * w.2)⁻¹ (1 : S) = BalancedProduct.mk S w.1 w.2
      refine BalancedProduct.mk_eq_mk_iff.mpr ⟨w.2⁻¹, ?_, ?_⟩
      · show ((w.2⁻¹ : S) : T) * w.1 = (w.1⁻¹ * w.2)⁻¹
        simp
      · show w.2⁻¹ * w.2 = 1
        group
  -- `rQ ≃ rP ∘ F⁻¹`, hence `F ∘ h₁ ∘ rQ ≃ id_Q`
  have h1 : rQ.Homotopic (rP.comp F.invFun) := by
    have := (Homotopic.refl rQ).comp F.right_inv.symm
    rwa [ContinuousMap.comp_id, ← ContinuousMap.comp_assoc, hrQF] at this
  have h2 : ((F.toFun.comp h₁).comp rQ).Homotopic (ContinuousMap.id Q) := by
    refine ((Homotopic.refl (F.toFun.comp h₁)).comp h1).trans ?_
    rw [← ContinuousMap.comp_assoc, ContinuousMap.comp_assoc F.toFun,
      hh₁, ContinuousMap.comp_id]
    exact F.right_inv
  have h3 := (Homotopic.refl β).comp (h2.comp (Homotopic.refl sec))
  have hβ : β.comp sec = ContinuousMap.id (T ⧸ S) := ContinuousMap.ext fun q =>
    QuotientGroup.induction_on q fun t => by
      show (((t⁻¹)⁻¹ : T) : T ⧸ S) = ((t : T) : T ⧸ S)
      rw [inv_inv]
  have hc : β.comp ((((F.toFun.comp h₁).comp rQ)).comp sec) =
      ContinuousMap.const _ (β (F (h₁ 1))) := ContinuousMap.ext fun q =>
    QuotientGroup.induction_on q fun t => by
      show β (F (h₁ ((t⁻¹)⁻¹ * t⁻¹))) = β (F (h₁ 1))
      rw [inv_inv, mul_inv_cancel]
  rw [ContinuousMap.id_comp, hβ, hc] at h3
  exact (contractible_iff_id_nullhomotopic _).mpr ⟨_, h3.symm⟩

end TopComb
