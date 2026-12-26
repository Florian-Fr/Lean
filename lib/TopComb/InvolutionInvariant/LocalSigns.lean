module

public import TopComb.BaseBordism.ComponentForms
public import TopComb.BaseBordism.ThomHomology
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Noncompact

@[expose] public section

/-!
# The index is determined by local signs

Let `Y` be a closed manifold of dimension `d = 2m`, not necessarily connected or orientable, and let
`φ` be a functional on `Hᵈ(Y; ℝ)`. The restriction of `φ` to the image of `Hᵈ(Y, Y ∖ y; ℝ)` is the
local value of `φ` at the point `y`. Two functionals whose local values at each point differ by a
positive factor give forms `(a, b) ↦ φ(a ⌣ b)` with the same index
(`TopComb.InvolutionInvariant.cupIndex_eq_of_localSigns`). In particular the index of an oriented
manifold depends only on the signs of the orientation at the points.
-/

noncomputable section

open Set Topology TopologicalSpace Function TauCeti Module CategoryTheory
open TopComb.FramedManifolds TopComb.BaseBordism

namespace TopComb.InvolutionInvariant

variable {Y G : Type} [TopologicalSpace Y] [T2Space Y] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [FiniteDimensional ℝ G] [ChartedSpace G Y] {m d : ℕ}

/-- The inclusion of a subset. -/
abbrev incl (A : Set Y) : C(A, Y) := ⟨Subtype.val, continuous_subtype_val⟩

/-- **A connected manifold without a point has no cohomology in the top degree.** -/
theorem subsingleton_absH_compl_singleton [PreconnectedSpace Y] (hG : finrank ℝ G = d) (y : Y) :
    Subsingleton (AbsH ℝ ({y}ᶜ : Set Y) d) := by
  let U : Opens Y := ⟨{y}ᶜ, isOpen_compl_singleton⟩
  have : LocallyConnectedSpace Y := ChartedSpace.locallyConnectedSpace G Y
  have : LocallyConnectedSpace U := U.isOpen.locallyConnectedSpace
  have h := isZero_singularHomology_of_forall_not_isCompact_connectedComponent (M := U) (E := G)
    (ModuleCat.of ℝ ℝ) hG (fun x hx ↦ by
      have h₁ : IsOpen (Subtype.val '' connectedComponent x : Set Y) :=
        U.isOpen.isOpenMap_subtype_val _ isOpen_connectedComponent
      have h₂ : IsClosed (Subtype.val '' connectedComponent x : Set Y) :=
        (hx.image continuous_subtype_val).isClosed
      have h₃ := IsClopen.eq_univ ⟨h₂, h₁⟩ ⟨x.1, x, mem_connectedComponent, rfl⟩
      obtain ⟨z, -, hz⟩ := h₃.symm.subset (mem_univ y)
      exact z.2 hz) le_rfl
  exact (Volovikov.isZero_singularHomology_iff_subsingleton_singularCohomology ℝ
    (TopCat.of U) d).1 h

/-- A class is determined by its restrictions to an open and closed subset and its complement. -/
theorem absH_ext_of_isClopen {X : Type} [TopologicalSpace X] {V : Set X} (hV : IsClopen V) {n : ℕ}
    {x x' : AbsH ℝ X n} (h₁ : absPull (incl V) n x = absPull (incl V) n x')
    (h₂ : absPull (incl Vᶜ) n x = absPull (incl Vᶜ) n x') : x = x' := by
  let A : Bool → Set X := fun i ↦ if i then V else Vᶜ
  refine (bijective_familyPull (k := ℝ) (fun i ↦ incl (A i)) (fun i ↦ ?_)
    ⟨?_, fun z ↦ ?_⟩ n).1 (funext fun i ↦ ?_)
  · cases i
    exacts [hV.compl.isOpen.isOpenEmbedding_subtypeVal, hV.isOpen.isOpenEmbedding_subtypeVal]
  · rintro ⟨i, z, hz⟩ ⟨j, w, hw⟩ h
    obtain rfl : z = w := h
    cases i <;> cases j
    exacts [rfl, absurd hw hz, absurd hz hw, rfl]
  · by_cases hz : z ∈ V
    exacts [⟨⟨true, z, hz⟩, rfl⟩, ⟨⟨false, z, hz⟩, rfl⟩]
  · cases i
    exacts [h₂, h₁]

/-- **Local classes**: a class of the top degree that vanishes outside the component `U` of `Y`
comes from `Hᵈ(Y, Y ∖ y; ℝ)`, for each point `y` of `U`. -/
theorem exists_toAbs_eq_of_component (hG : finrank ℝ G = d) (U : Opens Y) [ConnectedSpace U]
    (hU : IsClosed (U : Set Y)) {y : Y} (hy : y ∈ U) (x : AbsH ℝ Y d)
    (hx : absPull (incl (U : Set Y)ᶜ) d x = 0) :
    ∃ s : PairH ℝ Y ({y}ᶜ : Set Y) d, toAbs _ d s = x := by
  refine (absPull_val_eq_zero_iff _ d x).1 ?_
  let V : Set ({y}ᶜ : Set Y) := {z | z.1 ∈ U}
  have hV : IsClopen V := IsClopen.preimage ⟨hU, U.isOpen⟩ continuous_subtype_val
  refine absH_ext_of_isClopen hV ?_ ?_
  · rw [map_zero, absPull_absPull]
    let q : C(V, ({(⟨y, hy⟩ : U)}ᶜ : Set U)) :=
      ⟨fun z ↦ ⟨⟨z.1.1, z.2⟩, fun h ↦ z.1.2 (congrArg Subtype.val h)⟩, by fun_prop⟩
    have := subsingleton_absH_compl_singleton (G := G) hG (⟨y, hy⟩ : U)
    have h := absPull_absPull (k := ℝ) q ((incl (U : Set Y)).comp (incl {(⟨y, hy⟩ : U)}ᶜ)) d x
    rw [Subsingleton.elim (absPull ((incl (U : Set Y)).comp _) d x) 0, map_zero] at h
    exact h.symm
  · rw [map_zero, absPull_absPull]
    let q : C((Vᶜ : Set ({y}ᶜ : Set Y)), ((U : Set Y)ᶜ : Set Y)) :=
      ⟨fun z ↦ ⟨z.1.1, z.2⟩, by fun_prop⟩
    have h := absPull_absPull (k := ℝ) q (incl (U : Set Y)ᶜ) d x
    rw [hx, map_zero] at h
    exact h.symm

/-- A class of an open and closed subset, extended by zero. -/
theorem exists_extension_of_isClopen {X : Type} [TopologicalSpace X] {V : Set X} (hV : IsClopen V)
    (n : ℕ) : ∃ σ : AbsH ℝ V n →ₗ[ℝ] AbsH ℝ X n,
      (∀ x, absPull (incl V) n (σ x) = x) ∧ ∀ x, absPull (incl Vᶜ) n (σ x) = 0 := by
  classical
  let A : Bool → Set X := fun i ↦ if i then V else Vᶜ
  let e := LinearEquiv.ofBijective _ (bijective_familyPull (k := ℝ) (fun i ↦ incl (A i))
    (fun i ↦ by
      cases i
      exacts [hV.compl.isOpen.isOpenEmbedding_subtypeVal, hV.isOpen.isOpenEmbedding_subtypeVal])
    ⟨by
      rintro ⟨i, z, hz⟩ ⟨j, w, hw⟩ h
      obtain rfl : z = w := h
      cases i <;> cases j
      exacts [rfl, absurd hw hz, absurd hz hw, rfl], fun z ↦ by
      by_cases hz : z ∈ V
      exacts [⟨⟨true, z, hz⟩, rfl⟩, ⟨⟨false, z, hz⟩, rfl⟩]⟩ n)
  have he (x) (i) : e x i = absPull (incl (A i)) n x := rfl
  let i₁ : AbsH ℝ V n →ₗ[ℝ] ∀ i, AbsH ℝ (A i) n :=
    LinearMap.single ℝ (fun i ↦ AbsH ℝ (A i) n) true
  refine ⟨e.symm.toLinearMap ∘ₗ i₁, fun x ↦ ?_, fun x ↦ ?_⟩
  · refine (he _ true).symm.trans ((congrFun (e.apply_symm_apply (i₁ x)) true).trans ?_)
    exact Pi.single_eq_same (M := fun i ↦ AbsH ℝ (A i) n) true x
  · refine (he _ false).symm.trans ((congrFun (e.apply_symm_apply (i₁ x)) false).trans ?_)
    exact Pi.single_eq_of_ne (M := fun i ↦ AbsH ℝ (A i) n) (i := true) (i' := false)
      Bool.false_ne_true x

variable (G) in
include G in
/-- **The index is determined by the local signs.** Let `φ` and `φ'` be functionals on the
cohomology of a closed manifold `Y` in the degree `d = dim Y = 2m`. If for each point `y` the
restrictions of `φ` and `φ'` to `Hᵈ(Y, Y ∖ y; ℝ)` differ by a positive factor, then the forms
`(a, b) ↦ φ(a ⌣ b)` and `(a, b) ↦ φ'(a ⌣ b)` on `Hᵐ(Y; ℝ)` have the same index. -/
theorem cupIndex_eq_of_localSigns [CompactSpace Y] (hG : finrank ℝ G = d) (h : m + m = d)
    {φ φ' : AbsH ℝ Y d →ₗ[ℝ] ℝ}
    (H : ∀ y : Y, ∃ c : ℝ, 0 < c ∧ ∀ s : PairH ℝ Y ({y}ᶜ : Set Y) d,
      φ' (toAbs _ d s) = c * φ (toAbs _ d s)) : cupIndex h φ' = cupIndex h φ := by
  classical
  obtain ⟨ι, _, U, hU₁, hU₂, hU₃, hU⟩ := exists_components (Y := Y) G
  let s (i) : C(U i, Y) := incl (U i : Set Y)
  have hs (i) : IsOpenEmbedding (s i) := (U i).isOpenEmbedding'
  let e (n : ℕ) := LinearEquiv.ofBijective _ (bijective_familyPull (k := ℝ) s hs hU n)
  have he (n : ℕ) (x : AbsH ℝ Y n) (i : ι) : e n x i = absPull (s i) n x := rfl
  have hUc (i) : IsClopen (U i : Set Y) :=
    ⟨(isCompact_iff_compactSpace.2 (hU₁ i)).isClosed, (U i).isOpen⟩
  choose σ hσ hσ' using fun (n : ℕ) (i : ι) ↦ exists_extension_of_isClopen (hUc i) n
  have hσs (n : ℕ) (i : ι) (x) : e n (σ n i x) = Pi.single i x := funext fun j ↦ by
    rw [he]
    rcases eq_or_ne j i with rfl | hj
    · rw [Pi.single_eq_same]
      exact hσ n j x
    · rw [Pi.single_eq_of_ne hj]
      let q : C(U j, ((U i : Set Y)ᶜ : Set Y)) := ⟨fun z ↦ ⟨z.1, fun hz ↦ hj
        (congrArg Sigma.fst (hU.1 (a₁ := ⟨j, z⟩) (a₂ := ⟨i, ⟨z.1, hz⟩⟩) rfl))⟩, by fun_prop⟩
      have h := absPull_absPull (k := ℝ) q (incl (U i : Set Y)ᶜ) n (σ n i x)
      rw [hσ', map_zero] at h
      exact h.symm
  have key (i : ι) : ∃ c : ℝ, 0 < c ∧ ∀ x, φ' (σ d i x) = c * φ (σ d i x) := by
    obtain ⟨y⟩ := (hU₂ i).toNonempty
    obtain ⟨c, hc, hcs⟩ := H y
    refine ⟨c, hc, fun x ↦ ?_⟩
    obtain ⟨t, ht⟩ := exists_toAbs_eq_of_component hG (U i) (hUc i).isClosed y.2 (σ d i x)
      (hσ' d i x)
    rw [← ht, hcs]
  choose c hc hcφ using key
  have hdec (n : ℕ) (x : AbsH ℝ Y n) : x = ∑ i, σ n i (absPull (s i) n x) := (e n).injective (by
    rw [map_sum]
    simp only [hσs]
    exact (Finset.univ_sum_single (e n x)).symm)
  let T₀ : (∀ i, AbsH ℝ (U i) m) ≃ₗ[ℝ] ∀ i, AbsH ℝ (U i) m := LinearEquiv.piCongrRight fun i ↦
    LinearEquiv.smulOfNeZero ℝ _ (√(c i)) (Real.sqrt_pos.2 (hc i)).ne'
  let T : AbsH ℝ Y m ≃ₗ[ℝ] AbsH ℝ Y m := (e m).trans (T₀.trans (e m).symm)
  have hT (x) (i) : absPull (s i) m (T x) = √(c i) • absPull (s i) m x :=
    congrFun ((e m).apply_symm_apply (T₀ (e m x))) i
  refine quadIndex_eq_of_linearEquiv T fun x ↦ ?_
  rw [cupForm_apply, cupForm_apply, hdec d (cohomologyCup h (T x) (T x)),
    hdec d (cohomologyCup h x x), map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hcφ, absPull_cohomologyCup, absPull_cohomologyCup, hT, map_smul, map_smul (cohomologyCup h),
    LinearMap.smul_apply, smul_smul, Real.mul_self_sqrt (hc i).le, map_smul, map_smul, smul_eq_mul]

end TopComb.InvolutionInvariant
