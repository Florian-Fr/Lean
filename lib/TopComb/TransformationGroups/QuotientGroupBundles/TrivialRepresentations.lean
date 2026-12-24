module

public import TopComb.TransformationGroups.QuotientGroupBundles.Universal
public import TopComb.TransformationGroups.SmoothBundles.FixedPointSplitting
public import TopComb.TransformationGroups.UnitaryOverDiskGroup

/-!
# The classifying space for the quotient of the acting group

Let `Γ` be a compact Lie group, `Λ` a closed normal subgroup and `B` the base of a universal
`(Γ, U(n))`-bundle `P → B`. Let `Z ⊆ B^Λ` be the subspace of the points over which `Λ` acts
trivially on the fibres of the universal complex vector bundle `P ×_{U(n)} ℂⁿ`.

* `TopComb.IsTwistedBundle.proj_mem_trivialClass_iff`: `Z` consists of the points over which `Λ`
  acts trivially on `P`;
* `TopComb.IsTwistedBundle.IsUniversal.exists_isUniversal_trivialClass`: the restriction of `P` to
  `Z` is a universal `(Γ/Λ, U(n))`-bundle, so `Z` is a model of `B(Γ/Λ, U(n))`;
* `TopComb.IsTwistedBundle.IsUniversal.nonempty_trivialClass_prod_equiv`: `Z × Y` and
  `B(Γ/Λ, U(n)) × Y` are `Γ`-homotopy equivalent for every `Γ`-space `Y` and every model of the
  classifying space.

These statements belong to T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), p. 70.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Bundle Matrix

namespace TopComb

open LinearBundle TwistedBundle EquivariantVectorBundle

universe t

variable {Γ : Type t} [Group Γ] [TopologicalSpace Γ] {Λ : Subgroup Γ} [Λ.Normal] {n : ℕ}
  {P B : Type t} [TopologicalSpace P] [MulAction (unitaryGroup (Fin n) ℂ) P] [MulAction Γ P]
  [TopologicalSpace B] [MulAction Γ B] {p : P → B}

namespace IsTwistedBundle

/-- `Λ` acts trivially on the fibre of `P ×_{U(n)} ℂⁿ` over `p x` if and only if it fixes `x`. -/
theorem proj_mem_trivialClass_iff (h : IsTwistedBundle (1 : Γ →* MulAut (unitaryGroup (Fin n) ℂ)) p)
    (x : P) : p x ∈ classSubspace h.unitaryBundle (trivialClass Λ) ↔ ∀ a ∈ Λ, a • x = x := by
  obtain ⟨L, hL⟩ := h.exists_vectorPoint_equiv (unitaryRep n) (continuous_unitaryRep n) x
  constructor
  · rintro ⟨hx, hv⟩ a ha
    have h1 : p x = p (a • x) := ((h.proj_smul a x).trans (hx ⟨a, ha⟩)).symm
    obtain ⟨g, hg⟩ := h.principal.exists_smul_eq h1
    have h2 (v : Fin n → ℂ) : unitaryRep n g⁻¹ v = v := by
      have h3 := h.vectorPoint_smul (unitaryRep n) (continuous_unitaryRep n) g x
        (unitaryRep n g⁻¹ v)
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self, hg,
        ← h.smul_vectorPoint, hL, hL] at h3
      have h4 := mk_fiberRep h.unitaryBundle Λ.subtype (p x) hx ⟨a, ha⟩ (L v)
      rw [hv ⟨a, ha⟩] at h4
      exact L.injective (TotalSpace.mk_injective (F := Unit) (p x) (h4.trans h3)).symm
    have h5 : g⁻¹ = 1 := Subtype.ext (Matrix.mulVec_injective (funext fun v ↦
      (h2 v).trans (Matrix.one_mulVec v).symm))
    rw [← hg, inv_eq_one.1 h5, one_smul]
  · intro hx
    refine ⟨fun a ↦ (h.proj_smul a x).symm.trans (congrArg p (hx a a.2)), fun a ↦ ?_⟩
    refine LinearMap.ext fun w ↦ TotalSpace.mk_injective (F := Unit) (p x) ?_
    obtain ⟨v, rfl⟩ := L.surjective w
    refine (mk_fiberRep h.unitaryBundle Λ.subtype (p x) _ a (L v)).trans ?_
    rw [← hL]
    refine (h.smul_vectorPoint _ _ (a : Γ) x v).trans ?_
    rw [hx a a.2, hL]
    rfl

variable [IsTopologicalGroup Γ] [CompactSpace Γ]
  {h : IsTwistedBundle (1 : Γ →* MulAut (unitaryGroup (Fin n) ℂ)) p}

/-- **A model for `B(Γ/Λ, U(n))`** (tom Dieck, *Transformation Groups*, p. 70). Let `P → B` be a
universal `(Γ, U(n))`-bundle and `Z ⊆ B^Λ` the subspace of the points over which `Λ` acts trivially
on the fibres of the universal vector bundle. The restriction of `P` to `Z` is a universal
`(Γ/Λ, U(n))`-bundle. -/
theorem IsUniversal.exists_isUniversal_trivialClass (hu : h.IsUniversal)
    (hΓ : TopologicalGroup.IsFiniteDimRealLieGroup Γ) (hΛ : IsClosed (Λ : Set Γ)) :
    letI Z := classSubspace h.unitaryBundle (trivialClass Λ)
    letI := fixedPartBaseAction (Λ := Λ) h h.proj_mem_trivialClass_iff
    letI := fixedPartAction (Λ := Λ) h h.proj_mem_trivialClass_iff
    letI := fixedPartStructureAction h Z
    ∃ h' : IsTwistedBundle (1 : (Γ ⧸ Λ) →* MulAut (unitaryGroup (Fin n) ℂ)) (fixedPartProj h Z),
      h'.IsUniversal :=
  exists_isUniversal_fixedPart hΓ (isFiniteDimRealLieGroup_unitaryGroup _) hΛ hu
    h.proj_mem_trivialClass_iff

/-- The subspace `Z` and the base `B'` of any universal `(Γ/Λ, U(n))`-bundle: for every `Γ`-space
`Y` the spaces `Z × Y` and `B' × Y` are `Γ`-homotopy equivalent. Here `Γ` acts on `B'` through
`Γ/Λ`. -/
theorem IsUniversal.nonempty_trivialClass_prod_equiv (hu : h.IsUniversal)
    (hΓ : TopologicalGroup.IsFiniteDimRealLieGroup Γ) (hΛ : IsClosed (Λ : Set Γ))
    {P' B' : Type*} [TopologicalSpace P'] [MulAction (unitaryGroup (Fin n) ℂ) P']
    [MulAction (Γ ⧸ Λ) P'] [TopologicalSpace B'] [MulAction (Γ ⧸ Λ) B'] {p' : P' → B'}
    {h' : IsTwistedBundle (1 : (Γ ⧸ Λ) →* MulAut (unitaryGroup (Fin n) ℂ)) p'}
    (hu' : h'.IsUniversal) (Y : Type*) [TopologicalSpace Y] [MulAction Γ Y] :
    letI := MulAction.compHom B' (QuotientGroup.mk' Λ)
    Nonempty (EquivariantHomotopyEquiv Γ
      (classSubspace h.unitaryBundle (trivialClass Λ) × Y) (B' × Y)) := by
  let := MulAction.compHom B' (QuotientGroup.mk' Λ)
  let Z := classSubspace h.unitaryBundle (trivialClass Λ)
  let := fixedPartBaseAction (Λ := Λ) h h.proj_mem_trivialClass_iff
  let := fixedPartAction (Λ := Λ) h h.proj_mem_trivialClass_iff
  let := fixedPartStructureAction h Z
  obtain ⟨h₁, hu₁⟩ := hu.exists_isUniversal_trivialClass hΓ hΛ
  obtain ⟨e⟩ := hu₁.nonempty_base_equiv hu'
  obtain ⟨H⟩ := id e.left_inv
  obtain ⟨H'⟩ := id e.right_inv
  refine ⟨⟨⟨⟨fun z ↦ (e.toFun z.1, z.2), by fun_prop⟩, fun γ z ↦
      Prod.ext (e.toFun.map_smul (γ : Γ ⧸ Λ) z.1) rfl⟩,
    ⟨⟨fun z ↦ (e.invFun z.1, z.2), by fun_prop⟩, fun γ z ↦
      Prod.ext (e.invFun.map_smul (γ : Γ ⧸ Λ) z.1) rfl⟩, ?_, ?_⟩⟩
  · refine ⟨⟨⟨⟨fun z ↦ (H.toHomotopy (z.1, z.2.1), z.2.2), ?_⟩, fun z ↦ ?_, fun z ↦ ?_⟩,
      fun t γ z ↦ Prod.ext (H.prop' t (γ : Γ ⧸ Λ) z.1) rfl⟩⟩
    · exact (H.toHomotopy.continuous.comp (continuous_fst.prodMk
        (continuous_fst.comp continuous_snd))).prodMk (continuous_snd.comp continuous_snd)
    · exact Prod.ext (H.toHomotopy.apply_zero z.1) rfl
    · exact Prod.ext (H.toHomotopy.apply_one z.1) rfl
  · refine ⟨⟨⟨⟨fun z ↦ (H'.toHomotopy (z.1, z.2.1), z.2.2), ?_⟩, fun z ↦ ?_, fun z ↦ ?_⟩,
      fun t γ z ↦ Prod.ext (H'.prop' t (γ : Γ ⧸ Λ) z.1) rfl⟩⟩
    · exact (H'.toHomotopy.continuous.comp (continuous_fst.prodMk
        (continuous_fst.comp continuous_snd))).prodMk (continuous_snd.comp continuous_snd)
    · exact Prod.ext (H'.toHomotopy.apply_zero z.1) rfl
    · exact Prod.ext (H'.toHomotopy.apply_one z.1) rfl

end IsTwistedBundle

end TopComb
