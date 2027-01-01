module

public import TopComb.RipsOperations.Coupling

/-!
# The projections onto the factors induce a cohomology isomorphism

For infinite complexes, the product topology need not be the weak topology.
The proof compares the compactly generated product and uses that refining
the topology in this way preserves weak homotopy groups.
-/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex CategoryTheory Topology TauCeti
open TopComb.OperationStability
open scoped Classical

universe u

namespace TopComb.RipsOperations.Box

variable {α β γ : Type u} {K : AbstractSimplicialComplex α}
  {L : AbstractSimplicialComplex β} {M : AbstractSimplicialComplex γ}

theorem continuous_of_finite_support {T : Type*} [TopologicalSpace T] (f : T → M.Realization)
    (s : Finset γ) (hf : ∀ t, (f t).val.support ⊆ s)
    (hc : ∀ i, Continuous (fun t => (f t).val i)) : Continuous f := by
  let S := {z : M.Realization | (z.val.support : Set γ) ⊆ (s : Set γ)}
  let g : T → S := fun t => ⟨f t, fun _ hi => hf t hi⟩
  have hS : IsCompact S := M.isCompact_setOf_support_subset s s.finite_toSet
  have hg : Continuous g := by
    rw [(M.isClosedEmbedding_realization_coe_restrict hS).isEmbedding.continuous_iff]
    exact continuous_pi hc
  exact continuous_subtype_val.comp hg

theorem finite_support {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {f : T → M.Realization} (hf : Continuous f) :
    ∃ s : Finset γ, ∀ t, (f t).val.support ⊆ s := by
  obtain ⟨s, hs⟩ := exists_finset_support_subset_of_isCompact (isCompact_range hf)
  exact ⟨s, fun t => hs _ ⟨t, rfl⟩⟩

theorem continuous_coord {T : Type*} [TopologicalSpace T] {f : T → M.Realization}
    (hf : Continuous f) (i : γ) : Continuous (fun t => (f t).val i) :=
  (continuous_apply i).comp ((continuous_realization_coe M).comp hf)

variable [DecidableEq α] [DecidableEq β] (B : Box K L M)

/-- The compactly generated product of the realizations. -/
abbrev refined (K : AbstractSimplicialComplex α) (L : AbstractSimplicialComplex β) :=
  WithGeneratedByTopology (fun T : CompHaus.{u} => T) (K.Realization × L.Realization)

/-- The marginal map into the compactly generated product. -/
def project : C(M.Realization, refined K L) :=
  ⟨WithGeneratedByTopology.equiv.symm ∘ B.marginal, by
    apply continuous_iff_faceInclusion.mpr
    intro s
    rw [Function.comp_assoc]
    exact (IsGeneratedBy.equiv_symm_comp_continuous_iff _ _).mpr
      (B.marginal.continuous.comp (M.continuous_faceInclusion s))⟩

/-- The section defined by multiplying barycentric coordinates, continuous on
the compactly generated product. -/
def join : C(refined K L, M.Realization) :=
  ⟨fun z => B.couple z.1 z.2, by
    apply (IsGeneratedBy.continuous_iff (fun T : CompHaus.{u} => T) _).mpr
    intro T f
    have hf := WithGeneratedByTopology.continuous_equiv.comp f.continuous
    obtain ⟨s, hs⟩ := finite_support hf.fst
    obtain ⟨t, ht⟩ := finite_support hf.snd
    refine continuous_of_finite_support _ ((s ×ˢ t).image B.pair) (fun a =>
      (B.support_weights _ _).trans (Finset.image_mono _ (Finset.product_subset_product
        (hs a) (ht a)))) ?_
    exact fun i => (continuous_coord hf.fst _).mul (continuous_coord hf.snd _)⟩

theorem box_contains (z : M.Realization) :
    z.val.support ⊆ ((B.marginal z).1.val.support ×ˢ
      (B.marginal z).2.val.support).image B.pair := by
  have hz : 0 ≤ z.val := fun i => Realization.nonneg M z i
  rw [B.left_val, B.right_val, Finsupp.support_mapDomain_of_nonneg hz,
    Finsupp.support_mapDomain_of_nonneg hz]
  intro i hi
  refine Finset.mem_image.mpr ⟨B.pair.symm i, Finset.mem_product.mpr ?_, by simp⟩
  rw [← B.fst, ← B.snd, Equiv.apply_symm_apply]
  exact ⟨Finset.mem_image_of_mem _ hi, Finset.mem_image_of_mem _ hi⟩

theorem segment_mem (z : M.Realization) (t : unitInterval) :
    (1 - (t : ℝ)) • z.val + (t : ℝ) • (B.join (B.project z)).val ∈
      M.standardGeometricComplex.space := by
  apply mem_realization_iff.mpr
  refine ⟨_, B.face _ (support_mem K (B.marginal z).1) _
    (support_mem L (B.marginal z).2), ?_⟩
  rw [Finset.coe_image]
  apply convex_convexHull ℝ _
    (mem_standardSimplex_iff.mpr
      ⟨Realization.nonneg M z, Realization.sum_eq_one M z, B.box_contains z⟩)
    (mem_standardSimplex_iff.mpr
      ⟨Realization.nonneg M _, Realization.sum_eq_one M _, B.support_weights _ _⟩)
    (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel _ _)

/-- The segment from the original weights to the independent distribution
stays in one simplex. Continuity is tested one closed simplex at a time. -/
def deform : (ContinuousMap.id M.Realization).Homotopy (B.join.comp B.project) where
  toFun z := ⟨_, B.segment_mem z.2 z.1⟩
  continuous_toFun := by
    apply continuous_prod_iff_faceInclusion.mpr
    intro σ
    have hf := M.continuous_faceInclusion σ
    have hg := B.join.continuous.comp (B.project.continuous.comp hf)
    obtain ⟨s, hs⟩ := finite_support hf
    obtain ⟨t, ht⟩ := finite_support hg
    refine continuous_of_finite_support _ (s ∪ t) (fun p => ?_) (fun i => ?_)
    · exact Finset.Subset.trans Finsupp.support_add (Finset.union_subset_union
        (Finset.Subset.trans Finsupp.support_smul (hs p.2))
        (Finset.Subset.trans Finsupp.support_smul (ht p.2)))
    · have ha := (continuous_coord hf i).comp (continuous_snd (X := unitInterval))
      have hb := (continuous_coord hg i).comp (continuous_snd (X := unitInterval))
      have hc := continuous_subtype_val.comp (continuous_fst (X := unitInterval)
        (Y := StandardSimplex σ.val))
      simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
      exact ((continuous_const.sub hc).mul ha).add (hc.mul hb)
  map_zero_left z := Subtype.ext (by simp)
  map_one_left z := Subtype.ext (by simp)

/-- The two projections together induce an isomorphism on ordinary singular
cohomology, even for infinite vertex sets. -/
theorem marginal_iso (k : Type u) [Field k] (n : ℕ) :
    IsIso (pull k n (TopCat.ofHom B.marginal)) := by
  let f := TopCat.ofHom B.project
  let g := TopCat.ofHom B.join
  have e : g ≫ f = 𝟙 _ := by
    ext z
    exact congrArg (WithGeneratedByTopology.equiv (X := fun T : CompHaus.{u} => T)).symm
      (B.marginal_couple z.1 z.2)
  have h : ContinuousMap.Homotopic (𝟙 _ : TopCat.of M.Realization ⟶ _).hom (f ≫ g).hom :=
    ⟨B.deform⟩
  have hf : IsIso (pull k n f) := by
    refine ⟨pull k n g, ?_, ?_⟩
    · unfold pull
      rw [← TopCat.singularCohomologyMap_comp, e, TopCat.singularCohomologyMap_id]
    · refine Eq.trans (TopCat.singularCohomologyMap_comp _ _ _).symm ?_
      refine (pull_homotopic k n h).symm.trans ?_
      exact TopCat.singularCohomologyMap_id _ _
  let c : TopCat.of (refined K L) ⟶ TopCat.of (K.Realization × L.Realization) :=
    (GeneratedByTopCat.adjCounit (X := fun T : CompHaus.{u} => T)).app
      (TopCat.of (K.Realization × L.Realization))
  have hc : IsIso (pull k n c) :=
    pull_iso k n (isWeakHomotopyEquivalence_compactlyGeneratedCounit _)
  change IsIso (pull k n (f ≫ c))
  unfold pull
  rw [TopCat.singularCohomologyMap_comp]
  exact (asIso (pull k n c) ≪≫ asIso (pull k n f)).isIso_hom

end TopComb.RipsOperations.Box
