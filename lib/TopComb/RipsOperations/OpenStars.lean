module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Star.Retraction

/-!
# Open stars for a pair of vertex sets

A face meeting both sides can be coned to the distinguished vertex in a Rips
complex of a metric wedge. The open stars of the two sides then have contractible
intersection. This supplies an open cover for Theorem A of arXiv:2503.17130.
-/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex
open scoped Classical ContinuousMap

namespace TopComb.RipsOperations

variable {ι : Type*} (K : AbstractSimplicialComplex ι) (A B : Set ι)

/-- A face touching both sides admits the additional vertex `p`. -/
def Mixed (p : ι) : Prop :=
  ∀ s ∈ K, (∃ x ∈ s, x ∈ A) → (∃ y ∈ s, y ∈ B) → insert p s ∈ K

theorem stars_cover (h : ∀ i, i ∈ A ∨ i ∈ B) :
    K.openStarRealizationSet A ∪ K.openStarRealizationSet B = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨i, hi⟩ := K.exists_mem_openStarRealization x
  rw [Set.mem_union, mem_openStarRealizationSet, mem_openStarRealizationSet]
  rw [mem_openStarRealization] at hi
  exact (h i).imp (fun ha => ⟨i, ha, hi⟩) (fun hb => ⟨i, hb, hi⟩)

/-- The overlap of the two open vertex stars. -/
def overlap := K.openStarRealizationSet A ∩ K.openStarRealizationSet B

theorem meets {x : K.Realization} (hx : x ∈ K.openStarRealizationSet A)
    {s : Finset ι} (hs : x.val.support ⊆ s) : ∃ v ∈ s, v ∈ A := by
  obtain ⟨v, hv, hp⟩ := (K.mem_openStarRealizationSet A).mp hx
  exact ⟨v, hs (Finsupp.mem_support_iff.mpr hp.ne'), hv⟩

variable {K A B} {p : ι}

/-- The apex in the overlap. -/
def center (K : AbstractSimplicialComplex ι) (ha : p ∈ A) (hb : p ∈ B) : overlap K A B :=
  ⟨vertex K p, (K.mem_openStarRealizationSet _).mpr ⟨p, ha, by simp [vertex_val]⟩,
    (K.mem_openStarRealizationSet _).mpr ⟨p, hb, by simp [vertex_val]⟩⟩

/-- Segment joining each point in the overlap to the apex. -/
def contract (h : Mixed K A B p) (ha : p ∈ A) (hb : p ∈ B) :
    (ContinuousMap.id (overlap K A B)).Homotopy
      (ContinuousMap.const _ (center K ha hb)) where
  toFun z := by
    let x := z.2.1
    let a := (z.1 : ℝ)
    let f := (1 - a) • x.1 + a • Finsupp.single p (1 : ℝ)
    have hm : insert p x.1.support ∈ K :=
      h _ (support_mem K x) (meets K A z.2.2.1 le_rfl) (meets K B z.2.2.2 le_rfl)
    have hf : f ∈ K.standardGeometricComplex.space := by
      apply mem_realization_iff.mpr
      refine ⟨_, hm, ?_⟩
      simpa only [Finset.coe_image, carrier_val] using StandardSimplex.smul_add_single_mem
        ⟨x.1, mem_convexHull_carrier K x⟩ p z.1
    refine ⟨⟨f, hf⟩, ?_⟩
    change (⟨f, hf⟩ : K.Realization) ∈ overlap K A B
    by_cases hz : a = 0
    · simp only [f, hz, sub_zero, one_smul, zero_smul, add_zero]
      exact z.2.property
    have hp : 0 < f p := by
      have h₁ := mul_nonneg (sub_nonneg.mpr z.1.2.2) (Realization.nonneg K x p)
      have h₂ : 0 < a := lt_of_le_of_ne z.1.2.1 (Ne.symm hz)
      simp only [f, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
        Finsupp.single_eq_same, mul_one]
      exact add_pos_of_nonneg_of_pos h₁ h₂
    exact ⟨(K.mem_openStarRealizationSet _).mpr ⟨p, ha, hp⟩,
      (K.mem_openStarRealizationSet _).mpr ⟨p, hb, hp⟩⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    have ho : IsOpen (overlap K A B) :=
      (K.isOpen_openStarRealizationSet _).inter (K.isOpen_openStarRealizationSet _)
    apply (continuous_prod_subtype_iff_faceInclusion_of_isOpen ho).mpr
    intro σ
    let S := K.faceInclusion σ ⁻¹' overlap K A B
    by_cases he : S.Nonempty
    · obtain ⟨x, hx⟩ := he
      have hl : (K.faceInclusion σ x).1.support ⊆ σ.val := by
        rw [faceInclusion_val]
        exact StandardSimplex.support_subset x
      have hm := h σ.val σ.property (meets K A hx.1 hl) (meets K B hx.2 hl)
      let f : unitInterval × S → StandardSimplex (insert p σ.val) := fun z =>
        ⟨(1 - (z.1 : ℝ)) • z.2.val.val + (z.1 : ℝ) • Finsupp.single p 1, by
          simpa only [Finset.coe_image] using z.2.val.smul_add_single_mem p z.1⟩
      have hf : Continuous f := by
        apply continuous_induced_rng.mpr
        apply continuous_pi
        intro i
        have hc : Continuous (fun x : StandardSimplex σ.val => (x.1 : ι → ℝ)) :=
          continuous_induced_dom
        have hv : Continuous (fun z : unitInterval × S => z.2.val.val i) :=
          ((continuous_apply i).comp hc).comp (continuous_subtype_val.comp continuous_snd)
        simp only [Function.comp_def, f, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
        fun_prop
      exact ((continuous_faceInclusion K ⟨_, hm⟩).comp hf).congr
        fun z => Subtype.ext (by simp [f, faceInclusion_val])
    · have : IsEmpty S := ⟨fun z => he ⟨z.val, z.property⟩⟩
      exact continuous_of_discreteTopology
  map_zero_left x := by
    apply Subtype.ext
    apply Subtype.ext
    simp
  map_one_left x := by
    apply Subtype.ext
    apply Subtype.ext
    simp [center, vertex_val]

/-- A map that fixes the full subcomplex on a side agrees up to homotopy
with the identity on that side's open star. -/
theorem fixes_on_star (f : C(K.Realization, K.Realization))
    (hf : ∀ x : K.Realization, (x.1.support : Set ι) ⊆ A → f x = x) :
    (ContinuousMap.subtypeVal (K.openStarRealizationSet A)).Homotopic
      (f.comp (ContinuousMap.subtypeVal (K.openStarRealizationSet A))) := by
  let i := ContinuousMap.subtypeVal (K.openStarRealizationSet A)
  let r := (ContinuousMap.inclusion (K.setOf_support_subset_subset_openStarRealizationSet A)).comp
    (K.openStarRetraction A)
  have h : (ContinuousMap.id _).Homotopic r := ⟨(K.openStarDeformation A).toHomotopy⟩
  have he : (f.comp i).comp r = i.comp r := ContinuousMap.ext fun x =>
    hf _ (K.openStarRetraction A x).property
  have h' := (ContinuousMap.Homotopic.refl (f.comp i)).comp h
  rw [he] at h'
  exact ((ContinuousMap.Homotopic.refl i).comp h).trans h'.symm

end TopComb.RipsOperations
