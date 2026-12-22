module

public import TopComb.Index.EquivHopf.RadialAction
public import TopComb.TransformationGroups.HomotopyExpansion

/-!
# Equivariant extension from a sphere to its cone

An invariant cutoff turns a sphere-valued neighbourhood extension into a global
map to the closed ball. Each group element acts by a homeomorphism on the sphere,
extended radially on the ball. This supplies the cone extension in the setting
of Kushkuley and Balanov, Chapter 2, Lemma 2.2.
-/

@[expose] public section

noncomputable section

open Set Metric TopologicalSpace

namespace TopComb.EquivHopf

variable {G X V : Type*} [Group G] [TopologicalSpace X] [MetrizableSpace X] [MulAction G X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [MulAction G (sphere (0 : V) 1)] [ContinuousConstSMul G (sphere (0 : V) 1)]
  {A U : Set X} (ha : IsClosed A) (hai : ∀ g : G, ∀ x ∈ A, g • x ∈ A)
  (hu : IsOpen U) (hui : ∀ g : G, ∀ x ∈ U, g • x ∈ U) (hs : A ⊆ U)
  (f : C(U, sphere (0 : V) 1))
  (hf : ∀ (g : G) (x : U), f ⟨g • (x : X), hui g x x.2⟩ = g • f x)

include ha hai hu hf

/-- For a compact group the extension is supported on a closed subset of the
neighbourhood where the sphere-valued map is given. -/
theorem exists_equivariant_cone_extension_compact [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [ContinuousSMul G X] :
    ∃ F : C(X, V), (∀ (g : G) x, F (g • x) = radialHomeomorph (Homeomorph.smul g) (F x)) ∧
      (∀ x, ‖F x‖ ≤ 1) ∧ (∀ x : A, F x = (f (inclusion hs x) : V)) ∧ ∀ x ∉ U, F x = 0 := by
  classical
  obtain ⟨W, hw, haw, hwu⟩ := normal_exists_closure_subset ha hu hs
  obtain ⟨r, hr, hr₁, hr₀⟩ := exists_invariant_cutoff ha hai hw haw
  let F (x : X) := if h : x ∈ U then (r x : ℝ) • (f ⟨x, h⟩ : V) else 0
  have hin (x : X) (hx : x ∈ U) : F x = (r x : ℝ) • (f ⟨x, hx⟩ : V) := dite_eq_left hx
  have hout (x : X) (hx : x ∉ U) : F x = 0 := dite_eq_right hx
  have h₁ : ContinuousOn F (closure W) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hr' : Continuous (fun x : closure W => (r x : ℝ)) :=
      continuous_subtype_val.comp (r.continuous.comp continuous_subtype_val)
    have hf' := continuous_subtype_val.comp (f.continuous.comp (continuous_inclusion hwu))
    exact (hr'.smul hf').congr fun x => (hin x (hwu x.2)).symm
  have h₀ : ContinuousOn F Wᶜ := by
    refine (show ContinuousOn (fun _ : X => (0 : V)) Wᶜ from continuousOn_const).congr ?_
    intro x hx
    by_cases h : x ∈ U
    · rw [hin x h, hr₀ x hx, show ((0 : unitInterval) : ℝ) = 0 from rfl, zero_smul]
    · exact hout x h
  have hcov : closure W ∪ Wᶜ = univ :=
    eq_univ_of_univ_subset ((union_compl_self W).ge.trans (union_subset_union_left _ subset_closure))
  have hc := h₁.union_of_isClosed h₀ isClosed_closure hw.isClosed_compl
  rw [hcov, continuousOn_univ] at hc
  refine ⟨⟨F, hc⟩, ?_, ?_, ?_, hout⟩
  · intro g x
    change F (g • x) = radialHomeomorph (Homeomorph.smul g) (F x)
    by_cases hx : x ∈ U
    · rw [hin _ (hui g x hx), hin x hx, hr, radialHomeomorph_smul _ (r x).2.1, hf g ⟨x, hx⟩]
      rfl
    · have hg : g • x ∉ U := fun h => hx (by simpa using hui g⁻¹ _ h)
      rw [hout _ hg, hout _ hx, radialHomeomorph_zero]
  · intro x
    change ‖F x‖ ≤ 1
    by_cases hx : x ∈ U
    · rw [hin _ hx, norm_smul, Real.norm_of_nonneg (r x).2.1,
        mem_sphere_zero_iff_norm.mp (f ⟨x, hx⟩).property, mul_one]
      exact (r x).2.2
    · rw [hout _ hx, norm_zero]
      exact zero_le_one
  · intro x
    change F x = _
    rw [hin _ (hs x.2), hr₁ _ x.2, show ((1 : unitInterval) : ℝ) = 1 from rfl, one_smul]

/-- **Finite group cone extension.** A map into a sphere defined on an invariant
open set gives a ball-valued equivariant map on all of X coinciding with it on A. -/
theorem exists_equivariant_cone_extension [Finite G] [ContinuousConstSMul G X] :
    ∃ F : C(X, V), (∀ (g : G) x, F (g • x) = radialHomeomorph (Homeomorph.smul g) (F x)) ∧
      (∀ x, ‖F x‖ ≤ 1) ∧ (∀ x : A, F x = (f (inclusion hs x) : V)) ∧ ∀ x ∉ U, F x = 0 := by
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have : CompactSpace G := Finite.compactSpace
  have : ContinuousSMul G X :=
    ⟨continuous_prod_of_discrete_left.mpr fun g => continuous_const_smul g⟩
  exact exists_equivariant_cone_extension_compact ha hai hu hui hs f hf

end TopComb.EquivHopf
