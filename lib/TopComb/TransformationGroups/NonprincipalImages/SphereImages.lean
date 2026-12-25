module

public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Geometry.Manifold.ContMDiff.Constructions
public import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Sets covered by smooth images of spheres

A subset of a manifold `M` which has a finite cover by smooth images of closed balls of dimension at
most `k` in a subset `A` is covered by finitely many smooth images of the sphere `Sᵏ` in `A`, since
the sphere is mapped onto a ball by a projection.

* `exists_contMDiff_sphere_range_mem_nhds`: a smooth map of `Sᵏ` to a vector space `E` of dimension
  at most `k` whose image is a small neighbourhood of `0`;
* `SphereCovered J k A S`: the set `S` is covered by finitely many smooth images of `Sᵏ` which are
  contained in `A`;
* `SphereCovered.of_isCompact`: a local condition for the images of compact sets;
* `SphereCovered.exists_contMDiff_range_eq`: if `A` is covered in this way, it is the image of the
  closed `k`-manifold `Fin p × Sᵏ` under a smooth map.
-/

@[expose] public section

noncomputable section

open Set Topology Metric Module Manifold
open scoped ContDiff

namespace TopComb

/-- The sphere of dimension `k`. -/
abbrev StandardSphere (k : ℕ) : Type := sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1

section Projection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {k : ℕ}

omit [FiniteDimensional ℝ E] in
/-- A linear map which is not injective maps the unit sphere onto a set which contains the image of
the open unit ball. -/
theorem image_ball_subset_image_sphere {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : F →L[ℝ] E} {e : F} (he : e ≠ 0) (hT : T e = 0) :
    T '' ball 0 1 ⊆ T '' sphere 0 1 := by
  rintro _ ⟨v, hv, rfl⟩
  have hc : Continuous fun t : ℝ => ‖v + t • e‖ := by fun_prop
  have hpos : 0 < ‖e‖ := norm_pos_iff.mpr he
  have h0 : ‖v‖ < 1 := mem_ball_zero_iff.mp hv
  let t₁ := 2 / ‖e‖
  have h1 : (1 : ℝ) ∈ Icc ‖v + (0 : ℝ) • e‖ ‖v + t₁ • e‖ := by
    refine ⟨by simpa using h0.le, ?_⟩
    have h2 : ‖t₁ • e‖ = 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hpos.ne']
    have h3 := norm_sub_norm_le (t₁ • e) (-v)
    rw [norm_neg, h2, sub_neg_eq_add, add_comm] at h3
    linarith
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc (by positivity) hc.continuousOn h1
  exact ⟨v + t • e, mem_sphere_zero_iff_norm.mpr ht, by rw [map_add, map_smul, hT, smul_zero,
    add_zero]⟩

/-- **A small ball as an image of a sphere.** If `dim E ≤ k`, there is a smooth map from `Sᵏ` to
`E` whose image is a neighbourhood of `0` contained in a given one. -/
theorem exists_contMDiff_sphere_range_mem_nhds (hE : finrank ℝ E ≤ k) {W : Set E}
    (hW : W ∈ 𝓝 (0 : E)) : ∃ θ : StandardSphere k → E, ContMDiff (𝓡 k) 𝓘(ℝ, E) ∞ θ ∧
      range θ ⊆ W ∧ range θ ∈ 𝓝 (0 : E) := by
  -- a linear surjection from `ℝᵏ⁺¹`
  obtain ⟨T, hT⟩ : ∃ T : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] E, Function.Surjective T := by
    let b := (finBasis ℝ E).equivFun
    let p : (Fin (k + 1) → ℝ) →ₗ[ℝ] (Fin (finrank ℝ E) → ℝ) :=
      LinearMap.funLeft ℝ ℝ (Fin.castLE (hE.trans k.le_succ))
    have hp : Function.Surjective p := LinearMap.funLeft_surjective_of_injective _ _ _
      (Fin.castLE_injective _)
    refine ⟨LinearMap.toContinuousLinearMap ((b.symm.toLinearMap ∘ₗ p) ∘ₗ
      (WithLp.linearEquiv 2 ℝ (Fin (k + 1) → ℝ)).toLinearMap), ?_⟩
    exact (b.symm.surjective.comp hp).comp (WithLp.linearEquiv 2 ℝ _).surjective
  obtain ⟨e, he, hTe⟩ : ∃ e : EuclideanSpace ℝ (Fin (k + 1)), e ≠ 0 ∧ T e = 0 := by
    have h : LinearMap.ker T.toLinearMap ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
      rw [finrank_euclideanSpace_fin]; omega)
    obtain ⟨e, h₁, h₂⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    exact ⟨e, h₂, h₁⟩
  -- scaling
  obtain ⟨ε, hε, hεW⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ v ∈ sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1,
      T (ε • v) ∈ W := by
    obtain ⟨δ, hδ, h⟩ := Metric.mem_nhds_iff.mp
      (T.continuous.continuousAt.preimage_mem_nhds (T.map_zero.symm ▸ hW))
    refine ⟨δ / 2, half_pos hδ, fun v hv => h ?_⟩
    rw [mem_ball_zero_iff, norm_smul, mem_sphere_zero_iff_norm.mp hv, mul_one,
      Real.norm_of_nonneg (half_pos hδ).le]
    exact half_lt_self hδ
  let Tε := T.comp (ε • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (k + 1))))
  have hTs : Function.Surjective Tε := fun y => by
    obtain ⟨x, rfl⟩ := hT y
    exact ⟨ε⁻¹ • x, congrArg T (smul_inv_smul₀ hε.ne' x)⟩
  have hTe' : Tε e = 0 := by
    change T (ε • e) = 0
    rw [map_smul, hTe, smul_zero]
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (k + 1))) = k + 1) := ⟨finrank_euclideanSpace_fin⟩
  refine ⟨fun z => Tε z, Tε.contDiff.contMDiff.comp contMDiff_coe_sphere, ?_, ?_⟩
  · rintro _ ⟨z, rfl⟩
    exact hεW z z.2
  · have h : range (fun z : StandardSphere k => Tε z) = Tε '' sphere 0 1 := by
      rw [image_eq_range]
    rw [h]
    refine Filter.mem_of_superset ?_ (image_ball_subset_image_sphere he hTe')
    have := (Tε.isOpenMap hTs).image_mem_nhds (ball_mem_nhds (0 : EuclideanSpace ℝ _) one_pos)
    rwa [map_zero] at this

end Projection

section Covered

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (J : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M] {k : ℕ} {A S S' : Set M}

/-- The set `S` is covered by finitely many images of the sphere `Sᵏ` under smooth maps to the
manifold `M` with values in `A`. -/
def SphereCovered (k : ℕ) (A S : Set M) : Prop :=
  ∃ 𝓕 : Set (StandardSphere k → M), 𝓕.Finite ∧
    (∀ f ∈ 𝓕, ContMDiff (𝓡 k) J ∞ f ∧ range f ⊆ A) ∧ S ⊆ ⋃ f ∈ 𝓕, range f

variable {J}

namespace SphereCovered

/-- The image of a smooth map. -/
theorem of_range {f : StandardSphere k → M} (hf : ContMDiff (𝓡 k) J ∞ f) (hA : range f ⊆ A)
    (hS : S ⊆ range f) : SphereCovered J k A S :=
  ⟨{f}, finite_singleton f, fun g hg => by rw [mem_singleton_iff.mp hg]; exact ⟨hf, hA⟩, by
    simpa using hS⟩

theorem empty : SphereCovered J k A ∅ :=
  ⟨∅, finite_empty, fun _ h => h.elim, empty_subset _⟩

theorem mono (h : SphereCovered J k A S) (hS : S' ⊆ S) : SphereCovered J k A S' :=
  let ⟨𝓕, h₁, h₂, h₃⟩ := h
  ⟨𝓕, h₁, h₂, hS.trans h₃⟩

theorem union (h : SphereCovered J k A S) (h' : SphereCovered J k A S') :
    SphereCovered J k A (S ∪ S') := by
  obtain ⟨𝓕, h₁, h₂, h₃⟩ := h
  obtain ⟨𝓕', h₁', h₂', h₃'⟩ := h'
  refine ⟨𝓕 ∪ 𝓕', h₁.union h₁', fun f hf => hf.elim (h₂ f) (h₂' f), ?_⟩
  rw [biUnion_union]
  exact union_subset_union h₃ h₃'

theorem biUnion {ι : Type*} {s : Set ι} (hs : s.Finite) {T : ι → Set M}
    (h : ∀ i ∈ s, SphereCovered J k A (T i)) : SphereCovered J k A (⋃ i ∈ s, T i) := by
  induction s, hs using Set.Finite.induction_on with
  | empty => simpa using empty
  | insert _ _ ih =>
    rw [biUnion_insert]
    exact (h _ (mem_insert _ _)).union (ih fun i hi => h i (mem_insert_of_mem _ hi))

/-- The image of a compact set under a map is covered if each of its points has a neighbourhood
whose image is covered. -/
theorem of_isCompact {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K) (h : X → M)
    (hloc : ∀ x ∈ K, ∃ t ∈ 𝓝[K] x, SphereCovered J k A (h '' t)) :
    SphereCovered J k A (h '' K) :=
  hK.induction_on (p := fun t => SphereCovered J k A (h '' t)) (by simpa using empty)
    (fun _ _ hst ht => ht.mono (image_mono hst)) (fun _ _ hs ht => image_union h _ _ ▸ hs.union ht)
    hloc

/-- **A set covered by smooth spheres is the image of a closed manifold.** The manifold is the
disjoint union of `p` spheres `Sᵏ`. -/
theorem exists_contMDiff_range_eq (h : SphereCovered J k A A) :
    ∃ (p : ℕ) (f : Fin p × StandardSphere k → M),
      letI : ChartedSpace (EuclideanSpace ℝ (Fin 0)) (Fin p) := ChartedSpace.ofDiscreteTopology
      ContMDiff ((𝓡 0).prod (𝓡 k)) J ∞ f ∧ range f = A := by
  obtain ⟨𝓕, h₁, h₂, h₃⟩ := h
  obtain ⟨p, g, hg⟩ := h₁.fin_param
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 0)) (Fin p) := ChartedSpace.ofDiscreteTopology
  have hg' (i : Fin p) : g i ∈ 𝓕 := hg.2 ▸ mem_range_self i
  refine ⟨p, fun q => g q.1 q.2, fun q => ?_, ?_⟩
  · refine (((h₂ _ (hg' q.1)).1.comp contMDiff_snd).contMDiffAt (x := q)).congr_of_eventuallyEq ?_
    filter_upwards [continuous_fst.continuousAt.eventually
      ((isOpen_discrete ({q.1} : Set (Fin p))).mem_nhds rfl)] with w hw
    exact congrArg (fun i => g i w.2) hw
  · refine Subset.antisymm ?_ fun x hx => ?_
    · rintro _ ⟨q, rfl⟩
      exact (h₂ _ (hg' q.1)).2 ⟨q.2, rfl⟩
    · obtain ⟨f, hf, z, rfl⟩ := mem_iUnion₂.mp (h₃ hx)
      obtain ⟨i, rfl⟩ := hg.2.symm ▸ hf
      exact ⟨(i, z), rfl⟩

end SphereCovered

end Covered

end TopComb
