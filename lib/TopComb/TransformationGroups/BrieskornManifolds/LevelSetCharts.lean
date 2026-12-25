module

public import TopComb.Manifold.RegularLevel
public import TopComb.TransformationGroups.SphereInvolutions.Basic

/-!
# Regular level sets as manifolds modelled on euclidean space

`TopComb.Manifold.IsRegularLevel` gives a regular level set `{Φ = c}` the structure of a `C^∞`
manifold modelled on `Fin n → ℝ`. This file changes the model to the euclidean space `ℝⁿ` and
replaces the level set by any description of the same set.

* `TopComb.Manifold.mapModel`: the charts of a manifold composed with a linear isomorphism of the
  model spaces; the identity is a diffeomorphism between the two structures;
* `TopComb.Manifold.IsRegularLevel.euclideanCharts`: a set `s = {Φ = c}` as a manifold modelled on
  `ℝⁿ`; the inclusion is smooth, maps into `s` are smooth if they are smooth as maps into the
  ambient space, and the inclusion is an immersion with tangent space `ker DΦ`.
-/

@[expose] public section

noncomputable section

open Set Function Module

open scoped ContDiff Manifold

namespace TopComb.Manifold

section MapModel

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] (L : E ≃L[ℝ] E') (M : Type*) [TopologicalSpace M] [ChartedSpace E M]

/-- **Change of the model space**: the charts of `M` composed with a linear isomorphism. -/
@[instance_reducible]
def mapModel : ChartedSpace E' M where
  atlas := (fun e => e.transHomeomorph L.toHomeomorph) '' atlas E M
  chartAt x := (chartAt E x).transHomeomorph L.toHomeomorph
  mem_chart_source x := mem_chart_source E x
  chart_mem_atlas x := ⟨_, chart_mem_atlas E x, rfl⟩

variable [IsManifold 𝓘(ℝ, E) ∞ M]

theorem isManifold_mapModel :
    letI := mapModel L M
    IsManifold 𝓘(ℝ, E') ∞ M := by
  let _ := mapModel L M
  refine isManifold_of_contDiffOn 𝓘(ℝ, E') ∞ M ?_
  rintro _ _ ⟨e, he, rfl⟩ ⟨e', he', rfl⟩
  have h : ContDiffOn ℝ ∞ (e.symm.trans e') (e.symm.trans e').source := by
    have h := (contDiffGroupoid ∞ 𝓘(ℝ, E)).compatible he he'
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at h
    exact h.1.mono fun x hx => ⟨hx, mem_range_self (f := (id : E → E)) x⟩
  exact (L.contDiff.comp_contDiffOn (h.comp L.symm.contDiff.contDiffOn fun x hx => hx)).mono
    fun x hx => hx.1

/-- The identity from the changed to the given structure is smooth. -/
theorem contMDiff_mapModel_left :
    letI := mapModel L M
    ContMDiff 𝓘(ℝ, E') 𝓘(ℝ, E) ∞ (id : M → M) := by
  let _ := mapModel L M
  have := isManifold_mapModel L M
  intro x
  have h1 : ContMDiffAt 𝓘(ℝ, E') 𝓘(ℝ, E') ∞ (extChartAt 𝓘(ℝ, E') x) x := contMDiffAt_extChartAt
  have h2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (chartAt E x).symm
      (L.symm (extChartAt 𝓘(ℝ, E') x x)) := by
    refine contMDiffOn_chart_symm.contMDiffAt ((chartAt E x).open_target.mem_nhds ?_)
    change L.symm (L (chartAt E x x)) ∈ _
    rw [L.symm_apply_apply]
    exact mem_chart_target E x
  refine (h2.comp x (L.symm.contDiff.contMDiff.contMDiffAt.comp x h1)).congr_of_eventuallyEq ?_
  filter_upwards [(chartAt E x).open_source.mem_nhds (mem_chart_source E x)] with y hy
  change y = (chartAt E x).symm (L.symm (L (chartAt E x y)))
  rw [L.symm_apply_apply, (chartAt E x).left_inv hy]

/-- The identity from the given to the changed structure is smooth. -/
theorem contMDiff_mapModel_right :
    letI := mapModel L M
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ (id : M → M) := by
  let _ := mapModel L M
  have := isManifold_mapModel L M
  intro x
  have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (chartAt E x) x :=
    contMDiffOn_chart.contMDiffAt ((chartAt E x).open_source.mem_nhds (mem_chart_source E x))
  have h2 : ContMDiffAt 𝓘(ℝ, E') 𝓘(ℝ, E') ∞ (chartAt E' x).symm (L (chartAt E x x)) :=
    contMDiffOn_chart_symm.contMDiffAt ((chartAt E' x).open_target.mem_nhds
      (mem_chart_target E' x))
  refine (h2.comp x (L.contDiff.contMDiff.contMDiffAt.comp x h1)).congr_of_eventuallyEq ?_
  filter_upwards [(chartAt E' x).open_source.mem_nhds (mem_chart_source E' x)] with y hy
  exact ((chartAt E' x).left_inv hy).symm

end MapModel

namespace IsRegularLevel

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {Φ : V → F} {c : F}

/-- **A regular level set as a manifold modelled on `ℝⁿ`**, `n = dim V - dim F`; the set `s` is any
description of the level set `{Φ = c}`. -/
@[instance_reducible]
def euclideanCharts (h : IsRegularLevel Φ c) (n : ℕ) (hn : finrank ℝ V - finrank ℝ F = n)
    {s : Set V} (hs : s = {x | Φ x = c}) : ChartedSpace (Euc n) s :=
  letI : ChartedSpace (Fin n → ℝ) s := hs ▸ h.chartedSpace n hn
  mapModel (EuclideanSpace.equiv (Fin n) ℝ).symm s

variable (h : IsRegularLevel Φ c) (n : ℕ) (hn : finrank ℝ V - finrank ℝ F = n)
  {s : Set V} (hs : s = {x | Φ x = c})

theorem isManifold_euclideanCharts :
    letI := h.euclideanCharts n hn hs
    IsManifold (𝓡 n) ∞ s := by
  subst hs
  let _ := h.chartedSpace n hn
  have := h.isManifold n hn
  exact isManifold_mapModel _ _

/-- The inclusion of the level set is smooth. -/
theorem contMDiff_coe_euclideanCharts :
    letI := h.euclideanCharts n hn hs
    ContMDiff (𝓡 n) 𝓘(ℝ, V) ∞ (Subtype.val : s → V) := by
  subst hs
  let _ := h.chartedSpace n hn
  have := h.isManifold n hn
  let _ := h.euclideanCharts n hn rfl
  exact (h.contMDiff_coe n hn).comp
    (contMDiff_mapModel_left (EuclideanSpace.equiv (Fin n) ℝ).symm {x | Φ x = c})

/-- **Maps into the level set** are smooth if they are smooth as maps into the ambient space. -/
theorem contMDiff_mk_euclideanCharts {E' H M : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H] {I : ModelWithCorners ℝ E' H} [TopologicalSpace M] [ChartedSpace H M]
    {g : M → V} (hg : ContMDiff I 𝓘(ℝ, V) ∞ g) (hgs : ∀ y, g y ∈ s) :
    letI := h.euclideanCharts n hn hs
    ContMDiff I (𝓡 n) ∞ (fun y => (⟨g y, hgs y⟩ : s)) := by
  subst hs
  let _ := h.chartedSpace n hn
  have := h.isManifold n hn
  let _ := h.euclideanCharts n hn rfl
  exact (contMDiff_mapModel_right (EuclideanSpace.equiv (Fin n) ℝ).symm {x | Φ x = c}).comp
    (h.contMDiff_codRestrict n hn hg hgs)

/-- **Tangent spaces**: the differential of the inclusion of the level set at `z` is injective, and
its range is `ker DΦ(z)`. -/
theorem injective_and_mem_range_euclideanCharts (z : s) :
    letI := h.euclideanCharts n hn hs
    Injective (mfderiv (𝓡 n) 𝓘(ℝ, V) (Subtype.val : s → V) z) ∧
      ∀ v : V, (∃ b, (mfderiv (𝓡 n) 𝓘(ℝ, V) (Subtype.val : s → V) z b : V) = v) ↔
        fderiv ℝ Φ z v = 0 := by
  subst hs
  let _ := h.chartedSpace n hn
  have := h.isManifold n hn
  let _ := h.euclideanCharts n hn rfl
  have := h.isManifold_euclideanCharts n hn rfl
  have h1 := contMDiff_mapModel_left (EuclideanSpace.equiv (Fin n) ℝ).symm {x | Φ x = c}
  have h2 := contMDiff_mapModel_right (EuclideanSpace.equiv (Fin n) ℝ).symm {x | Φ x = c}
  have d1 := (h1 z).mdifferentiableAt (by simp)
  have d2 := (h2 z).mdifferentiableAt (by simp)
  obtain ⟨hinj, hr⟩ := h.injective_tangentMap_and_range n hn z
  have key : mfderiv (𝓡 n) 𝓘(ℝ, V) (Subtype.val : {x | Φ x = c} → V) z =
      (h.tangentMap n hn z).comp (mfderiv (𝓡 n) 𝓘(ℝ, Fin n → ℝ) id z) :=
    mfderiv_comp z (((h.contMDiff_coe n hn) z).mdifferentiableAt (by simp)) d1
  have e1 : (mfderiv 𝓘(ℝ, Fin n → ℝ) (𝓡 n) (id : {x | Φ x = c} → _) z).comp
      (mfderiv (𝓡 n) 𝓘(ℝ, Fin n → ℝ) id z) = .id ℝ _ :=
    (mfderiv_comp z d2 d1).symm.trans mfderiv_id
  have e2 : (mfderiv (𝓡 n) 𝓘(ℝ, Fin n → ℝ) (id : {x | Φ x = c} → _) z).comp
      (mfderiv 𝓘(ℝ, Fin n → ℝ) (𝓡 n) id z) = .id ℝ _ :=
    (mfderiv_comp z d1 d2).symm.trans mfderiv_id
  rw [key]
  refine ⟨hinj.comp (LeftInverse.injective fun v => congrArg (· v) e1), fun v => ?_⟩
  have hv : v ∈ (h.tangentMap n hn z).range ↔ fderiv ℝ Φ z v = 0 := by rw [hr]; rfl
  rw [← hv]
  refine ⟨fun ⟨b, hb⟩ => ⟨_, hb⟩, fun ⟨b, hb⟩ => ⟨mfderiv 𝓘(ℝ, Fin n → ℝ) (𝓡 n) id z b, ?_⟩⟩
  rw [← hb]
  exact congrArg (h.tangentMap n hn z) (congrArg (· b) e2)

end IsRegularLevel

end TopComb.Manifold
