module

public import TopComb.QuasiIsometries.Maps
public import Mathlib.Topology.MetricSpace.MetricSeparated

/-!
# Separated nets and quasi-isometries

A set `S` in a metric space is a *net* if all points are within a certain distance `ρ` of `S`, and a
*separated net* if in addition any two points of `S` have at least a certain distance `ε > 0`. Two
metric spaces are quasi-isometric if and only if they contain separated nets that are bi-Lipschitz
equivalent (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Proposition
8.3.4).

## Main results

* `IsNet`, `IsSeparatedNet`, with the descriptions by `Metric.IsCover`, `Metric.IsSeparated` and the
  Hausdorff distance: `isNet_iff_exists_isCover`, `isNet_iff_hausdorffEDist_ne_top`,
  `isSeparatedNet_iff_exists_isSeparated`.
* `exists_isSeparatedNet`: separated nets exist for every `ε`.
* `IsQuasiIsometry.exists_isSeparatedNet_biLipschitzWith`,
  `isQuasiIsometric_iff_exists_isSeparatedNet`.
* `isQuasiIsometric_iff_exists_biLipschitzWith`: spaces are quasi-isometric if and only if they are
  at finite Gromov–Hausdorff distance from spaces that are bi-Lipschitz equivalent.
-/

@[expose] public section

open Set Metric TopComb.MetricConvergence
open scoped ENNReal NNReal

namespace TopComb.QuasiIsometries

universe u v

variable {X : Type u} {Y : Type v} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- A set `S` is a **net** if there is a `ρ` such that every point is within distance `ρ` of a point
of `S`. -/
def IsNet (S : Set X) : Prop := ∃ ρ : ℝ, ∀ x, ∃ y ∈ S, dist x y ≤ ρ

/-- A **separated net** is a net whose different points have at least a certain distance `ε > 0`. -/
structure IsSeparatedNet (S : Set X) : Prop where
  /-- A separated net is a net. -/
  isNet : IsNet S
  /-- There is a positive lower bound for the distances of different points. -/
  exists_pairwise_le : ∃ ε : ℝ, 0 < ε ∧ S.Pairwise fun x y ↦ ε ≤ dist x y

theorem isNet_iff_exists_isCover {S : Set X} : IsNet S ↔ ∃ ρ : ℝ≥0, IsCover ρ univ S := by
  simp only [isCover_iff_subset_iUnion_closedBall]
  constructor
  · rintro ⟨ρ, h⟩
    refine ⟨ρ.toNNReal, fun x _ ↦ ?_⟩
    obtain ⟨y, hy, hxy⟩ := h x
    exact mem_iUnion₂.2 ⟨y, hy, hxy.trans (Real.le_coe_toNNReal ρ)⟩
  · rintro ⟨ρ, h⟩
    exact ⟨ρ, fun x ↦ by simpa using h (mem_univ x)⟩

/-- A set is a net if and only if its Hausdorff distance from the space is finite. -/
theorem isNet_iff_hausdorffEDist_ne_top {S : Set X} : IsNet S ↔ hausdorffEDist S univ ≠ ⊤ := by
  constructor
  · rintro ⟨ρ, h⟩
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := ρ))
      (hausdorffEDist_le_of_mem_edist (fun x _ ↦ ⟨x, mem_univ x, by simp⟩) fun x _ ↦ ?_)
    obtain ⟨y, hy, hxy⟩ := h x
    exact ⟨y, hy, by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal hxy⟩
  · intro h
    refine ⟨(hausdorffEDist S univ).toReal + 1, fun x ↦ ?_⟩
    have hlt : hausdorffEDist univ S < ENNReal.ofReal ((hausdorffEDist S univ).toReal + 1) := by
      rw [hausdorffEDist_comm, ENNReal.lt_ofReal_iff_toReal_lt h]
      exact lt_add_one _
    obtain ⟨y, hy, hxy⟩ := exists_edist_lt_of_hausdorffEDist_lt (mem_univ x) hlt
    refine ⟨y, hy, ?_⟩
    rw [edist_dist] at hxy
    exact (ENNReal.ofReal_lt_ofReal_iff'.1 hxy).1.le

theorem isSeparatedNet_iff_exists_isSeparated {S : Set X} :
    IsSeparatedNet S ↔ ∃ ε ρ : ℝ≥0, 0 < ε ∧ IsSeparated ε S ∧ IsCover ρ univ S := by
  constructor
  · rintro ⟨h, ε, hε, hS⟩
    obtain ⟨ρ, hρ⟩ := isNet_iff_exists_isCover.1 h
    refine ⟨(ε / 2).toNNReal, ρ, by simpa using hε, fun x hx y hy hxy ↦ ?_, hρ⟩
    show ENNReal.ofReal (ε / 2) < edist x y
    rw [edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff (hε.trans_le (hS hx hy hxy))).2
      ((half_lt_self hε).trans_le (hS hx hy hxy))
  · rintro ⟨ε, ρ, hε, h1, h2⟩
    refine ⟨isNet_iff_exists_isCover.2 ⟨ρ, h2⟩, ε, hε, fun x hx y hy hxy ↦ ?_⟩
    have : (ε : ℝ≥0∞) < edist x y := h1 hx hy hxy
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal] at this
    exact (ENNReal.ofReal_lt_ofReal_iff'.1 this).1.le

theorem IsNet.mono {S T : Set X} (h : IsNet S) (hST : S ⊆ T) : IsNet T :=
  let ⟨ρ, hρ⟩ := h
  ⟨ρ, fun x ↦ let ⟨y, hy, hxy⟩ := hρ x; ⟨y, hST hy, hxy⟩⟩

theorem IsSeparatedNet.eq_of_dist_eq_zero {S : Set X} (hS : IsSeparatedNet S) {x y : S}
    (hxy : dist x y = 0) : x = y := by
  obtain ⟨ε, hε, h⟩ := hS.exists_pairwise_le
  by_contra hne
  have h2 : ε ≤ dist x y := h x.2 y.2 (Subtype.coe_injective.ne hne)
  linarith

theorem isNet_range_iff {ι : Type*} {f : ι → X} :
    IsNet (range f) ↔ ∃ D : ℝ, ∀ x, ∃ i, dist (f i) x ≤ D := by
  simp [IsNet, dist_comm]

/-- For every `ε > 0` there is a set whose different points have distance at least `ε` such that
every point is at distance less than `ε` from the set. -/
theorem exists_pairwise_le_dist (X : Type*) [PseudoMetricSpace X] {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Set X, (S.Pairwise fun x y ↦ ε ≤ dist x y) ∧ ∀ x, ∃ y ∈ S, dist x y < ε := by
  obtain ⟨S, hS⟩ := zorn_subset {S : Set X | S.Pairwise fun x y ↦ ε ≤ dist x y}
    fun c hc hchain ↦ ⟨⋃₀ c, (pairwise_sUnion hchain.directedOn).2 hc,
      fun s hs ↦ subset_sUnion_of_mem hs⟩
  refine ⟨S, hS.prop, fun x ↦ ?_⟩
  by_contra! h
  have h1 : insert x S ∈ {S : Set X | S.Pairwise fun x y ↦ ε ≤ dist x y} :=
    hS.prop.insert fun y hy _ ↦ ⟨h y hy, by rw [dist_comm]; exact h y hy⟩
  have h2 := h x (hS.le_of_ge h1 (subset_insert x S) (mem_insert x S))
  rw [dist_self] at h2
  linarith

/-- Every metric space contains separated nets, for every `ε > 0` one with distances at least `ε`.
-/
theorem exists_isSeparatedNet (X : Type*) [PseudoMetricSpace X] {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Set X, IsSeparatedNet S ∧ S.Pairwise fun x y ↦ ε ≤ dist x y :=
  let ⟨S, h1, h2⟩ := exists_pairwise_le_dist X hε
  ⟨S, ⟨⟨ε, fun x ↦ let ⟨y, hy, h⟩ := h2 x; ⟨y, hy, h.le⟩⟩, ε, hε, h1⟩, h1⟩

/-- The inclusion of a net is a quasi-isometry. -/
theorem IsNet.exists_isQuasiIsometry {S : Set X} (h : IsNet S) :
    ∃ C, IsQuasiIsometry 1 C ((↑) : S → X) := by
  obtain ⟨ρ, h⟩ := h
  exact ⟨|ρ|, (isApproxIsometry_iff_isQuasiIsometry (abs_nonneg ρ)).1
    (isApproxIsometry_subtype_val (abs_nonneg ρ) fun x ↦
      let ⟨y, hy, hxy⟩ := h x
      ⟨y, hy, by rw [dist_comm]; exact hxy.trans (le_abs_self ρ)⟩)⟩

/-- A net is quasi-isometric to the space. -/
theorem IsNet.isQuasiIsometric {S : Set X} (h : IsNet S) : IsQuasiIsometric S X :=
  let ⟨_, h⟩ := h.exists_isQuasiIsometry
  h.isQuasiIsometric

/-- A bi-Lipschitz equivalence is a quasi-isometry. -/
theorem isQuasiIsometric_of_biLipschitzWith {e : X ≃ Y} {K₁ K₂ : ℝ≥0}
    (h : BiLipschitzWith K₁ K₂ e) :
    IsQuasiIsometric X Y :=
  ⟨_, _, e, h.isQuasiIsometricEmbedding, fun y ↦ ⟨e.symm y, by simp⟩⟩

/-- **A quasi-isometry is bi-Lipschitz on a separated net.** An `(L, C)`-quasi-isometry `f` is
injective on every set whose points have distances at least `2 * L * C + 1`, it is bi-Lipschitz
there, and it maps separated nets of this kind to separated nets. -/
theorem _root_.Metric.IsQuasiIsometry.isSeparatedNet_image {L C : ℝ} {f : X → Y}
    (hf : IsQuasiIsometry L C f) {S : Set X} (hS : IsNet S)
    (hsep : S.Pairwise fun x y ↦ 2 * L * C + 1 ≤ dist x y) :
    IsSeparatedNet (f '' S) ∧ InjOn f S ∧
      ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 2 * L * dist (f x) (f y) ∧
        dist (f x) (f y) ≤ (L + 1) * dist x y := by
  have hL := hf.1.one_le
  have hL0 := hf.1.pos
  have hC := hf.1.nonneg
  have h1 : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → dist x y ≤ 2 * L * dist (f x) (f y) := by
    intro x hx y hy hxy
    have h2 := hsep hx hy hxy
    have h3 := hf.1.le_dist x y
    have h4 : L⁻¹ * dist x y ≤ dist (f x) (f y) + C := by linarith
    rw [inv_mul_le_iff₀ hL0] at h4
    linarith
  have hpos : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 / (2 * L) ≤ dist (f x) (f y) := by
    intro x hx y hy hxy
    rw [div_le_iff₀' (by positivity)]
    have : 0 ≤ 2 * L * C := by positivity
    linarith [h1 x hx y hy hxy, hsep hx hy hxy]
  have hinj : InjOn f S := by
    intro x hx y hy h
    by_contra hxy
    have := hpos x hx y hy hxy
    rw [h, dist_self] at this
    have h0 : 0 < 1 / (2 * L) := by positivity
    linarith
  refine ⟨⟨?_, 1 / (2 * L), by positivity, ?_⟩, hinj, fun x hx y hy ↦ ?_⟩
  · obtain ⟨ρ, hρ⟩ := hS
    refine ⟨L * ρ + 2 * C, fun y ↦ ?_⟩
    obtain ⟨x, hx⟩ := hf.2 y
    obtain ⟨z, hz, hxz⟩ := hρ x
    refine ⟨f z, mem_image_of_mem f hz, ?_⟩
    have h5 : L * dist x z ≤ L * ρ := by gcongr
    rw [dist_comm] at hx
    linarith [dist_triangle y (f x) (f z), hf.1.dist_le x z]
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    exact hpos x hx y hy fun h ↦ hxy (h ▸ rfl)
  · rcases eq_or_ne x y with rfl | hxy
    · simp
    refine ⟨h1 x hx y hy hxy, ?_⟩
    have h6 := hsep hx hy hxy
    have h7 : 1 * C ≤ 2 * L * C := by gcongr; linarith
    linarith [hf.1.dist_le x y]

/-- Quasi-isometric spaces contain bi-Lipschitz equivalent separated nets. -/
theorem _root_.Metric.IsQuasiIsometry.exists_isSeparatedNet_biLipschitzWith {L C : ℝ} {f : X → Y}
    (hf : IsQuasiIsometry L C f) :
    ∃ (S : Set X) (T : Set Y), IsSeparatedNet S ∧ IsSeparatedNet T ∧
      ∃ (e : S ≃ T) (K₁ K₂ : ℝ≥0), BiLipschitzWith K₁ K₂ e := by
  have hL0 := hf.1.pos
  have hC := hf.1.nonneg
  obtain ⟨S, hS, hsep⟩ := exists_isSeparatedNet X (ε := 2 * L * C + 1) (by positivity)
  obtain ⟨h1, h2, h3⟩ := hf.isSeparatedNet_image hS.isNet hsep
  refine ⟨S, f '' S, hS, h1, Equiv.Set.imageOfInjOn f S h2, (2 * L).toNNReal, (L + 1).toNNReal,
    biLipschitzWith_iff_dist.2 fun x y ↦ ?_⟩
  rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
  exact h3 x x.2 y y.2

/-- **Proposition 8.3.4 of Burago, Burago and Ivanov, separated nets**: two spaces are
quasi-isometric if and only if they contain separated nets that are bi-Lipschitz equivalent. -/
theorem isQuasiIsometric_iff_exists_isSeparatedNet :
    IsQuasiIsometric X Y ↔ ∃ (S : Set X) (T : Set Y), IsSeparatedNet S ∧ IsSeparatedNet T ∧
      ∃ (e : S ≃ T) (K₁ K₂ : ℝ≥0), BiLipschitzWith K₁ K₂ e := by
  refine ⟨fun ⟨_, _, _, hf⟩ ↦ hf.exists_isSeparatedNet_biLipschitzWith, ?_⟩
  rintro ⟨S, T, hS, hT, e, K₁, K₂, he⟩
  exact (hS.isNet.isQuasiIsometric.symm.trans (isQuasiIsometric_of_biLipschitzWith he)).trans
    hT.isNet.isQuasiIsometric

theorem IsNet.correspondenceEGHDist_ne_top {S : Set X} (h : IsNet S) :
    correspondenceEGHDist X S ≠ ⊤ := by
  obtain ⟨C, hC⟩ := h.exists_isQuasiIsometry
  obtain ⟨g, hg, -, -⟩ := hC.exists_quasiInverse
  exact exists_isQuasiIsometry_one_iff.1 ⟨_, g, hg⟩

/-- **Quasi-isometric spaces are bi-Lipschitz equivalent up to a finite Gromov–Hausdorff distance**:
`X` and `Y` are quasi-isometric if and only if there are spaces `X'` and `Y'` at finite
Gromov–Hausdorff distance from `X` and from `Y` that are bi-Lipschitz equivalent. -/
theorem isQuasiIsometric_iff_exists_biLipschitzWith :
    IsQuasiIsometric X Y ↔ ∃ (X' : Type u) (Y' : Type v) (_ : MetricSpace X') (_ : MetricSpace Y'),
      correspondenceEGHDist X X' ≠ ⊤ ∧ correspondenceEGHDist Y Y' ≠ ⊤ ∧
        ∃ (e : X' ≃ Y') (K₁ K₂ : ℝ≥0), BiLipschitzWith K₁ K₂ e := by
  constructor
  · intro h
    obtain ⟨S, T, hS, hT, e, K₁, K₂, he⟩ := isQuasiIsometric_iff_exists_isSeparatedNet.1 h
    exact ⟨S, T, { eq_of_dist_eq_zero := @hS.eq_of_dist_eq_zero },
      { eq_of_dist_eq_zero := @hT.eq_of_dist_eq_zero },
      hS.isNet.correspondenceEGHDist_ne_top, hT.isNet.correspondenceEGHDist_ne_top, e, K₁, K₂, he⟩
  · rintro ⟨X', Y', _, _, hX, hY, e, K₁, K₂, he⟩
    exact ((isQuasiIsometric_of_correspondenceEGHDist_ne_top hX).trans
      (isQuasiIsometric_of_biLipschitzWith he)).trans
        (isQuasiIsometric_of_correspondenceEGHDist_ne_top hY).symm

end TopComb.QuasiIsometries
