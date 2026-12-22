module

public import TauCeti.Geometry.Manifold.TubularNeighborhood.LocalInverse
public import TopComb.Index.EquivHopf.ManifoldEmbedding
public import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Geometry.Manifold.Immersion.Differential
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Smooth equivariant nearest-point projection

For a compact embedded manifold, the local inverses to normal addition from Tau Ceti
patch together to give a smooth nearest-point projection on a uniform metric tube.
We minimize squared distance and use injectivity of normal addition to identify the
minimizers. The projection is therefore equivariant for any orthogonal group action
preserving the embedded manifold.

The finite-group case combines this construction with an equivariant Whitney embedding.
The manifold is assumed nonempty because the projection is represented by a total
function to the source manifold, with smoothness and equivariance on the tube.
-/

@[expose] public section

noncomputable section

open TauCeti Set Metric Topology Filter Manifold
open scoped ContDiff RealInnerProductSpace

namespace TopComb.EquivHopf

variable {E V H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {f : M → V}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
/-- The displacement from a closest point of an immersed manifold is normal there.
This argument uses only the first derivative and the absence of boundary. -/
theorem sub_mem_normalSubspace_of_nearest (hf : ContMDiff I 𝓘(ℝ, V) ∞ f)
    {z : V} {x : M} (hx : ∀ y, dist z (f x) ≤ dist z (f y)) :
    z - f x ∈ normalSubspace I f x := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  let e := extChartAt I x
  let g := f ∘ e.symm
  have he : x ∈ e.source := mem_extChartAt_source x
  have hg : ContDiffOn ℝ ∞ g e.target :=
    contMDiffOn_iff_contDiffOn.mp (hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm x))
  have hd : DifferentiableAt ℝ g (e x) :=
    (hg.contDiffAt (extChartAt_target_mem_nhds x)).differentiableAt (by simp)
  have hmin : IsLocalMin (fun u => ‖z - g u‖ ^ 2) (e x) := by
    refine Eventually.of_forall fun u => ?_
    simp only [g, Function.comp_apply, e.left_inv he, ← dist_eq_norm]
    exact pow_le_pow_left₀ dist_nonneg (hx (e.symm u)) _
  have hz := hmin.hasFDerivAt_eq_zero
    ((hasFDerivAt_const z (e x) (𝕜 := ℝ)).sub hd.hasFDerivAt).norm_sq
  rw [normalSubspace_eq_of_mem_source he hd, Submodule.mem_orthogonal]
  rintro _ ⟨u, rfl⟩
  apply inner_eq_zero_symm.mp
  have h := DFunLike.congr_fun hz u
  simp [g, e.left_inv he] at h
  rw [inner_sub_left, sub_eq_zero]
  exact (sub_eq_zero.mp h).symm

/-- Smooth nearest-point projection in a tube, with values in the source manifold.
The projection is defined everywhere, but smoothness and uniqueness are asserted only
inside the thickening. Any normal displacement of length below the radius recovers
its base point. -/
structure IsNearestRetraction (I : ModelWithCorners ℝ E H) (f : M → V) (δ : ℝ)
    (r : V → M) : Prop where
  pos : 0 < δ
  smooth : ContMDiffOn 𝓘(ℝ, V) I ∞ r (thickening δ (range f))
  leftInverse : Function.LeftInverse r f
  nearest : ∀ z x, dist z (f (r z)) ≤ dist z (f x)
  unique : ∀ z ∈ thickening δ (range f), ∀ x, dist z (f x) ≤ dist z (f (r z)) → x = r z
  normal : ∀ z, z - f (r z) ∈ normalSubspace I f (r z)
  normal_add : ∀ x v, v ∈ normalSubspace I f x → ‖v‖ < δ → r (f x + v) = x

section Compact

variable [CompactSpace M] [Nonempty M]

/-- A compact embedded manifold without boundary has a smooth nearest-point projection
on a uniform metric tube. -/
theorem exists_smooth_nearest_retraction (he : IsSmoothEmbedding I 𝓘(ℝ, V) ∞ f) :
    ∃ (δ : ℝ) (r : V → M), IsNearestRetraction I f δ r := by
  have hf := he.contMDiff
  have himm := he.isImmersion.mfderiv_injective (by simp)
  have : IsManifold I 2 M := .of_le (n := ∞) (by simp)
  obtain ⟨ε, hε, hTube⟩ :=
    exists_isOpenEmbedding_normalTube (hf.of_le (by simp)) himm he.isEmbedding.injective
  have hmin : ∀ z : V, ∃ x, ∀ y, dist z (f x) ≤ dist z (f y) := by
    intro z
    obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMinOn univ_nonempty
      ((continuous_const (y := z)).dist hf.continuous).continuousOn
    exact ⟨x, fun y => hx (mem_univ y)⟩
  choose r hr using hmin
  have hn (z : V) := sub_mem_normalSubspace_of_nearest hf (hr z)
  have hproj {z : V} {x : M} (hx : z - f x ∈ normalSubspace I f x)
      (hd : dist z (f x) < ε) : r z = x := by
    let p : normalTube I f ε := ⟨(r z, z - f (r z)), mem_normalTube.mpr
      ⟨hn z, (dist_eq_norm z _).symm ▸ (hr z x).trans_lt hd⟩⟩
    let q : normalTube I f ε := ⟨(x, z - f x), mem_normalTube.mpr
      ⟨hx, (dist_eq_norm z _).symm ▸ hd⟩⟩
    have hpq : p = q := by
      apply hTube.injective
      change f (r z) + (z - f (r z)) = f x + (z - f x)
      rw [add_sub_cancel, add_sub_cancel]
    exact congrArg (fun a : normalTube I f ε => a.val.1) hpq
  have hs : range f ⊆ interior {z | ContMDiffAt 𝓘(ℝ, V) I ∞ r z} := by
    rintro _ ⟨x, rfl⟩
    have : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
    obtain ⟨U, -, hx, t, ht, hxt, -, q, hq, hl, hqN⟩ :=
      exists_contMDiffOn_normalRetraction (n := ∞) (hf.of_le (by simp)) x (himm x) (by simp)
    have hd : ∀ᶠ z in 𝓝 (f x), dist z (f (q z)) < ε :=
      (continuousAt_id.dist (hf.continuous.continuousAt.comp
        (hq.contMDiffAt (ht.mem_nhds hxt)).continuousAt)).eventually
          (gt_mem_nhds (by simpa [hl x hx] using hε))
    have heq : r =ᶠ[𝓝 (f x)] q := by
      filter_upwards [ht.mem_nhds hxt, hd] with z hz hd'
      exact hproj (hqN z hz).2 hd'
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [ht.mem_nhds hxt, eventually_eventually_nhds.mpr heq] with z hz heq'
    exact (hq.contMDiffAt (ht.mem_nhds hz)).congr_of_eventuallyEq heq'
  obtain ⟨δ, hδ, ht⟩ :=
    (isCompact_range hf.continuous).exists_thickening_subset_open isOpen_interior hs
  refine ⟨min ε δ, r, lt_min hε hδ, ?_, ?_, hr, ?_, hn, ?_⟩
  · intro z hz
    have hrz : ContMDiffAt 𝓘(ℝ, V) I ∞ r z :=
      interior_subset (ht (thickening_mono (min_le_right ε δ) _ hz))
    exact hrz.contMDiffWithinAt
  · intro x
    exact hproj (by simp) (by simpa using hε)
  · intro z hz x hx
    obtain ⟨_, ⟨y, rfl⟩, hy⟩ := mem_thickening_iff.mp hz
    have hx' := sub_mem_normalSubspace_of_nearest hf (fun y => hx.trans (hr z y))
    exact (hproj hx' (lt_of_le_of_lt (hx.trans (hr z y)) (lt_of_lt_of_le hy
      (min_le_left ε δ)))).symm
  · intro x v hv hv'
    apply hproj
    · simpa using hv
    · simpa [dist_eq_norm] using lt_of_lt_of_le hv' (min_le_left ε δ)

variable {G : Type*} [Group G] (τ : G →* Equiv.Perm M) (ρ : G →* (V ≃L[ℝ] V))

/-- Orthogonal actions preserve the metric tube and commute with projection, by
uniqueness of a closest point. Finiteness of the acting group is unnecessary here. -/
theorem exists_equivariant_smooth_nearest_retraction
    (hρ : ∀ g v, ‖ρ g v‖ = ‖v‖) (he : IsSmoothEmbedding I 𝓘(ℝ, V) ∞ f)
    (heq : ∀ g x, f (τ g x) = ρ g (f x)) :
    ∃ (δ : ℝ) (r : V → M), IsNearestRetraction I f δ r ∧
      (∀ g, MapsTo (ρ g) (thickening δ (range f)) (thickening δ (range f))) ∧
      ∀ g z, z ∈ thickening δ (range f) → r (ρ g z) = τ g (r z) := by
  obtain ⟨δ, r, hr⟩ := exists_smooth_nearest_retraction he
  have heqd (g : G) (z : V) (x : M) : dist (ρ g z) (f (τ g x)) = dist z (f x) := by
    rw [heq, dist_eq_norm, ← map_sub, hρ, dist_eq_norm]
  have hinv (g : G) : MapsTo (ρ g) (thickening δ (range f)) (thickening δ (range f)) := by
    intro z hz
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := mem_thickening_iff.mp hz
    exact mem_thickening_iff.mpr ⟨_, mem_range_self (τ g x), (heqd g z x).trans_lt hx⟩
  refine ⟨δ, r, hr, hinv, fun g z hz => (hr.unique _ (hinv g hz) _ ?_).symm⟩
  obtain ⟨x, hx⟩ := (τ g).surjective (r (ρ g z))
  rw [← hx, heqd, heqd]
  exact hr.nearest z x

local notation "U" n:max => EuclideanSpace ℝ (Fin n)

/-- A smooth action of a finite group on a compact nonempty manifold has a Euclidean
realization with a smooth equivariant retraction from an invariant open metric tube. -/
theorem exists_equivariant_smooth_embedding_retraction [T2Space M] [Fintype G]
    (hτ : ∀ g, ContMDiff I I ∞ (τ g)) :
    ∃ (n : ℕ) (f : M → OrbitSum G (U n)) (δ : ℝ) (r : OrbitSum G (U n) → M),
      IsSmoothEmbedding I 𝓘(ℝ, OrbitSum G (U n)) ∞ f ∧
      (∀ g x, f (τ g x) = shiftRepresentation G (U n) g (f x)) ∧
      IsNearestRetraction I f δ r ∧
      (∀ g, MapsTo (shiftRepresentation G (U n) g) (thickening δ (range f))
        (thickening δ (range f))) ∧
      ∀ g z, z ∈ thickening δ (range f) →
        r (shiftRepresentation G (U n) g z) = τ g (r z) := by
  obtain ⟨n, f, he, heq⟩ := exists_equivariant_smooth_embedding τ hτ
  obtain ⟨δ, r, hr, hU, hr'⟩ := exists_equivariant_smooth_nearest_retraction τ
    (shiftRepresentation G (U n)) norm_shiftRepresentation he heq
  exact ⟨n, f, δ, r, he, heq, hr, hU, hr'⟩

end Compact

section Tube

variable {δ : ℝ} {r : V → M}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [I.Boundaryless] [IsManifold I ∞ M]

/-- Membership in the metric tube can be tested at the projected point. -/
theorem IsNearestRetraction.mem_iff (hr : IsNearestRetraction I f δ r) (z : V) :
    z ∈ thickening δ (range f) ↔ ‖z - f (r z)‖ < δ := by
  rw [← dist_eq_norm, mem_thickening_iff]
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, hx⟩
    exact (hr.nearest z x).trans_lt hx
  · exact fun h => ⟨_, mem_range_self (r z), h⟩

/-- Normal addition identifies the open normal disk bundle of radius `δ` with the
metric thickening of the same radius. Its inverse records projection and displacement. -/
def IsNearestRetraction.tubeHomeomorph (hr : IsNearestRetraction I f δ r)
    (hf : Continuous f) : normalTube I f δ ≃ₜ thickening δ (range f) := by
  let a : normalTube I f δ → thickening δ (range f) := fun p =>
    ⟨f p.val.1 + p.val.2, by
      have hp := mem_normalTube.mp p.property
      rw [hr.mem_iff, hr.normal_add _ _ hp.1 hp.2, add_sub_cancel_left]
      exact hp.2⟩
  let b : thickening δ (range f) → normalTube I f δ := fun z =>
    ⟨(r z, z.val - f (r z)), mem_normalTube.mpr ⟨hr.normal z, (hr.mem_iff z).mp z.property⟩⟩
  refine ⟨⟨a, b, ?_, ?_⟩, ?_, ?_⟩
  · intro p
    apply Subtype.ext
    change (r (f p.val.1 + p.val.2), f p.val.1 + p.val.2 - f (r (f p.val.1 + p.val.2))) = p.val
    have hp := mem_normalTube.mp p.property
    rw [hr.normal_add _ _ hp.1 hp.2, add_sub_cancel_left]
  · intro z
    apply Subtype.ext
    exact add_sub_cancel _ _
  · exact ((hf.comp continuous_subtype_val.fst).add continuous_subtype_val.snd).subtype_mk _
  · have hc := continuousOn_iff_continuous_domRestrict.mp hr.smooth.continuousOn
    exact (hc.prodMk (continuous_subtype_val.sub (hf.comp hc))).subtype_mk _


@[simp] theorem IsNearestRetraction.tubeHomeomorph_apply
    (hr : IsNearestRetraction I f δ r) (hf : Continuous f) (p : normalTube I f δ) :
    (hr.tubeHomeomorph hf p).val = f p.val.1 + p.val.2 := rfl

@[simp] theorem IsNearestRetraction.tubeHomeomorph_symm_apply
    (hr : IsNearestRetraction I f δ r) (hf : Continuous f) (z : thickening δ (range f)) :
    ((hr.tubeHomeomorph hf).symm z).val = (r z, z.val - f (r z)) := rfl

end Tube

end TopComb.EquivHopf
