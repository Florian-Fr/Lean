module

public import GeodesicComplexity.Defs
public import Mathlib.Analysis.Convex.Intrinsic

@[expose] public section

/-!
# The relative interior of the standard simplex (Definitions 2.1 and 2.2)

The affine hull of Definition 2.1 is Mathlib's `affineSpan`, and the relative interior of
Definition 2.2 (the interior of a set in its affine hull) is Mathlib's `intrinsicInterior`. This
file shows that the relative interior of `Δ_i` is the set of its points with all coordinates
positive, so that `relint F` (defined as the image of that set) is the image of the relative
interior of `Δ_i` as printed.
-/

open Set Filter Topology

namespace GeodesicComplexity

/-- The hyperplane `∑ t = 1` as an affine subspace. -/
noncomputable def sumOneHyperplane (i : ℕ) : AffineSubspace ℝ (Fin (i + 1) → ℝ) :=
  (affineSpan ℝ {(1 : ℝ)}).comap
    (∑ j, LinearMap.proj (R := ℝ) (φ := fun _ : Fin (i + 1) => ℝ) j).toAffineMap

lemma mem_sumOneHyperplane {i : ℕ} {t : Fin (i + 1) → ℝ} :
    t ∈ sumOneHyperplane i ↔ ∑ j, t j = 1 := by
  simp [sumOneHyperplane, AffineSubspace.mem_comap]

lemma sum_eq_one_of_mem_affineSpan {i : ℕ} {t : Fin (i + 1) → ℝ} (ht : t ∈ affineSpan ℝ (Δ i)) :
    ∑ j, t j = 1 := by
  have : affineSpan ℝ (Δ i) ≤ sumOneHyperplane i :=
    affineSpan_le.mpr fun s hs => mem_sumOneHyperplane.mpr hs.2
  exact mem_sumOneHyperplane.mp (this ht)

-- Mathlib deprecates `stdSimplex` for the bundled `StdSimplex`, which has a different type.
set_option linter.deprecated false in
/-- **Definitions 2.1 and 2.2** for the standard simplex: its relative interior (the interior in
its affine hull) is the set of its points with all coordinates positive. -/
theorem intrinsicInterior_Δ (i : ℕ) :
    intrinsicInterior ℝ (Δ i) = {t | (∀ j, 0 < t j) ∧ ∑ j, t j = 1} := by
  ext t
  constructor
  · intro ht
    have htΔ : t ∈ Δ i := intrinsicInterior_subset ht
    refine ⟨fun j => (htΔ.1 j).lt_of_ne fun hj => ?_, htΔ.2⟩
    obtain ⟨y, hy, rfl⟩ := mem_intrinsicInterior.mp ht
    -- some other coordinate is nonzero
    obtain ⟨j', -, hj'⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ)
      (f := fun a => (y : Fin (i + 1) → ℝ) a) (by rw [htΔ.2]; exact one_ne_zero)
    have hjj' : j' ≠ j := fun h => hj' (h ▸ hj.symm)
    set v : Fin (i + 1) → ℝ := Pi.single j' 1 - Pi.single j 1
    have hv : v ∈ (affineSpan ℝ (Δ i)).direction :=
      AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ (single_mem_stdSimplex ℝ j'))
        (subset_affineSpan ℝ _ (single_mem_stdSimplex ℝ j))
    let u : ℝ → affineSpan ℝ (Δ i) := fun ε =>
      ⟨ε • v + y, AffineSubspace.vadd_mem_of_mem_direction
        (Submodule.smul_mem _ ε hv) y.2⟩
    have hu : Tendsto u (𝓝[>] 0) (𝓝 y) := by
      rw [tendsto_subtype_rng]
      have hc : Continuous fun ε : ℝ => ε • v + (y : Fin (i + 1) → ℝ) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hev := hu.eventually (mem_interior_iff_mem_nhds.mp hy)
    obtain ⟨ε, hεΔ, hε⟩ := (hev.and self_mem_nhdsWithin).exists
    have := hεΔ.1 j
    have hyj : (y : Fin (i + 1) → ℝ) j = 0 := hj.symm
    simp [u, v, hjj', hyj] at this
    linarith [mem_Ioi.mp hε]
  · rintro ⟨hpos, hsum⟩
    have htΔ : t ∈ Δ i := ⟨fun j => (hpos j).le, hsum⟩
    refine mem_intrinsicInterior.mpr ⟨⟨t, subset_affineSpan ℝ _ htΔ⟩, ?_, rfl⟩
    rw [mem_interior_iff_mem_nhds]
    have hU : IsOpen {u : Fin (i + 1) → ℝ | ∀ j, 0 < u j} := by
      simp only [ofPred_forall]
      exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_apply j)
    refine Filter.mem_of_superset
      ((hU.preimage continuous_subtype_val).mem_nhds hpos) fun z hz => ?_
    exact ⟨fun j => (hz j).le, sum_eq_one_of_mem_affineSpan z.2⟩

/-- **Definition 2.2** for an embedded simplex: `relint F` is the image of the relative interior
(`intrinsicInterior`) of `Δ_i`. -/
theorem relint_eq_image_intrinsicInterior {X : Type*} [TopologicalSpace X] {i : ℕ}
    (F : EmbSimplex X i) : relint F = F '' (Subtype.val ⁻¹' intrinsicInterior ℝ (Δ i)) := by
  have : openSimplex i = Subtype.val ⁻¹' {t | (∀ j, 0 < t j) ∧ ∑ j, t j = 1} := by
    ext t
    exact ⟨fun h => ⟨h, t.2.2⟩, fun h => h.1⟩
  rw [intrinsicInterior_Δ, relint, this]

end GeodesicComplexity
