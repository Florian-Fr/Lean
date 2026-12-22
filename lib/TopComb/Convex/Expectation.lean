module

public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Finite-dimensional means in convex sets

The mean of an integrable vector in a finite-dimensional real space belongs to
every convex set carrying the vector almost everywhere. The set need not be closed.
After centering, work in a subspace of least dimension carrying the distribution.
A supporting functional at zero would vanish almost everywhere in this subspace.
-/

@[expose] public section

open MeasureTheory Set Module

namespace TopComb

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] [NeZero μ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem zero_mem_of_full_span {f : X → E} (hi : Integrable f μ)
    (h0 : ∫ x, f x ∂μ = 0)
    (hfull : ∀ V : Submodule ℝ E, (∀ᵐ x ∂μ, f x ∈ V) → V = ⊤)
    {C : Set E} (hc : Convex ℝ C) (hf : ∀ᵐ x ∂μ, f x ∈ C) : (0 : E) ∈ C := by
  let := FiniteDimensional.completeSpace ℝ E
  let A := affineSpan ℝ C
  have ha : ∀ᵐ x ∂μ, f x ∈ A := hf.mono fun _ hx => subset_affineSpan ℝ _ hx
  have hA : (0 : E) ∈ A := by
    have hm := A.convex.average_mem A.isClosed_of_finiteDimensional ha hi
    simpa [average_eq, h0] using hm
  have htop : A.direction = ⊤ := by
    apply hfull
    filter_upwards [ha] with x hx
    simpa using AffineSubspace.vsub_mem_direction hx hA
  have hint : (interior C).Nonempty := hc.interior_nonempty_iff_affineSpan_eq_top.mpr
    ((AffineSubspace.direction_eq_top_iff_of_nonempty ⟨0, hA⟩).mp htop)
  by_contra h
  obtain ⟨L, hL, hle⟩ := geometric_hahn_banach_of_nonempty_interior_point hc
    (fun hh => h (interior_subset hh)) hint
  have hn : 0 ≤ᵐ[μ] fun x => (-L) (f x) := by
    filter_upwards [hf] with x hx
    simpa using hle (f x) hx
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn ((-L).integrable_comp hi)).mp
    (by rw [(-L).integral_comp_comm hi, h0, map_zero])
  have hk : LinearMap.ker L.toLinearMap = ⊤ := by
    apply hfull
    filter_upwards [hz] with x hx
    change L (f x) = 0
    simpa using hx
  exact hL (ContinuousLinearMap.ext fun x => LinearMap.congr_fun (LinearMap.ker_eq_top.mp hk) x)

/-- The mean of an integrable vector in a finite-dimensional real space
belongs to any convex set containing its values almost everywhere. -/
theorem average_mem_convex {f : X → E} (hi : Integrable f μ)
    {C : Set E} (hc : Convex ℝ C) (hf : ∀ᵐ x ∂μ, f x ∈ C) :
    (⨍ x, f x ∂μ) ∈ C := by
  let := FiniteDimensional.completeSpace ℝ E
  let m := ⨍ x, f x ∂μ
  let g := fun x => f x - m
  have hg : Integrable g μ := hi.sub (integrable_const _)
  have h0 : ∫ x, g x ∂μ = 0 := by
    unfold g m
    rw [integral_sub hi (integrable_const _), integral_const, average_eq,
      smul_inv_smul₀ measureReal_univ_pos.ne', sub_self]
  obtain ⟨V, hV, hmin⟩ := exists_minimalFor_of_wellFoundedLT
    (fun V : Submodule ℝ E => ∀ᵐ x ∂μ, g x ∈ V) (fun V => finrank ℝ V)
    ⟨⊤, by simp⟩
  obtain ⟨U, hU⟩ := V.exists_isCompl
  let p := (V.projectionOnto U hU).toContinuousLinearMap
  have heq : ∀ᵐ x ∂μ, (p (g x) : E) = g x := by
    filter_upwards [hV] with x hx
    exact congrArg Subtype.val (Submodule.projectionOnto_apply_of_mem_left hU hx)
  have hfull (W : Submodule ℝ V) (hW : ∀ᵐ x ∂μ, p (g x) ∈ W) : W = ⊤ := by
    have hmem : ∀ᵐ x ∂μ, g x ∈ W.map V.subtype := by
      filter_upwards [hW, heq] with x hx he
      exact ⟨_, hx, he⟩
    have hle := W.finrank_map_le V.subtype
    apply Submodule.eq_top_of_finrank_eq
    exact le_antisymm W.finrank_le
      ((hmin hmem (hle.trans W.finrank_le)).trans hle)
  let D : Set V := {y | (y : E) + m ∈ C}
  have hd : Convex ℝ D := by
    intro x hx y hy a b ha hb hab
    change a • (x : E) + b • (y : E) + m ∈ C
    have ht := hc (show (x : E) + m ∈ C from hx) (show (y : E) + m ∈ C from hy) ha hb hab
    rwa [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul] at ht
  have hD : ∀ᵐ x ∂μ, p (g x) ∈ D := by
    filter_upwards [hf, heq] with x hx he
    change (p (g x) : E) + m ∈ C
    rwa [he, show g x = f x - m from rfl, sub_add_cancel]
  have hz : ∫ x, p (g x) ∂μ = 0 := by rw [p.integral_comp_comm hg, h0, map_zero]
  have h := zero_mem_of_full_span (p.integrable_comp hg) hz hfull hd hD
  change (0 : E) + m ∈ C at h
  rwa [zero_add] at h

/-- The convex hull here is the ordinary convex hull, even for a nonclosed carrier. -/
theorem average_mem_convexHull_image {f : X → E} (hi : Integrable f μ)
    {A : Set X} (hA : ∀ᵐ x ∂μ, x ∈ A) :
    (⨍ x, f x ∂μ) ∈ convexHull ℝ (f '' A) :=
  average_mem_convex hi (convex_convexHull _ _) <|
    hA.mono fun _ hx => subset_convexHull _ _ (mem_image_of_mem _ hx)

end TopComb
