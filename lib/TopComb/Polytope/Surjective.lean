module

public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint
public import TauCeti.Analysis.Convex.Exposed
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

/-!
# Face-preserving self-maps of polytopes are surjective

Let `P` be a polytope (`Convex.IsPolytope`) in a finite-dimensional real inner product space and
`F` a map continuous on `P` with `F x ∈ minimalFace P x` for every `x ∈ P`, that is, `F` maps
every face of `P` into itself. Then `F` maps `P` onto `P` (`surjOn_of_mem_minimalFace`). This is
the polytopal analogue of `FairDivision.simplex_surjective`; the polytope may have empty interior.

The proof uses Brouwer's fixed point theorem for compact convex sets (Tau Ceti) and the metric
projection `nearestPt K` onto a nonempty closed convex set `K`, which is `1`-Lipschitz
(`dist_nearestPt_le`) by the variational inequality of the nearest point
(`inner_sub_nearestPt_le_zero`). For a target `p ∈ P`, a fixed point `x` of
`x ↦ nearestPt P (x + p - F x)` satisfies `⟪p - F x, z - x⟫ ≤ 0` for all `z ∈ P`. Taking `z = p`
and `z = x + t (x - F x)` (a point of `minimalFace P x` for small `t > 0`, since `x` lies in its
relative interior) gives `‖p - F x‖² ≤ 0`.

`subset_of_isFace_of_mem_intrinsicInterior` records the face property used with it: a face of
`P` that contains a relative interior point of a subset `S ⊆ P` contains `S`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace

namespace TopComb.Polytope

section Faces

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A face of `P` that contains a point of the relative interior of a subset `S ⊆ P` contains
all of `S`. -/
theorem subset_of_isFace_of_mem_intrinsicInterior {P F S : Set E} (hF : Convex.IsFace P F)
    (hSP : S ⊆ P) {x : E} (hxF : x ∈ F) (hx : x ∈ intrinsicInterior ℝ S) : S ⊆ F := by
  have h := IsExposed.eq_of_mem_intrinsicInterior (IsExposed.inter_of_subset hF hSP)
    ⟨hxF, intrinsicInterior_subset hx⟩ hx
  intro y hy
  rw [← h] at hy
  exact hy.1

/-- If `x` lies in the relative interior of a subset `S` of a polytope `P` (for instance of a
simplex of a triangulation of `P`), then `S` lies in the minimal face of `P` containing `x`. -/
theorem subset_minimalFace_of_mem_intrinsicInterior {P S : Set E} (hP : Convex.IsPolytope P)
    (hSP : S ⊆ P) {x : E} (hx : x ∈ intrinsicInterior ℝ S) : S ⊆ Convex.minimalFace P x :=
  subset_of_isFace_of_mem_intrinsicInterior
    (Convex.isFace_minimalFace hP (hSP (intrinsicInterior_subset hx))) hSP
    (Convex.mem_minimalFace P x) hx

/-- Minimal faces are monotone: if `y` lies in the minimal face of `x`, then so does the whole
minimal face of `y`. -/
theorem minimalFace_subset_minimalFace {P : Set E} (hP : Convex.IsPolytope P) {x y : E}
    (hx : x ∈ P) (hy : y ∈ Convex.minimalFace P x) :
    Convex.minimalFace P y ⊆ Convex.minimalFace P x :=
  Convex.minimalFace_subset (Convex.isFace_minimalFace hP hx) hy

end Faces

section Projection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The metric projection onto `K`: a nearest point of `K` to `x` if there is one (always the case
for a nonempty closed convex set in a complete space), and `x` otherwise. -/
def nearestPt (K : Set E) (x : E) : E :=
  open Classical in if h : ∃ v ∈ K, ‖x - v‖ = ⨅ w : K, ‖x - w‖ then h.choose else x

variable [CompleteSpace E] {K : Set E}

theorem nearestPt_spec (hne : K.Nonempty) (hcl : IsClosed K) (hconv : Convex ℝ K) (x : E) :
    nearestPt K x ∈ K ∧ ‖x - nearestPt K x‖ = ⨅ w : K, ‖x - w‖ := by
  have h := exists_norm_eq_iInf_of_complete_convex hne hcl.isComplete hconv x
  rw [nearestPt, dite_eq_left_of_eq_true (eq_true h)]
  exact h.choose_spec

theorem nearestPt_mem (hne : K.Nonempty) (hcl : IsClosed K) (hconv : Convex ℝ K) (x : E) :
    nearestPt K x ∈ K :=
  (nearestPt_spec hne hcl hconv x).1

/-- The variational inequality of the metric projection. -/
theorem inner_sub_nearestPt_le_zero (hne : K.Nonempty) (hcl : IsClosed K) (hconv : Convex ℝ K)
    (x : E) {w : E} (hw : w ∈ K) : ⟪x - nearestPt K x, w - nearestPt K x⟫ ≤ 0 :=
  (norm_eq_iInf_iff_real_inner_le_zero hconv (nearestPt_mem hne hcl hconv x)).1
    (nearestPt_spec hne hcl hconv x).2 w hw

/-- The metric projection onto a nonempty closed convex set is `1`-Lipschitz. -/
theorem dist_nearestPt_le (hne : K.Nonempty) (hcl : IsClosed K) (hconv : Convex ℝ K) (x y : E) :
    dist (nearestPt K x) (nearestPt K y) ≤ dist x y := by
  set a := nearestPt K x
  set b := nearestPt K y
  have h1 : ⟪x - a, b - a⟫ ≤ 0 :=
    inner_sub_nearestPt_le_zero hne hcl hconv x (nearestPt_mem hne hcl hconv y)
  have h2 : ⟪y - b, a - b⟫ ≤ 0 :=
    inner_sub_nearestPt_le_zero hne hcl hconv y (nearestPt_mem hne hcl hconv x)
  have e : ⟪x - y, a - b⟫ = ⟪x - a, a - b⟫ + ⟪a - b, a - b⟫ + ⟪b - y, a - b⟫ := by
    rw [← inner_add_left, ← inner_add_left]
    congr 1
    abel
  have e1 : ⟪x - a, a - b⟫ = -⟪x - a, b - a⟫ := by rw [← inner_neg_right, neg_sub]
  have e2 : ⟪b - y, a - b⟫ = -⟪y - b, a - b⟫ := by rw [← inner_neg_left, neg_sub]
  have hsq : ‖a - b‖ ^ 2 ≤ ‖x - y‖ * ‖a - b‖ := by
    rw [← real_inner_self_eq_norm_sq]
    linarith [real_inner_le_norm (x - y) (a - b)]
  rw [dist_eq_norm, dist_eq_norm]
  nlinarith [norm_nonneg (a - b), norm_nonneg (x - y)]

theorem lipschitzWith_nearestPt (hne : K.Nonempty) (hcl : IsClosed K) (hconv : Convex ℝ K) :
    LipschitzWith 1 (nearestPt K) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    simpa using dist_nearestPt_le hne hcl hconv x y

theorem continuous_nearestPt (hne : K.Nonempty) (hcl : IsClosed K) (hconv : Convex ℝ K) :
    Continuous (nearestPt K) :=
  (lipschitzWith_nearestPt hne hcl hconv).continuous

end Projection

section Surjective

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Face-preserving self-maps of polytopes are surjective.** A map `F` continuous on a polytope
`P` with `F x ∈ minimalFace P x` for all `x ∈ P` maps `P` onto `P`. -/
theorem surjOn_of_mem_minimalFace {P : Set E} (hP : Convex.IsPolytope P) {F : E → E}
    (hF : ContinuousOn F P) (hface : ∀ x ∈ P, F x ∈ Convex.minimalFace P x) :
    SurjOn F P P := by
  intro p hp
  have hne : P.Nonempty := ⟨p, hp⟩
  obtain ⟨S, hS⟩ := hP
  have hcomp : IsCompact P := hS ▸ S.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  have hconv : Convex ℝ P := hS ▸ convex_convexHull ℝ _
  have hcl : IsClosed P := hcomp.isClosed
  have hP' : Convex.IsPolytope P := ⟨S, hS⟩
  set g : E → E := fun x => nearestPt P (x + p - F x)
  have hg : ContinuousOn g P :=
    (continuous_nearestPt hne hcl hconv).comp_continuousOn
      ((continuousOn_id.add continuousOn_const).sub hF)
  have hgP : MapsTo g P P := fun x _ => nearestPt_mem hne hcl hconv _
  obtain ⟨x, hxP, hfix⟩ :=
    TauCeti.brouwerFixedPoint_compactConvex_continuousOn hcomp hconv hne hg hgP
  have hgx : nearestPt P (x + p - F x) = x := hfix
  -- the variational inequality at the fixed point
  have hvar : ∀ z ∈ P, ⟪p - F x, z - x⟫ ≤ 0 := by
    intro z hz
    have h := inner_sub_nearestPt_le_zero hne hcl hconv (x + p - F x) hz
    rw [hgx] at h
    have : x + p - F x - x = p - F x := by abel
    rwa [this] at h
  -- moving from `x` away from `F x` stays in the minimal face of `x`
  set M := Convex.minimalFace P x
  have hxM : x ∈ intrinsicInterior ℝ M := Convex.mem_intrinsicInterior_minimalFace hP' hxP
  have hMP : M ⊆ P := Convex.minimalFace_subset_self hxP
  have hv : x - F x ∈ (affineSpan ℝ M).direction := by
    rw [direction_affineSpan]
    exact vsub_mem_vectorSpan ℝ (Convex.mem_minimalFace P x) (hface x hxP)
  obtain ⟨ε, hε, hεpos⟩ := (((TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hxM
    hv).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi 0))).exists
  have h1 := hvar p hp
  have h2 := hvar _ (hMP hε)
  rw [add_sub_cancel_left, inner_smul_right] at h2
  have h3 : ⟪p - F x, x - F x⟫ ≤ 0 := by
    by_contra h
    push Not at h
    have := mul_pos (mem_Ioi.1 hεpos) h
    linarith
  have h4 : ⟪p - F x, p - F x⟫ ≤ 0 := by
    have : p - F x = (p - x) + (x - F x) := by abel
    calc ⟪p - F x, p - F x⟫ = ⟪p - F x, p - x⟫ + ⟪p - F x, x - F x⟫ := by
          rw [← inner_add_right]; congr 1
      _ ≤ 0 := by linarith
  have h5 : p - F x = 0 := by
    rw [real_inner_self_eq_norm_sq] at h4
    exact norm_eq_zero.1 (by nlinarith [norm_nonneg (p - F x)])
  exact ⟨x, hxP, (sub_eq_zero.1 h5).symm⟩

end Surjective

end TopComb.Polytope
