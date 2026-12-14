module

public import TopComb.RegNbhd.SimplexCoord
public import TauCeti.Analysis.Convex.SimplicialComplex.Arrangement
public import TauCeti.Analysis.Convex.SimplicialComplex.Carrier
public import TauCeti.Analysis.Convex.SimplicialComplex.Restrict
public import TauCeti.Topology.PL.Map
public import Mathlib.Analysis.Convex.SimplicialComplex.AffineIndependentUnion
public import Mathlib.Analysis.Normed.Affine.Convex
public import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.Basic
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

/-!
# Triangulating a convex polytope along finitely many PL functions (C3(b))

A compact convex polyhedron `P` in a finite-dimensional real normed space has a finite
triangulation on whose simplices finitely many given functions, PL on `P`, are affine
(`exists_triangulation`). We put `P` into a large simplex, subdivide that simplex along `P` and the
cells of the functions (TauCeti's `exists_isSubdivision_convexHull_subset_of_inter_nonempty`), and
keep the simplices inside `P`.
-/

noncomputable section

open Set Finset Geometry Topology

namespace TopComb.RegNbhd

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A bounded set lies in an affinely independent simplex. -/
theorem exists_simplex_superset {P : Set E} (hP : Bornology.IsBounded P) :
    ∃ V : Finset E, V.Nonempty ∧ AffineIndependent ℝ ((↑) : ↥(V : Set E) → E) ∧
      P ⊆ convexHull ℝ (V : Set E) := by
  classical
  obtain ⟨b, hx, -⟩ := exists_mem_interior_convexHull_affineBasis (x := (0 : E))
    (s := univ) Filter.univ_mem
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hx)
  obtain ⟨R, hR⟩ := hP.subset_closedBall 0
  set lam : ℝ := (max R 1 + 1) / r with hlam
  have hlam0 : 0 < lam := div_pos (by positivity) hr
  let h : E →ᵃ[ℝ] E := AffineMap.homothety 0 lam
  have hinj : Function.Injective h := by
    intro y z hyz
    simp only [h, AffineMap.homothety_apply, vsub_eq_sub, sub_zero, vadd_eq_add, add_zero] at hyz
    exact smul_right_injective E hlam0.ne' hyz
  have himg : ((Finset.univ.image (h ∘ b) : Finset E) : Set E) = h '' range b := by
    ext z
    simp
  refine ⟨Finset.univ.image (h ∘ b), Finset.univ_nonempty.image _, ?_, fun y hy => ?_⟩
  · have := (b.ind.map' h hinj).range
    rw [himg, ← Set.range_comp]
    exact this
  · have hy' : lam⁻¹ • y ∈ convexHull ℝ (range b) := by
      refine hball (Metric.mem_ball.2 ?_)
      rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hlam0]
      have hyR : ‖y‖ ≤ max R 1 := (mem_closedBall_zero_iff.1 (hR hy)).trans (le_max_left _ _)
      rw [inv_mul_lt_iff₀ hlam0, hlam, div_mul_cancel₀ _ hr.ne']
      linarith
    have := AffineMap.image_convexHull h (range b) ▸ mem_image_of_mem h hy'
    rw [himg]
    convert this using 1
    simp [h, AffineMap.homothety_apply, smul_smul, mul_inv_cancel₀ hlam0.ne']

omit [FiniteDimensional ℝ E] in
/-- The simplex on an affinely independent finset, with all its faces. -/
theorem exists_complex_convexHull [DecidableEq E] {V : Finset E} (hV : V.Nonempty)
    (hind : AffineIndependent ℝ ((↑) : ↥(V : Set E) → E)) :
    ∃ K : SimplicialComplex ℝ E, K.faces.Finite ∧ K.space = convexHull ℝ (V : Set E) := by
  let K : SimplicialComplex ℝ E :=
    SimplicialComplex.ofAffineIndependent (PreAbstractSimplicialComplex.simplex V)
      (hind.mono (iUnion₂_subset fun s hs =>
        Finset.coe_subset.2 (PreAbstractSimplicialComplex.mem_simplex.1 hs).2))
  refine ⟨K, PreAbstractSimplicialComplex.finite_faces_simplex V, ?_⟩
  refine Subset.antisymm (fun y hy => ?_) ?_
  · obtain ⟨s, hs, hys⟩ := SimplicialComplex.mem_space_iff.1 hy
    exact convexHull_mono (Finset.coe_subset.2 (PreAbstractSimplicialComplex.mem_simplex.1 hs).2)
      hys
  · exact SimplicialComplex.convexHull_subset_space (K := K)
      (PreAbstractSimplicialComplex.mem_simplex.2 ⟨hV, subset_rfl⟩)

/-- **Triangulating a convex polytope along PL functions.** -/
theorem exists_triangulation {P : Set E} (hPc : IsCompact P) (hP : TauCeti.IsConvexPolyhedron P)
    {ι : Type*} [Finite ι] (ψ : ι → E → ℝ) (hψ : ∀ i, TauCeti.IsPiecewiseAffineOn (ψ i) P) :
    ∃ K : SimplicialComplex ℝ E, K.faces.Finite ∧ K.space = P ∧
      ∀ s ∈ K.faces, ∀ i, ∃ A : E →ᴬ[ℝ] ℝ, EqOn (ψ i) A (convexHull ℝ (s : Set E)) := by
  classical
  obtain ⟨V, hVne, hVind, hPV⟩ := exists_simplex_superset hPc.isBounded
  obtain ⟨K0, hK0f, hK0⟩ := exists_complex_convexHull hVne hVind
  choose n C A hC hcov heq using fun i => TauCeti.isPiecewiseAffineOn_iff.1 (hψ i)
  let D : Option (Σ i, Fin (n i)) → Set E := fun j => match j with
    | none => P
    | some ⟨i, k⟩ => C i k
  have hD : ∀ j, TauCeti.IsConvexPolyhedron (D j) := by
    rintro (_ | ⟨i, k⟩)
    exacts [hP, hC i k]
  have : Finite (Σ i, Fin (n i)) := inferInstance
  obtain ⟨K', hK'K, hK'f, hsub⟩ := SimplicialComplex.exists_isSubdivision_convexHull_subset_of_inter_nonempty hK0f hD
  have hK'space : K'.space = convexHull ℝ (V : Set E) := hK'K.space_eq.trans hK0
  have hPconv : Convex ℝ P := hP.convex
  refine ⟨K'.restrict P, hK'f.subset fun s hs => (SimplicialComplex.mem_restrict_faces.1 hs).1, ?_,
    fun s hs i => ?_⟩
  · refine Subset.antisymm (fun x hx => (SimplicialComplex.space_restrict_subset hPconv hx).2)
      fun x hx => ?_
    have hxK : x ∈ K'.space := hK'space ▸ hPV hx
    obtain ⟨t, ⟨ht, hxt⟩, -⟩ := SimplicialComplex.existsUnique_mem_intrinsicInterior hxK
    have htP : convexHull ℝ (t : Set E) ⊆ P := hsub t ht none ⟨x, hxt, hx⟩
    exact SimplicialComplex.mem_space_iff.2 ⟨t,
      SimplicialComplex.mem_restrict_faces.2 ⟨ht, (subset_convexHull ℝ _).trans htP⟩,
      intrinsicInterior_subset hxt⟩
  · obtain ⟨hsK, hsP⟩ := SimplicialComplex.mem_restrict_faces.1 hs
    have hconvP : convexHull ℝ (s : Set E) ⊆ P := hPconv.convexHull_subset_iff.2 hsP
    obtain ⟨y, hy⟩ := (Finset.coe_nonempty.2 (K'.nonempty_of_mem_faces hsK)).convexHull
      (𝕜 := ℝ) |>.intrinsicInterior (convex_convexHull ℝ _)
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hcov i (hconvP (intrinsicInterior_subset hy)))
    have hsk : convexHull ℝ (s : Set E) ⊆ C i k := hsub s hsK (some ⟨i, k⟩) ⟨y, hy, hk⟩
    exact ⟨A i k, (heq i k).mono fun z hz => (show z ∈ P ∩ C i k from ⟨hconvP hz, hsk hz⟩)⟩

end TopComb.RegNbhd
