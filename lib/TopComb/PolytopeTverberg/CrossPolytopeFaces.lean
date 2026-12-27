module

public import TopComb.PolytopeTverberg.VertexFaces
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Cross-polytopes and their faces

A polytope `P` with the vertices `u (k, ε)`, `k < m`, `ε ∈ {true, false}`, is a *cross-polytope* of
dimension `m` (`IsCrossPolytope P u`) if its proper faces are the convex hulls of the sets of
vertices that contain no antipodal pair `u (k, true)`, `u (k, false)`.

* `isCrossPolytope_convexHull`: for linearly independent vectors `b₁, …, b_m`, `m ≥ 1`, the convex
  hull of the points `c ± b_k` is a cross-polytope. For the standard basis of `ℝ^m` and `c = 0` it
  is the unit ball of the norm `∑ |x_k|`. The dimension is `m`
  (`affineDim_convexHull_crossVertices`).

The convex hull of a set `S` of points `c ± b_k` without an antipodal pair is the set of maximizers
of a linear functional: its value is `1` at `b_k` if `c + b_k ∈ S`, it is `-1` at `b_k` if
`c - b_k ∈ S`, and it is `0` at the other vectors `b_k`. A face with an antipodal pair contains the
center `c`, and so it contains all vertices.
-/

@[expose] public section

open Set

namespace TopComb.PolytopeTverberg

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}

/-- The set `S` contains no pair `(k, true)`, `(k, false)`. -/
def AntipodalFree (S : Set (Fin m × Bool)) : Prop :=
  ∀ k, (k, true) ∈ S → (k, false) ∉ S

/-- The polytope `P` is a cross-polytope of dimension `m` with the vertices `u (k, ε)`, where
`u (k, true)` and `u (k, false)` are antipodal: the convex hull of a set of vertices is a proper
face if and only if the set contains no antipodal pair. -/
structure IsCrossPolytope (P : Set E) (u : Fin m × Bool → E) : Prop where
  isPolytope : Convex.IsPolytope P
  injective : Function.Injective u
  range_eq : range u = P.extremePoints ℝ
  isFace_iff : ∀ S : Set (Fin m × Bool),
    Convex.IsFace P (convexHull ℝ (u '' S)) ∧ convexHull ℝ (u '' S) ≠ P ↔ AntipodalFree S

/-- The points `c + b k` and `c - b k`. -/
def crossVertices (c : E) (b : Fin m → E) (q : Fin m × Bool) : E :=
  if q.2 then c + b q.1 else c - b q.1

variable [FiniteDimensional ℝ E]

/-- A linear functional that is maximal exactly at the points of a set without antipodal pairs. -/
theorem exists_functional_crossVertices {b : Fin m → E} (hb : LinearIndependent ℝ b) (c : E)
    {S : Set (Fin m × Bool)} (hS : AntipodalFree S) : ∃ ℓ : StrongDual ℝ E, ∀ q,
      ℓ (crossVertices c b q) ≤ ℓ c + 1 ∧ (ℓ (crossVertices c b q) = ℓ c + 1 ↔ q ∈ S) := by
  classical
  obtain ⟨ℓ, hℓ⟩ := ((Module.Basis.span hb).constr ℝ fun k => if (k, true) ∈ S then (1 : ℝ) else
    if (k, false) ∈ S then -1 else 0).exists_extend
  have hval : ∀ k, ℓ (b k) = if (k, true) ∈ S then (1 : ℝ) else
      if (k, false) ∈ S then -1 else 0 := fun k => by
    have h := LinearMap.congr_fun hℓ (Module.Basis.span hb k)
    rw [Module.Basis.constr_basis] at h
    rw [← h, LinearMap.comp_apply, Submodule.subtype_apply, Module.Basis.span_apply]
  refine ⟨ℓ.toContinuousLinearMap, fun q => ?_⟩
  obtain ⟨k, ε⟩ := q
  have h1 := hS k
  have h2 := hval k
  cases ε <;> simp only [crossVertices, LinearMap.coe_toContinuousLinearMap', ↓reduceIte,
    Bool.false_eq_true, map_add, map_sub, h2] <;> split_ifs with h h' <;> simp_all <;>
    first | (norm_num; done) | exact ⟨by linarith, fun h => by linarith⟩

/-- **Cross-polytopes.** For linearly independent vectors `b₁, …, b_m`, `m ≥ 1`, the convex hull of
the points `c ± b_k` is a cross-polytope. -/
theorem isCrossPolytope_convexHull (hm : 1 ≤ m) {b : Fin m → E} (hb : LinearIndependent ℝ b)
    (c : E) : IsCrossPolytope (convexHull ℝ (range (crossVertices c b))) (crossVertices c b) := by
  set u := crossVertices c b
  set P := convexHull ℝ (range u)
  have hP : Convex.IsPolytope P := ⟨(finite_range u).toFinset, by rw [Finite.coe_toFinset]⟩
  have hface : ∀ S, AntipodalFree S → Convex.IsFace P (convexHull ℝ (u '' S)) := by
    intro S hS
    rcases S.eq_empty_or_nonempty with rfl | hne
    · rw [image_empty, convexHull_empty]
      exact Convex.isFace_empty _
    obtain ⟨ℓ, hℓ⟩ := exists_functional_crossVertices hb c hS
    exact isFace_convexHull_image hne ℓ (fun q => (hℓ q).1) fun q => (hℓ q).2
  have hfree : ∀ q : Fin m × Bool, AntipodalFree {q} := by
    rintro ⟨k, ε⟩ j h1 h2
    simp only [mem_singleton_iff, Prod.mk.injEq] at h1 h2
    exact Bool.noConfusion (h1.2.trans h2.2.symm)
  have hinj : Function.Injective u := by
    intro q q' h
    obtain ⟨ℓ, hℓ⟩ := exists_functional_crossVertices hb c (hfree q)
    exact ((hℓ q').2.mp ((congrArg ℓ h).symm.trans ((hℓ q).2.mpr rfl))).symm
  have hrange : range u = P.extremePoints ℝ := by
    refine Subset.antisymm ?_ extremePoints_convexHull_subset
    rintro _ ⟨q, rfl⟩
    rw [← Polytopes.isFace_singleton_iff hP, ← convexHull_singleton (𝕜 := ℝ), ← image_singleton]
    exact hface _ (hfree q)
  refine ⟨hP, hinj, hrange, fun S => ⟨fun h k h1 h2 => h.2 ?_, fun hS => ⟨hface S hS, fun h => ?_⟩⟩⟩
  · -- A face with an antipodal pair contains the center, so it contains all vertices.
    have hmid : ∀ j, c ∈ openSegment ℝ (u (j, true)) (u (j, false)) := fun j =>
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
        simp only [u, crossVertices, ↓reduceIte, Bool.false_eq_true]
        module⟩
    have hc : c ∈ convexHull ℝ (u '' S) :=
      (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (mem_image_of_mem u h1))
        (subset_convexHull ℝ _ (mem_image_of_mem u h2)) (openSegment_subset_segment ℝ _ _ (hmid k))
    have hu : ∀ q, u q ∈ P := fun q => subset_convexHull ℝ _ ⟨q, rfl⟩
    refine Subset.antisymm h.1.subset (convexHull_min ?_ (convex_convexHull ℝ _))
    rintro _ ⟨⟨j, ε⟩, rfl⟩
    cases ε
    · exact h.1.isExtreme.right_mem_of_mem_openSegment (hu _) (hu _) hc (hmid j)
    · exact h.1.isExtreme.left_mem_of_mem_openSegment (hu _) (hu _) hc (hmid j)
  · -- One of two antipodal vertices is not in the set.
    have hall : ∀ q, q ∈ S := fun q => by
      have hq : u q ∈ P.extremePoints ℝ := hrange ▸ mem_range_self q
      have := mem_of_mem_convexHull hq hP.convex
        ((image_subset_range u S).trans (subset_convexHull ℝ _)) (h ▸ hq.1)
      exact (hinj.mem_set_image).mp this
    exact hS ⟨0, hm⟩ (hall _) (hall _)

omit [FiniteDimensional ℝ E] in
/-- For linearly independent vectors `b₁, …, b_m` the convex hull of the points `c ± b_k` has
dimension `m`. -/
theorem affineDim_convexHull_crossVertices {b : Fin m → E} (hb : LinearIndependent ℝ b) (c : E) :
    Convex.affineDim (convexHull ℝ (range (crossVertices c b))) = m := by
  have h : vectorSpan ℝ (range (crossVertices c b)) = Submodule.span ℝ (range b) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · have hu : ∀ q, crossVertices c b q - c ∈ Submodule.span ℝ (range b) := fun q => by
        have hq : b q.1 ∈ Submodule.span ℝ (range b) := Submodule.subset_span ⟨q.1, rfl⟩
        unfold crossVertices
        split_ifs
        · simpa using hq
        · simpa using hq
      rintro _ ⟨_, ⟨q, rfl⟩, _, ⟨q', rfl⟩, rfl⟩
      simpa using Submodule.sub_mem _ (hu q) (hu q')
    · rintro _ ⟨k, rfl⟩
      have hk := vsub_mem_vectorSpan ℝ (mem_range_self (f := crossVertices c b) (k, true))
        (mem_range_self (k, false))
      have he : b k =
          (1 / 2 : ℝ) • (crossVertices c b (k, true) -ᵥ crossVertices c b (k, false)) := by
        simp only [crossVertices, ↓reduceIte, Bool.false_eq_true, vsub_eq_sub]
        module
      rw [he]
      exact Submodule.smul_mem _ _ hk
  rw [Convex.affineDim, ← direction_affineSpan, affineSpan_convexHull, direction_affineSpan, h,
    finrank_span_eq_card hb, Fintype.card_fin]

end TopComb.PolytopeTverberg
