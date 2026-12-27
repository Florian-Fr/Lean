module

public import Mathlib.Analysis.Normed.Module.DoubleDual
public import TopComb.Convex.PolyhedralFans
public import TopComb.Polytopes.AffineSections
public import TopComb.Polytopes.InteriorPoints
public import TopComb.Polytopes.NormalFans
public import TopComb.Polytopes.PolarDuality

/-!
# Face fans of polytopes

Let `P` be a polytope with `0` in its relative interior. The cones over the proper faces of `P` form
the *face fan* of `P`. The empty face belongs to them and gives the cone `{0}`.

* `TopComb.Polytopes.faceFan`: the face fan is a fan; it is pointed
  (`TopComb.Polytopes.isPointed_faceFan`).
* `TopComb.Polytopes.support_faceFan`: **the union of the face fan is the linear hull of `P`**, so
  the fan is complete if `0` is an interior point (`TopComb.Polytopes.isComplete_faceFan`).
* `TopComb.Polytopes.faceFanOrderIso`: the cones of the face fan, ordered by inclusion, correspond
  to the proper faces.
* `TopComb.Polytopes.faceFan_inter`: the face fan of the section of `P` with a linear subspace `V`
  is the restriction of the face fan to `V`.
* `TopComb.Polytopes.normalFan_eq_faceFan`, `TopComb.Polytopes.faceFan_eq_comap_normalFan`: **the
  normal fan of `P` is the face fan of the polar polytope, and the face fan of `P` is the normal fan
  of the polar polytope**, if `0` is an interior point of `P`.
* `TopComb.PolyhedralFan.IsPolytopal`: fans that are face fans, and
  `TopComb.PolyhedralFan.IsPolytopal.exists_height`: a polytopal fan carries a strictly convex
  function that is linear on its cones. This is used to show that a fan is not polytopal.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Graduate Texts in Mathematics 152, Springer, 1995,
  Sections 7.1 and 7.2, Exercise 7.1.
-/

@[expose] public section

open Set Module Convex

namespace TopComb.Polytopes

section Hull

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {F : Set E} {x : E}

/-- The cone over a convex set `F` consists of `0` and of the positive multiples of the points
of `F`. -/
theorem mem_hull_iff_of_convex (hF : Convex ℝ F) :
    x ∈ PointedCone.hull ℝ F ↔ x = 0 ∨ ∃ t : ℝ, 0 < t ∧ ∃ y ∈ F, x = t • y := by
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact .inr ⟨1, one_pos, x, hx, (one_smul ℝ x).symm⟩
    | zero => exact .inl rfl
    | add x y _ _ hx hy =>
      rcases hx with rfl | ⟨t, ht, a, ha, rfl⟩
      · simpa using hy
      rcases hy with rfl | ⟨s, hs, b, hb, rfl⟩
      · exact .inr ⟨t, ht, a, ha, add_zero _⟩
      · refine .inr ⟨t + s, add_pos ht hs, (t / (t + s)) • a + (s / (t + s)) • b,
          hF ha hb (by positivity) (by positivity) (by field_simp), ?_⟩
        rw [smul_add, smul_smul, smul_smul]
        congr 2 <;> field_simp
    | smul r x _ hx =>
      rcases hx with rfl | ⟨t, ht, a, ha, rfl⟩
      · exact .inl (smul_zero r)
      · rcases r.2.eq_or_lt with h | h
        · refine .inl ?_
          change (r : ℝ) • t • a = 0
          rw [← h, zero_smul]
        · exact .inr ⟨r * t, mul_pos h ht, a, ha, (mul_smul _ _ _).symm⟩
  · rintro (rfl | ⟨t, ht, y, hy, rfl⟩)
    · exact zero_mem _
    · exact PointedCone.smul_mem _ ht.le (PointedCone.subset_hull hy)

theorem hull_convexHull (S : Set E) :
    PointedCone.hull ℝ (convexHull ℝ S) = PointedCone.hull ℝ S :=
  le_antisymm (Submodule.span_le.2 (convexHull_min PointedCone.subset_hull
    (PointedCone.convex _))) (Submodule.span_mono (subset_convexHull ℝ S))

/-- The cone over a polytope is finitely generated. -/
theorem fg_hull_of_isPolytope (hF : IsPolytope F) : (PointedCone.hull ℝ F).FG := by
  obtain ⟨S, rfl⟩ := hF
  rw [hull_convexHull]
  exact ⟨S, rfl⟩

end Hull

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P F G : Set E} {x : E}

/-- A positive multiple of a point in the relative interior of a convex set `F` is an inner point of
the cone over `F`. -/
theorem isInnerPoint_hull (hF : Convex ℝ F) (hx : x ∈ intrinsicInterior ℝ F) {t : ℝ} (ht : 0 < t) :
    IsInnerPoint (PointedCone.hull ℝ F) (t • x) := by
  have hxF := intrinsicInterior_subset hx
  refine ⟨PointedCone.smul_mem _ ht.le (PointedCone.subset_hull hxF), fun y hy => ?_⟩
  rcases (mem_hull_iff_of_convex hF).1 hy with rfl | ⟨s, hs, z, hz, rfl⟩
  · exact ⟨1, one_pos, by
      simpa using PointedCone.smul_mem _ ht.le (PointedCone.subset_hull hxF)⟩
  have hv : x - z ∈ (affineSpan ℝ F).direction := by
    rw [direction_affineSpan]
    exact vsub_mem_vectorSpan ℝ hxF hz
  obtain ⟨ε, hε, hε0⟩ := (((TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hx
    hv).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi 0))).exists
  have hε' : 0 < ε := hε0
  refine ⟨t * ε / ((1 + ε) * s), by positivity, ?_⟩
  have h : t • x - (t * ε / ((1 + ε) * s)) • s • z = (t / (1 + ε)) • (x + ε • (x - z)) := by
    match_scalars <;> field_simp
  rw [h]
  exact PointedCone.smul_mem _ (by positivity) (PointedCone.subset_hull hε)

/-- If `0` lies in the relative interior of `P`, then every proper face of `P` is the set of all
points of `P` with `φ x = 1` for a functional `φ` that is at most `1` on `P`. -/
theorem exists_functional_eq_one (h0 : 0 ∈ intrinsicInterior ℝ P) (hF : IsFace P F)
    (hFP : F ≠ P) :
    ∃ φ : StrongDual ℝ E, (∀ x ∈ P, φ x ≤ 1) ∧ F = {x ∈ P | φ x = 1} := by
  rcases F.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, fun _ _ => zero_le_one, by simp⟩
  obtain ⟨c, rfl⟩ := exists_toExposed_eq hF hne
  obtain ⟨z, hz⟩ := hne
  have h0P := intrinsicInterior_subset h0
  have hm : 0 < c z := by
    refine (by simpa using hz.2 0 h0P : 0 ≤ c z).lt_of_ne fun h => hFP ?_
    have h1 : ∀ y ∈ P, c y = 0 := fun y hy => by
      have h2 := TauCeti.eq_zero_of_nonneg_of_mem_intrinsicInterior
        (g := -c.toLinearMap.toAffineMap)
        (fun w hw => by simpa [← h] using hz.2 w hw) h0 (by simp) hy
      simpa using h2
    exact Subset.antisymm (fun _ hx => hx.1) fun x hx =>
      ⟨hx, fun y hy => (by rw [h1 x hx, h1 y hy])⟩
  refine ⟨(c z)⁻¹ • c, fun x hx => ?_, ?_⟩
  · change (c z)⁻¹ * c x ≤ 1
    rw [inv_mul_le_one₀ hm]
    exact hz.2 x hx
  · ext x
    refine and_congr_right fun hx => ?_
    change _ ↔ (c z)⁻¹ * c x = 1
    rw [inv_mul_eq_one₀ hm.ne']
    exact ⟨fun h => le_antisymm (h z hz.1) (hz.2 x hx), fun h y hy => (hz.2 y hy).trans h.le⟩

section Functionals

variable {φ ψ : StrongDual ℝ E}

theorem convex_setOf_apply_eq_one (hP : Convex ℝ P) (φ : StrongDual ℝ E) :
    Convex ℝ {x ∈ P | φ x = 1} :=
  hP.inter ((convex_singleton (1 : ℝ)).linear_preimage φ.toLinearMap)

/-- On the cone over the face `φ = 1` the functional `φ` is the largest one among the functionals
that are at most `1` on `P`. -/
theorem apply_le_of_mem_hull (hP : Convex ℝ P) (hψ : ∀ x ∈ P, ψ x ≤ 1)
    (hx : x ∈ PointedCone.hull ℝ {x ∈ P | φ x = 1}) : ψ x ≤ φ x := by
  rcases (mem_hull_iff_of_convex (convex_setOf_apply_eq_one hP φ)).1 hx with
    rfl | ⟨t, ht, y, ⟨hy, h1⟩, rfl⟩
  · simp
  · rw [map_smul, map_smul, h1]
    exact mul_le_mul_of_nonneg_left (hψ y hy) ht.le

/-- A point of the cone over the face `φ = 1` lies in the cone over the face `ψ = 1` if and only if
the two functionals agree at the point. -/
theorem mem_hull_iff_apply_eq (hP : Convex ℝ P) (hφ : ∀ x ∈ P, φ x ≤ 1) (hψ : ∀ x ∈ P, ψ x ≤ 1)
    (hx : x ∈ PointedCone.hull ℝ {x ∈ P | φ x = 1}) :
    x ∈ PointedCone.hull ℝ {x ∈ P | ψ x = 1} ↔ ψ x = φ x := by
  refine ⟨fun h => le_antisymm (apply_le_of_mem_hull hP hψ hx) (apply_le_of_mem_hull hP hφ h),
    fun h => ?_⟩
  rcases (mem_hull_iff_of_convex (convex_setOf_apply_eq_one hP φ)).1 hx with
    rfl | ⟨t, ht, y, ⟨hy, h1⟩, rfl⟩
  · exact zero_mem _
  · rw [map_smul, map_smul, h1, smul_right_inj ht.ne'] at h
    exact PointedCone.smul_mem _ ht.le (PointedCone.subset_hull ⟨hy, h⟩)

/-- Two cones over proper faces meet in a common face. -/
theorem hull_inf_isFaceOf (hP : Convex ℝ P) (hφ : ∀ x ∈ P, φ x ≤ 1) (hψ : ∀ x ∈ P, ψ x ≤ 1) :
    (PointedCone.hull ℝ {x ∈ P | φ x = 1} ⊓ PointedCone.hull ℝ {x ∈ P | ψ x = 1}).IsFaceOf
      (PointedCone.hull ℝ {x ∈ P | φ x = 1}) := by
  refine .of_mem_of_add_mem_left inf_le_left fun {a b} ha hb hab => ⟨ha, ?_⟩
  refine (mem_hull_iff_apply_eq hP hφ hψ ha).2 ?_
  have h := (mem_hull_iff_apply_eq hP hφ hψ hab.1).1 hab.2
  rw [map_add, map_add] at h
  linarith [apply_le_of_mem_hull hP hψ ha, apply_le_of_mem_hull hP hψ hb]

/-- The part of the cone over the face `φ = 1` in `P`: a multiple `α • v`, `0 ≤ α`, of a point `v`
of the cone lies in `P` if and only if `α * φ v ≤ 1`. -/
theorem smul_mem_iff_of_mem_hull (hP : Convex ℝ P) (h0 : 0 ∈ P) (hφ : ∀ x ∈ P, φ x ≤ 1)
    (hx : x ∈ PointedCone.hull ℝ {x ∈ P | φ x = 1}) {α : ℝ} (hα : 0 ≤ α) :
    α • x ∈ P ↔ α * φ x ≤ 1 := by
  refine ⟨fun h => by simpa using hφ _ h, fun h => ?_⟩
  rcases (mem_hull_iff_of_convex (convex_setOf_apply_eq_one hP φ)).1 hx with
    rfl | ⟨t, ht, y, ⟨hy, h1⟩, rfl⟩
  · simpa using h0
  · rw [map_smul, h1, smul_eq_mul, mul_one] at h
    rw [smul_smul]
    simpa using hP h0 hy (sub_nonneg.2 h) (mul_nonneg hα ht.le) (by ring)

end Functionals

/-! ### The face fan -/

variable [FiniteDimensional ℝ E]

/-- **The face fan** of a polytope `P` with `0` in its relative interior: the cones over the proper
faces of `P` (G. M. Ziegler, *Lectures on Polytopes*, Example 7.2). -/
def faceFan (hP : IsPolytope P) (h0 : 0 ∈ intrinsicInterior ℝ P) : PolyhedralFan E :=
  .ofInnerPoints {C | ∃ F, IsFace P F ∧ F ≠ P ∧ PointedCone.hull ℝ F = C}
    ((hP.finite_faces.image (PointedCone.hull ℝ)).subset (by
      rintro _ ⟨F, hF, -, rfl⟩
      exact ⟨F, hF, rfl⟩))
    (by rintro _ ⟨F, hF, -, rfl⟩; exact fg_hull_of_isPolytope (hP.of_isFace hF))
    (by
      rintro _ ⟨F, hF, hFP, rfl⟩ _ ⟨G, hG, hGP, rfl⟩
      obtain ⟨φ, hφ, rfl⟩ := exists_functional_eq_one h0 hF hFP
      obtain ⟨ψ, hψ, rfl⟩ := exists_functional_eq_one h0 hG hGP
      exact hull_inf_isFaceOf hP.convex hφ hψ)
    (by
      rintro _ ⟨F, hF, hFP, rfl⟩ x hx
      rcases (mem_hull_iff_of_convex (hP.of_isFace hF).convex).1 hx with rfl | ⟨t, ht, y, hy, rfl⟩
      · refine ⟨_, ⟨∅, isFace_empty P, ?_, rfl⟩, ?_⟩
        · exact (nonempty_iff_ne_empty.1 ⟨0, intrinsicInterior_subset h0⟩).symm
        · rw [PointedCone.hull, Submodule.span_empty]
          exact isInnerPoint_bot
      · have hyP := hF.subset hy
        have hK := isFace_minimalFace hP hyP
        refine ⟨_, ⟨_, hK, fun h => hFP ?_, rfl⟩,
          isInnerPoint_hull (hP.of_isFace hK).convex (mem_intrinsicInterior_minimalFace hP hyP) ht⟩
        exact Subset.antisymm hF.subset (h ▸ minimalFace_subset hF hy))

variable {hP : IsPolytope P} {h0 : 0 ∈ intrinsicInterior ℝ P}

theorem mem_cones_faceFan {C : PointedCone ℝ E} :
    C ∈ (faceFan hP h0).cones ↔ ∃ F, IsFace P F ∧ F ≠ P ∧ PointedCone.hull ℝ F = C := Iff.rfl

/-- The cones of the face fan in terms of functionals. -/
theorem mem_cones_faceFan_iff_functional {C : PointedCone ℝ E} :
    C ∈ (faceFan hP h0).cones ↔ ∃ φ : StrongDual ℝ E, (∀ x ∈ P, φ x ≤ 1) ∧
      PointedCone.hull ℝ {x ∈ P | φ x = 1} = C := by
  constructor
  · rintro ⟨F, hF, hFP, rfl⟩
    obtain ⟨φ, hφ, rfl⟩ := exists_functional_eq_one h0 hF hFP
    exact ⟨φ, hφ, rfl⟩
  · rintro ⟨φ, hφ, rfl⟩
    refine ⟨{x ∈ P | φ x = 1}, ?_, fun h => ?_, rfl⟩
    · rintro ⟨z, hz, h1⟩
      refine ⟨φ, ?_⟩
      ext x
      exact and_congr_right fun hx => ⟨fun h y hy => (hφ y hy).trans h.ge,
        fun h => le_antisymm (hφ x hx) (h1 ▸ h z hz)⟩
    · have h1 : (0 : E) ∈ {x ∈ P | φ x = 1} := h.symm ▸ intrinsicInterior_subset h0
      simpa using h1.2

/-- **The face fan is pointed.** -/
theorem isPointed_faceFan : (faceFan hP h0).IsPointed :=
  ⟨∅, isFace_empty P, (nonempty_iff_ne_empty.1 ⟨0, intrinsicInterior_subset h0⟩).symm,
    Submodule.span_empty⟩

/-- Every nonzero point of the linear hull of `P` is a positive multiple of a point of a proper
face. -/
theorem exists_isFace_smul_mem (hP : IsPolytope P) (h0 : 0 ∈ intrinsicInterior ℝ P)
    (hx : x ∈ Submodule.span ℝ P) (hx0 : x ≠ 0) :
    ∃ F, IsFace P F ∧ F ≠ P ∧ ∃ t : ℝ, 0 < t ∧ ∃ y ∈ F, x = t • y := by
  have h0P := intrinsicInterior_subset h0
  have hx' : x ∈ (affineSpan ℝ P).direction := by
    rw [direction_affineSpan, vectorSpan_eq_span_vsub_set_right ℝ h0P]
    simpa using hx
  obtain ⟨δ, hδ, hδ0⟩ := (((TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior h0
    hx').filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi 0))).exists
  replace hδ : δ • x ∈ P := by simpa using hδ
  have hcont : Continuous fun r : ℝ => r • x := by fun_prop
  have hcpt : IsCompact ((fun r : ℝ => r • x) ⁻¹' P) :=
    (isClosedEmbedding_smul_left hx0).isCompact_preimage hP.isCompact
  obtain ⟨r, hr, hmax⟩ := hcpt.exists_isMaxOn ⟨δ, hδ⟩ continuous_id.continuousOn
  have hr0 : 0 < r := lt_of_lt_of_le hδ0 (hmax hδ)
  refine ⟨_, isFace_minimalFace hP hr, fun h => ?_, r⁻¹, inv_pos.2 hr0, _, mem_minimalFace P _,
    (inv_smul_smul₀ hr0.ne' x).symm⟩
  have h1 := mem_intrinsicInterior_minimalFace hP hr
  rw [h] at h1
  obtain ⟨ε, hε, hε0⟩ := (((TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior h1
    hx').filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi 0))).exists
  have h2 : r + ε ≤ r := hmax (show (r + ε) • x ∈ P by simpa [add_smul] using hε)
  have h3 : 0 < ε := hε0
  linarith

/-- **The union of the face fan is the linear hull of the polytope.** -/
theorem support_faceFan : (faceFan hP h0).support = Submodule.span ℝ P := by
  ext x
  rw [PolyhedralFan.mem_support]
  constructor
  · rintro ⟨_, ⟨F, hF, -, rfl⟩, hx⟩
    exact Submodule.span_mono hF.subset (PointedCone.hull_le_span ℝ F hx)
  · intro hx
    rcases eq_or_ne x 0 with rfl | hx0
    · exact ⟨⊥, isPointed_faceFan, zero_mem _⟩
    · obtain ⟨F, hF, hFP, t, ht, y, hy, rfl⟩ := exists_isFace_smul_mem hP h0 hx hx0
      exact ⟨_, ⟨F, hF, hFP, rfl⟩, PointedCone.smul_mem _ ht.le (PointedCone.subset_hull hy)⟩

/-- **The face fan is complete** if `0` is an interior point of `P`, that is, if `P` has the
dimension of the space. -/
theorem isComplete_faceFan_iff : (faceFan hP h0).IsComplete ↔ (0 : E) ∈ interior P := by
  have h0P := intrinsicInterior_subset h0
  rw [PolyhedralFan.IsComplete, support_faceFan]
  constructor
  · intro h
    rw [← intrinsicInterior_eq_interior]
    · exact h0
    · rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ E E ⟨0, h0P⟩,
        vectorSpan_eq_span_vsub_set_right ℝ h0P, eq_top_iff]
      intro x _
      simpa using eq_univ_iff_forall.1 h x
  · intro h
    have h2 : affineSpan ℝ P = ⊤ := hP.convex.interior_nonempty_iff_affineSpan_eq_top.1 ⟨0, h⟩
    refine eq_univ_iff_forall.2 fun x => affineSpan_subset_span (k := ℝ) ?_
    rw [h2]
    trivial

omit [FiniteDimensional ℝ E] in
/-- The order on the cones is the order on the proper faces. -/
theorem hull_le_hull_iff (hP : Convex ℝ P) (h0 : 0 ∈ intrinsicInterior ℝ P) (hF : IsFace P F)
    (hFP : F ≠ P) (hG : IsFace P G) (hGP : G ≠ P) :
    PointedCone.hull ℝ F ≤ PointedCone.hull ℝ G ↔ F ⊆ G := by
  refine ⟨fun h x hx => ?_, fun h => Submodule.span_mono h⟩
  have h1 := h (PointedCone.subset_hull hx)
  have h2 : x ∈ PointedCone.hull ℝ F := PointedCone.subset_hull hx
  obtain ⟨φ, hφ, rfl⟩ := exists_functional_eq_one h0 hG hGP
  obtain ⟨ψ, hψ, rfl⟩ := exists_functional_eq_one h0 hF hFP
  exact ⟨hx.1, ((mem_hull_iff_apply_eq hP hψ hφ h2).1 h1).trans hx.2⟩

/-- **The cones of the face fan correspond to the proper faces.** -/
noncomputable def faceFanOrderIso (hP : IsPolytope P) (h0 : 0 ∈ intrinsicInterior ℝ P) :
    {F : FaceLattice P // F ≠ ⊤} ≃o (faceFan hP h0).cones :=
  RelIso.ofSurjective
    (OrderEmbedding.ofMapLEIff (β := (faceFan hP h0).cones)
      (fun F => ⟨PointedCone.hull ℝ F.1.1, F.1.1, F.1.2, fun h => F.2 (Subtype.ext h), rfl⟩)
      fun F G => hull_le_hull_iff hP.convex h0 F.1.2 (fun h => F.2 (Subtype.ext h)) G.1.2
        fun h => G.2 (Subtype.ext h))
    (by
      rintro ⟨_, F, hF, hFP, rfl⟩
      exact ⟨⟨⟨F, hF⟩, fun h => hFP (congrArg Subtype.val h)⟩, rfl⟩)

@[simp] theorem coe_faceFanOrderIso (F : {F : FaceLattice P // F ≠ ⊤}) :
    ((faceFanOrderIso hP h0 F).1 : PointedCone ℝ E) = PointedCone.hull ℝ F.1.1 := rfl

/-- The section of `P` with a linear subspace has `0` in its relative interior. -/
theorem zero_mem_intrinsicInterior_inter (hP : Convex ℝ P) (h0 : 0 ∈ intrinsicInterior ℝ P)
    (V : Submodule ℝ E) : (0 : E) ∈ intrinsicInterior ℝ (P ∩ V) := by
  have h1 : (0 : E) ∈ intrinsicInterior ℝ (V : Set E) :=
    (mem_intrinsicInterior_iff_isInnerPoint (C := PointedCone.ofSubmodule V)).2
      (isInnerPoint_ofSubmodule V.zero_mem)
  rw [TauCeti.intrinsicInterior_inter hP V.convex ⟨0, h0, h1⟩]
  exact ⟨h0, h1⟩

/-- **Sections and face fans.** The face fan of the section of `P` with a linear subspace `V` is the
restriction of the face fan of `P` to `V` (G. M. Ziegler, *Lectures on Polytopes*, p. 197). -/
theorem faceFan_inter (hP : IsPolytope P) (h0 : 0 ∈ intrinsicInterior ℝ P) (V : Submodule ℝ E)
    (hPV : IsPolytope (P ∩ V)) (h0V : (0 : E) ∈ intrinsicInterior ℝ (P ∩ V)) :
    faceFan hPV h0V = faceFan hP h0 ⊓ .ofSubmodule V := by
  have h0P := intrinsicInterior_subset h0
  have key : ∀ F : Set E, Convex ℝ F → PointedCone.hull ℝ F ⊓ PointedCone.ofSubmodule V =
      PointedCone.hull ℝ (F ∩ V) := fun F hF => by
    ext x
    rw [mem_hull_iff_of_convex (hF.inter V.convex), Submodule.mem_inf, mem_hull_iff_of_convex hF]
    constructor
    · rintro ⟨rfl | ⟨t, ht, y, hy, rfl⟩, h⟩
      · exact .inl rfl
      · exact .inr ⟨t, ht, y, ⟨hy, (V.smul_mem_iff ht.ne').1 h⟩, rfl⟩
    · rintro (rfl | ⟨t, ht, y, hy, rfl⟩)
      · exact ⟨.inl rfl, V.zero_mem⟩
      · exact ⟨.inr ⟨t, ht, y, hy.1, rfl⟩, V.smul_mem t hy.2⟩
  ext C
  rw [PolyhedralFan.mem_cones_inf_ofSubmodule]
  constructor
  · rintro ⟨G, hG, hGP, rfl⟩
    rcases G.eq_empty_or_nonempty with rfl | hne
    · refine ⟨_, isPointed_faceFan, ?_⟩
      rw [bot_inf_eq, PointedCone.hull, Submodule.span_empty]
    · obtain ⟨F, hF, -, rfl⟩ := exists_isFace_inter_affineSubspace (A := V.toAffineSubspace) hP
        hG hne
      exact ⟨_, ⟨F, hF, fun h => hGP (by rw [h]; rfl), rfl⟩, key F (hP.of_isFace hF).convex⟩
  · rintro ⟨_, ⟨F, hF, hFP, rfl⟩, rfl⟩
    refine ⟨F ∩ V, isFace_inter_affineSubspace hF V.toAffineSubspace, fun h => ?_,
      (key F (hP.of_isFace hF).convex).symm⟩
    obtain ⟨φ, hφ, rfl⟩ := exists_functional_eq_one h0 hF hFP
    have h1 : (0 : E) ∈ {x ∈ P | φ x = 1} ∩ V := h.symm ▸ ⟨h0P, V.zero_mem⟩
    simpa using h1.1.2

/-! ### Polarity -/

omit [FiniteDimensional ℝ E] in
theorem exists_pos_smul_mem (h0 : 0 ∈ interior P) (x : E) : ∃ ε : ℝ, 0 < ε ∧ ε • x ∈ P := by
  have hcont : Continuous fun ε : ℝ => ε • x := by fun_prop
  have h1 : ∀ᶠ ε in nhds (0 : ℝ), ε • x ∈ P :=
    (hcont.tendsto' 0 0 (zero_smul ℝ x)).eventually (mem_interior_iff_mem_nhds.1 h0)
  obtain ⟨ε, hε, hε0⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi 0))).exists
  exact ⟨ε, hε0, hε⟩

omit [FiniteDimensional ℝ E] in
theorem eq_zero_of_forall_nonpos (h0 : 0 ∈ interior P) {c : StrongDual ℝ E}
    (hc : ∀ x ∈ P, c x ≤ 0) : c = 0 := by
  have h : ∀ x, c x ≤ 0 := fun x => by
    obtain ⟨ε, hε, h1⟩ := exists_pos_smul_mem h0 x
    have h2 := hc _ h1
    rw [map_smul, smul_eq_mul] at h2
    exact nonpos_of_mul_nonpos_right h2 hε
  ext x
  exact le_antisymm (h x) (by simpa using h (-x))

/-- **The normal fan of a polytope is the face fan of its polar** (G. M. Ziegler, *Lectures on
Polytopes*, Exercise 7.1). -/
theorem normalFan_eq_faceFan (hP : IsPolytope P) (h0 : 0 ∈ interior P)
    (hQ : IsPolytope (StrongDual.oneSidedPolar P))
    (h0Q : 0 ∈ intrinsicInterior ℝ (StrongDual.oneSidedPolar P)) :
    normalFan hP = faceFan hQ h0Q := by
  have h0P := interior_subset h0
  have key : ∀ F, IsFace P F → F.Nonempty →
      normalCone P F = PointedCone.hull ℝ (StrongDual.dualFace P F) := by
    rintro F hF ⟨z, hz⟩
    have hconv : Convex ℝ (StrongDual.dualFace P F) :=
      (hQ.of_isFace (StrongDual.isFace_dualFace hP h0 hF.subset)).convex
    ext c
    rw [mem_hull_iff_of_convex hconv]
    constructor
    · intro hc
      have h1 : 0 ≤ c z := by simpa using hc z hz 0 h0P
      rcases h1.eq_or_lt with h2 | h2
      · exact .inl (eq_zero_of_forall_nonpos h0 fun x hx => (hc z hz x hx).trans h2.ge)
      · refine .inr ⟨c z, h2, (c z)⁻¹ • c, StrongDual.mem_dualFace.2
          ⟨fun x hx => ?_, fun x hx => ?_⟩, (smul_inv_smul₀ h2.ne' c).symm⟩
        · change (c z)⁻¹ * c x ≤ 1
          rw [inv_mul_le_one₀ h2]
          exact hc z hz x hx
        · change (c z)⁻¹ * c x = 1
          rw [inv_mul_eq_one₀ h2.ne']
          exact le_antisymm (hc x hx z (hF.subset hz)) (hc z hz x (hF.subset hx))
    · rintro (rfl | ⟨t, ht, d, hd, rfl⟩)
      · exact zero_mem _
      · refine PointedCone.smul_mem _ ht.le fun x hx y hy => ?_
        rw [StrongDual.mem_dualFace] at hd
        rw [hd.2 x hx]
        exact hd.1 y hy
  ext N
  constructor
  · rintro ⟨F, hF, hne, rfl⟩
    refine ⟨_, StrongDual.isFace_dualFace hP h0 hF.subset, fun h => ?_, (key F hF hne).symm⟩
    obtain ⟨z, hz⟩ := hne
    have h1 := (StrongDual.mem_dualFace.1 (h.symm ▸ StrongDual.zero_mem_oneSidedPolar P)).2 z hz
    simp at h1
  · rintro ⟨K, hK, hKP, rfl⟩
    let F := (StrongDual.dualFaceOrderIso hP h0).symm (OrderDual.toDual ⟨K, hK⟩)
    have h1 : StrongDual.dualFace P F.1 = K := by
      rw [← StrongDual.coe_dualFaceOrderIso hP h0, OrderIso.apply_symm_apply]
      rfl
    have hne : F.1.Nonempty := nonempty_iff_ne_empty.2 fun h => hKP (by
      rw [← h1, h, StrongDual.dualFace_empty])
    exact ⟨F.1, F.2, hne, by rw [key F.1 F.2 hne, h1]⟩

/-- **The face fan of a polytope is the normal fan of its polar** (G. M. Ziegler, *Lectures on
Polytopes*, Exercise 7.1). The space is identified with its double dual. -/
theorem faceFan_eq_comap_normalFan (hP : IsPolytope P) (h0 : 0 ∈ interior P)
    (h0' : 0 ∈ intrinsicInterior ℝ P) (hQ : IsPolytope (StrongDual.oneSidedPolar P)) :
    faceFan hP h0' =
      .comap (NormedSpace.inclusionInDoubleDual ℝ E).toLinearMap (normalFan hQ) := by
  have h0P := interior_subset h0
  have h0Q := StrongDual.zero_mem_interior_oneSidedPolar hP.isBounded
  have key : ∀ F, IsFace P F → (StrongDual.dualFace P F).Nonempty →
      (normalCone (StrongDual.oneSidedPolar P) (StrongDual.dualFace P F)).comap
        (NormedSpace.inclusionInDoubleDual ℝ E).toLinearMap = PointedCone.hull ℝ F := by
    rintro F hF ⟨f, hf⟩
    ext x
    rw [mem_hull_iff_of_convex (hP.of_isFace hF).convex]
    change (∀ f ∈ StrongDual.dualFace P F, ∀ g ∈ StrongDual.oneSidedPolar P, g x ≤ f x) ↔ _
    constructor
    · intro hx
      have h1 : 0 ≤ f x := by simpa using hx f hf 0 (StrongDual.zero_mem_oneSidedPolar P)
      rcases h1.eq_or_lt with h2 | h2
      · refine .inl ?_
        have h3 : NormedSpace.inclusionInDoubleDual ℝ E x = 0 :=
          eq_zero_of_forall_nonpos h0Q fun g hg => (hx f hf g hg).trans h2.ge
        exact SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun g =>
          congrArg (fun a : StrongDual ℝ (StrongDual ℝ E) => a g) h3
      · refine .inr ⟨f x, h2, (f x)⁻¹ • x, ?_, (smul_inv_smul₀ h2.ne' x).symm⟩
        rw [← StrongDual.setOf_dualFace_eq_one hP h0 hF]
        have h3 : ∀ g ∈ StrongDual.oneSidedPolar P, g ((f x)⁻¹ • x) ≤ 1 := fun g hg => by
          rw [map_smul, smul_eq_mul, inv_mul_le_one₀ h2]
          exact hx f hf g hg
        refine ⟨by rw [← StrongDual.setOf_forall_oneSidedPolar_le_one hP h0P]; exact h3,
          fun g hg => ?_⟩
        rw [map_smul, smul_eq_mul, inv_mul_eq_one₀ h2.ne']
        exact le_antisymm
          (hx g hg f (StrongDual.mem_oneSidedPolar.2 (StrongDual.mem_dualFace.1 hf).1))
          (hx f hf g (StrongDual.mem_oneSidedPolar.2 (StrongDual.mem_dualFace.1 hg).1))
    · rintro (rfl | ⟨t, ht, y, hy, rfl⟩) g hg k hk
      · simp
      · rw [map_smul, map_smul, (StrongDual.mem_dualFace.1 hg).2 y hy]
        exact mul_le_mul_of_nonneg_left (StrongDual.mem_oneSidedPolar.1 hk y (hF.subset hy))
          ht.le
  ext C
  constructor
  · rintro ⟨F, hF, hFP, rfl⟩
    obtain ⟨φ, hφ, h1⟩ := exists_functional_eq_one h0' hF hFP
    have hne : (StrongDual.dualFace P F).Nonempty :=
      ⟨φ, StrongDual.mem_dualFace.2 ⟨hφ, fun x hx => (h1 ▸ hx : x ∈ {x ∈ P | φ x = 1}).2⟩⟩
    exact ⟨_, ⟨_, StrongDual.isFace_dualFace hP h0 hF.subset, hne, rfl⟩, key F hF hne⟩
  · rintro ⟨_, ⟨K, hK, hne, rfl⟩, rfl⟩
    let F := (StrongDual.dualFaceOrderIso hP h0).symm (OrderDual.toDual ⟨K, hK⟩)
    have h1 : StrongDual.dualFace P F.1 = K := by
      rw [← StrongDual.coe_dualFaceOrderIso hP h0, OrderIso.apply_symm_apply]
      rfl
    refine ⟨F.1, F.2, fun h => ?_, by rw [← h1] at hne ⊢; exact (key F.1 F.2 hne).symm⟩
    obtain ⟨f, hf⟩ := hne
    rw [← h1, h] at hf
    simpa using (StrongDual.mem_dualFace.1 hf).2 0 h0P

/-! ### Fans that are no face fans -/

/-- A fan is **polytopal** if it is the face fan of a polytope with `0` in its relative interior. -/
def _root_.TopComb.PolyhedralFan.IsPolytopal (Φ : PolyhedralFan E) : Prop :=
  ∃ (P : Set E) (hP : IsPolytope P) (h0 : 0 ∈ intrinsicInterior ℝ P), Φ = faceFan hP h0

/-- **Strict convexity of polytopal fans.** For every polytopal fan there is a function `h` that
agrees with a linear functional `φ` on each cone `C` of the fan, and `φ x < h x` at all points `x`
of the union of the fan that do not lie in `C`. -/
theorem _root_.TopComb.PolyhedralFan.IsPolytopal.exists_height {Φ : PolyhedralFan E}
    (hΦ : Φ.IsPolytopal) : ∃ h : E → ℝ, ∀ C ∈ Φ.cones, ∃ φ : StrongDual ℝ E,
      (∀ x ∈ C, φ x = h x) ∧ ∀ x ∈ Φ.support, x ∉ C → φ x < h x := by
  classical
  obtain ⟨P, hP, h0, rfl⟩ := hΦ
  have hex : ∀ x : E, ∃ r : ℝ, ∀ φ : StrongDual ℝ E, (∀ y ∈ P, φ y ≤ 1) →
      x ∈ PointedCone.hull ℝ {y ∈ P | φ y = 1} → φ x = r := by
    intro x
    by_cases hx : ∃ φ : StrongDual ℝ E, (∀ y ∈ P, φ y ≤ 1) ∧
        x ∈ PointedCone.hull ℝ {y ∈ P | φ y = 1}
    · obtain ⟨φ, hφ, hx⟩ := hx
      exact ⟨φ x, fun ψ hψ h => ((mem_hull_iff_apply_eq hP.convex hψ hφ h).1 hx).symm⟩
    · exact ⟨0, fun φ hφ h => absurd ⟨φ, hφ, h⟩ hx⟩
  choose h hh using hex
  refine ⟨h, fun C hC => ?_⟩
  obtain ⟨φ, hφ, rfl⟩ := mem_cones_faceFan_iff_functional.1 hC
  refine ⟨φ, fun x hx => hh x φ hφ hx, fun x hx hxC => ?_⟩
  obtain ⟨D, hD, hxD⟩ := PolyhedralFan.mem_support.1 hx
  obtain ⟨ψ, hψ, rfl⟩ := mem_cones_faceFan_iff_functional.1 hD
  rw [← hh x ψ hψ hxD]
  exact (apply_le_of_mem_hull hP.convex hφ hxD).lt_of_ne fun h1 =>
    hxC ((mem_hull_iff_apply_eq hP.convex hψ hφ hxD).2 h1)

end TopComb.Polytopes
