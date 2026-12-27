module

public import Mathlib.RingTheory.Finiteness.Prod
public import TauCeti.Analysis.Convex.Intrinsic
public import TauCeti.Geometry.Convex.Cone.Face.Finite
public import TauCeti.Geometry.Convex.Cone.MinkowskiWeyl

/-!
# Relative interiors of cones

A point `x` of a cone `C` is an *inner point* of `C`, written `TopComb.IsInnerPoint C x`, if for
every `y ∈ C` some difference `x - ε • y` with `ε > 0` lies in `C`. This is an algebraic form of the
relative interior.

* `TopComb.mem_intrinsicInterior_iff_isInnerPoint`: in a finite-dimensional space the inner points
  of `C` are the points of the relative interior of `C`.
* `TopComb.exists_isInnerPoint`: a finitely generated cone has an inner point, for example the sum
  of its generators.
* `TopComb.exists_isFaceOf_isInnerPoint`: every point of a cone is an inner point of a face of the
  cone.
* `TopComb.IsInnerPoint.le_of_isFaceOf`: a face that contains an inner point is the whole cone.
* `TopComb.fg_of_forall_nonneg`, `TopComb.fg_comap`, `TopComb.fg_inf`: cones that are given by
  finitely many linear inequalities are finitely generated, and preimages under linear maps and
  intersections of finitely generated cones are finitely generated (theorem of Minkowski and Weyl).

## References

* G. M. Ziegler, *Lectures on Polytopes*, Graduate Texts in Mathematics 152, Springer, 1995,
  Sections 1.3 and 7.1.
-/

@[expose] public section

open Set Module
open scoped Pointwise

namespace TopComb

section Algebra

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  {C D K : PointedCone ℝ E} {x y : E}

/-- An **inner point** of a cone `C`: a point `x` of `C` such that for every `y ∈ C` some
`x - ε • y` with `ε > 0` lies in `C`. In finite dimension these are the points of the relative
interior, see `TopComb.mem_intrinsicInterior_iff_isInnerPoint`. -/
def IsInnerPoint (C : PointedCone ℝ E) (x : E) : Prop :=
  x ∈ C ∧ ∀ y ∈ C, ∃ ε : ℝ, 0 < ε ∧ x - ε • y ∈ C

theorem sub_smul_mem_of_le {ε δ : ℝ} (hx : x ∈ C) (hε : 0 < ε) (h : x - ε • y ∈ C) (hδ : 0 ≤ δ)
    (hδε : δ ≤ ε) : x - δ • y ∈ C := by
  have h1 : x - δ • y = (1 - δ / ε) • x + (δ / ε) • (x - ε • y) := by
    rw [smul_sub, smul_smul, div_mul_cancel₀ _ hε.ne']
    module
  rw [h1]
  exact add_mem (PointedCone.smul_mem _ (sub_nonneg.2 ((div_le_one hε).2 hδε)) hx)
    (PointedCone.smul_mem _ (div_nonneg hδ hε.le) h)

/-- A face that contains an inner point is the whole cone. -/
theorem IsInnerPoint.le_of_isFaceOf (h : IsInnerPoint C x) (hK : K.IsFaceOf C) (hx : x ∈ K) :
    C ≤ K := by
  intro y hy
  obtain ⟨ε, hε, h1⟩ := h.2 y hy
  have h2 : x - ε • y + ε • y ∈ K := by simpa using hx
  exact (K.smul_mem_iff hε).1
    (hK.mem_of_add_mem_right h1 (PointedCone.smul_mem _ hε.le hy) h2)

/-- If `C ∩ D` is a face of `C` and contains an inner point of `C`, then `C ⊆ D`. -/
theorem IsInnerPoint.le_of_inf_isFaceOf (h : IsInnerPoint C x) (hK : (C ⊓ D).IsFaceOf C)
    (hx : x ∈ D) : C ≤ D :=
  (h.le_of_isFaceOf hK ⟨h.1, hx⟩).trans inf_le_right

theorem IsInnerPoint.inf (hC : IsInnerPoint C x) (hD : IsInnerPoint D x) :
    IsInnerPoint (C ⊓ D) x := by
  refine ⟨⟨hC.1, hD.1⟩, fun y hy => ?_⟩
  obtain ⟨ε, hε, h1⟩ := hC.2 y hy.1
  obtain ⟨δ, hδ, h2⟩ := hD.2 y hy.2
  have hm := lt_min hε hδ
  exact ⟨min ε δ, hm, sub_smul_mem_of_le hC.1 hε h1 hm.le (min_le_left _ _),
    sub_smul_mem_of_le hD.1 hδ h2 hm.le (min_le_right _ _)⟩

theorem IsInnerPoint.comap {f : F →ₗ[ℝ] E} {z : F} (h : IsInnerPoint C (f z)) :
    IsInnerPoint (C.comap f) z := by
  refine ⟨h.1, fun y hy => ?_⟩
  obtain ⟨ε, hε, h1⟩ := h.2 _ hy
  exact ⟨ε, hε, by simpa using h1⟩

theorem IsInnerPoint.prod {D : PointedCone ℝ F} {z : E × F} (hC : IsInnerPoint C z.1)
    (hD : IsInnerPoint D z.2) : IsInnerPoint (C.prod D) z := by
  refine ⟨⟨hC.1, hD.1⟩, fun y hy => ?_⟩
  obtain ⟨ε, hε, h1⟩ := hC.2 y.1 hy.1
  obtain ⟨δ, hδ, h2⟩ := hD.2 y.2 hy.2
  have hm := lt_min hε hδ
  exact ⟨min ε δ, hm, sub_smul_mem_of_le hC.1 hε h1 hm.le (min_le_left _ _),
    sub_smul_mem_of_le hD.1 hδ h2 hm.le (min_le_right _ _)⟩

theorem isInnerPoint_ofSubmodule {S : Submodule ℝ E} (hx : x ∈ S) :
    IsInnerPoint (PointedCone.ofSubmodule S) x :=
  ⟨hx, fun y hy => ⟨1, one_pos, by simpa using S.sub_mem hx hy⟩⟩

theorem isInnerPoint_top (x : E) : IsInnerPoint (⊤ : PointedCone ℝ E) x :=
  ⟨trivial, fun _ _ => ⟨1, one_pos, trivial⟩⟩

theorem isInnerPoint_bot : IsInnerPoint (⊥ : PointedCone ℝ E) 0 :=
  ⟨zero_mem _, fun y hy => ⟨1, one_pos, by simp [(Submodule.mem_bot _).1 hy]⟩⟩

/-- For finitely many inequalities `ε * g i ≤ h i`, each of which has a solution `ε > 0`, there is a
common solution. -/
theorem exists_pos_forall_mul_le {ι : Type*} (s : Finset ι) {g h : ι → ℝ}
    (hs : ∀ i ∈ s, 0 < h i ∨ 0 ≤ h i ∧ g i ≤ 0) : ∃ ε : ℝ, 0 < ε ∧ ∀ i ∈ s, ε * g i ≤ h i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a s ha ih =>
    obtain ⟨ε, hε, h1⟩ := ih fun i hi => hs i (Finset.mem_insert_of_mem hi)
    have hle : ∀ δ : ℝ, 0 < δ → δ ≤ ε → ∀ i ∈ s, δ * g i ≤ h i := fun δ hδ hδε i hi => by
      rcases hs i (Finset.mem_insert_of_mem hi) with h2 | h2
      · rcases le_total (g i) 0 with h3 | h3
        · exact (mul_nonpos_of_nonneg_of_nonpos hδ.le h3).trans h2.le
        · exact (mul_le_mul_of_nonneg_right hδε h3).trans (h1 i hi)
      · exact (mul_nonpos_of_nonneg_of_nonpos hδ.le h2.2).trans h2.1
    rcases hs a (Finset.mem_insert_self a s) with h2 | h2
    · have h3 : 0 < |g a| + 1 := by positivity
      refine ⟨min ε (h a / (|g a| + 1)), lt_min hε (div_pos h2 h3), fun i hi => ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · calc _ ≤ min ε (h i / (|g i| + 1)) * (|g i| + 1) :=
              mul_le_mul_of_nonneg_left (by linarith [le_abs_self (g i)])
                (lt_min hε (div_pos h2 h3)).le
          _ ≤ h i / (|g i| + 1) * (|g i| + 1) :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) h3.le
          _ = h i := div_mul_cancel₀ _ h3.ne'
      · exact hle _ (lt_min hε (div_pos h2 h3)) (min_le_left _ _) i hi
    · refine ⟨ε, hε, fun i hi => ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact (mul_nonpos_of_nonneg_of_nonpos hε.le h2.2).trans h2.1
      · exact h1 i hi

/-- A combination of the generators with positive coefficients is an inner point. -/
theorem isInnerPoint_sum {ι : Type*} [Fintype ι] (v : ι → E) {c : ι → ℝ} (hc : ∀ i, 0 < c i) :
    IsInnerPoint (PointedCone.hull ℝ (range v)) (∑ i, c i • v i) := by
  have hmem : ∀ i, v i ∈ PointedCone.hull ℝ (range v) := fun i => PointedCone.subset_hull ⟨i, rfl⟩
  refine ⟨sum_mem fun i _ => PointedCone.smul_mem _ (hc i).le (hmem i), fun y hy => ?_⟩
  obtain ⟨g, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hy
  obtain ⟨ε, hε, h⟩ := exists_pos_forall_mul_le Finset.univ (g := fun i => (g i : ℝ))
    fun i _ => .inl (hc i)
  refine ⟨ε, hε, ?_⟩
  have h1 : ∑ i, c i • v i - ε • ∑ i, g i • v i = ∑ i, (c i - ε * g i) • v i := by
    rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sub_smul, mul_smul]
    rfl
  rw [h1]
  exact sum_mem fun i _ =>
    PointedCone.smul_mem _ (sub_nonneg.2 (h i (Finset.mem_univ i))) (hmem i)

/-- **A finitely generated cone has an inner point.** -/
theorem exists_isInnerPoint (hC : C.FG) : ∃ x, IsInnerPoint C x := by
  obtain ⟨s, rfl⟩ := hC
  have h := isInnerPoint_sum (fun a : s => (a : E)) (c := fun _ => 1) fun _ => one_pos
  rw [show range (fun a : s => (a : E)) = s from Subtype.range_coe] at h
  exact ⟨_, h⟩

/-- **Every point of a cone is an inner point of a face.** -/
theorem exists_isFaceOf_isInnerPoint (hx : x ∈ C) :
    ∃ K : PointedCone ℝ E, K.IsFaceOf C ∧ IsInnerPoint K x := by
  let K : PointedCone ℝ E :=
    { carrier := {y | y ∈ C ∧ ∃ ε : ℝ, 0 < ε ∧ x - ε • y ∈ C}
      zero_mem' := ⟨zero_mem _, 1, one_pos, by simpa using hx⟩
      add_mem' := by
        rintro y z ⟨hy, ε, hε, h1⟩ ⟨hz, δ, hδ, h2⟩
        refine ⟨add_mem hy hz, min ε δ / 2, half_pos (lt_min hε hδ), ?_⟩
        have hm := lt_min hε hδ
        have h3 : x - (min ε δ / 2) • (y + z) =
            (1 / 2 : ℝ) • (x - min ε δ • y) + (1 / 2 : ℝ) • (x - min ε δ • z) := by module
        rw [h3]
        exact add_mem
          (PointedCone.smul_mem _ one_half_pos.le
            (sub_smul_mem_of_le hx hε h1 hm.le (min_le_left _ _)))
          (PointedCone.smul_mem _ one_half_pos.le
            (sub_smul_mem_of_le hx hδ h2 hm.le (min_le_right _ _)))
      smul_mem' := by
        rintro ⟨c, hc⟩ y ⟨hy, ε, hε, h1⟩
        refine ⟨PointedCone.smul_mem _ hc hy, ?_⟩
        rcases hc.eq_or_lt with rfl | hc'
        · exact ⟨1, one_pos, by simpa [Subtype.ext_iff] using hx⟩
        · refine ⟨ε / c, div_pos hε hc', ?_⟩
          change x - (ε / c) • c • y ∈ C
          rwa [smul_smul, div_mul_cancel₀ _ hc'.ne'] }
  refine ⟨K, .of_mem_of_add_mem_left (fun y hy => hy.1) ?_, ⟨hx, 1, one_pos, by simp⟩, ?_⟩
  · rintro y z hy hz ⟨-, ε, hε, h⟩
    refine ⟨hy, ε, hε, ?_⟩
    have h1 : x - ε • y = x - ε • (y + z) + ε • z := by module
    rw [h1]
    exact add_mem h (PointedCone.smul_mem _ hε.le hz)
  · rintro y ⟨hy, ε, hε, h⟩
    refine ⟨ε, hε, h, 1, one_pos, ?_⟩
    have h1 : x - (1 : ℝ) • (x - ε • y) = ε • y := by module
    rw [h1]
    exact PointedCone.smul_mem _ hε.le hy

/-- Faces of finitely generated cones are finitely generated. -/
theorem fg_of_isFaceOf (hK : K.IsFaceOf C) (hC : C.FG) : K.FG := by
  obtain ⟨s, hs⟩ := hC
  rw [hK.eq_hull_inter_of_eq_hull hs.symm]
  exact Submodule.fg_span (s.finite_toSet.subset inter_subset_left)

theorem fg_prod {D : PointedCone ℝ F} (hC : C.FG) (hD : D.FG) : (C.prod D).FG :=
  Submodule.FG.prod hC hD

theorem fg_ofSubmodule [FiniteDimensional ℝ E] (S : Submodule ℝ E) :
    (PointedCone.ofSubmodule S).FG := by
  obtain ⟨s, rfl⟩ := IsNoetherian.noetherian S
  have h : IsSelfNeg ((s : Set E) ∪ -s) := by
    simp [IsSelfNeg, union_comm]
  have h1 := PointedCone.hull_eq_span_of_neg_eq ℝ h
  rw [Submodule.span_union, Submodule.span_neg, sup_idem] at h1
  rw [← h1]
  exact Submodule.fg_span (s.finite_toSet.union (Set.Finite.neg s.finite_toSet))

end Algebra

section FiniteDimensional

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
  [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F] {C D : PointedCone ℝ E}

/-- **Weyl's theorem**: a cone that is given by finitely many linear inequalities is finitely
generated. -/
theorem fg_of_forall_nonneg {ι : Type*} [Finite ι] (f : ι → Dual ℝ E)
    (h : ∀ x, x ∈ C ↔ ∀ i, 0 ≤ f i x) : C.FG := by
  have h1 : PointedCone.dual (LinearMap.id : Dual ℝ E →ₗ[ℝ] Dual ℝ E) (range f) = C := by
    ext x
    simp [h]
  rw [← h1]
  exact (PointedCone.DualFG.dual_of_finite _ (finite_range f)).fg

/-- **Minkowski's theorem**: a finitely generated cone is given by finitely many linear
inequalities. -/
theorem exists_forall_nonneg_iff (hC : C.FG) :
    ∃ s : Finset (Dual ℝ E), ∀ x, x ∈ C ↔ ∀ f ∈ s, 0 ≤ f x := by
  obtain ⟨s, rfl⟩ := PointedCone.fg_iff_dualFG.1 hC
  exact ⟨s, fun x => by simp⟩

/-- The preimage of a finitely generated cone under a linear map is finitely generated. -/
theorem fg_comap (hC : C.FG) (f : F →ₗ[ℝ] E) : (C.comap f).FG := by
  obtain ⟨s, hs⟩ := exists_forall_nonneg_iff hC
  exact fg_of_forall_nonneg (fun a : s => a.1 ∘ₗ f) fun x => by simp [hs]

/-- The intersection of finitely generated cones is finitely generated. -/
theorem fg_inf (hC : C.FG) (hD : D.FG) : (C ⊓ D).FG :=
  PointedCone.fg_iff_dualFG.2
    ((PointedCone.fg_iff_dualFG.1 hC).inf (PointedCone.fg_iff_dualFG.1 hD))

end FiniteDimensional

section Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {C : PointedCone ℝ E} {x : E}

/-- **The inner points of a cone are the points of its relative interior.** -/
theorem mem_intrinsicInterior_iff_isInnerPoint :
    x ∈ intrinsicInterior ℝ (C : Set E) ↔ IsInnerPoint C x := by
  constructor
  · intro hx
    refine ⟨intrinsicInterior_subset hx, fun y hy => ?_⟩
    have hv : -y ∈ (affineSpan ℝ (C : Set E)).direction := by
      rw [direction_affineSpan]
      simpa using vsub_mem_vectorSpan ℝ (C.zero_mem : (0 : E) ∈ (C : Set E)) hy
    obtain ⟨ε, hε, hεpos⟩ := (((TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hx
      hv).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi 0))).exists
    exact ⟨ε, hεpos, by simpa [sub_eq_add_neg] using hε⟩
  · intro h
    obtain ⟨z, hz⟩ := Set.Nonempty.intrinsicInterior C.convex ⟨0, C.zero_mem⟩
    obtain ⟨ε, hε, h1⟩ := h.2 z (intrinsicInterior_subset hz)
    refine C.convex.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hz
      (subset_intrinsicClosure (a := (1 + ε) • (x - (ε / (1 + ε)) • z)) ?_)
      ⟨ε / (1 + ε), 1 / (1 + ε), by positivity, by positivity, by field_simp; ring, ?_⟩
    · have h2 : ε / (1 + ε) ≤ ε := div_le_self hε.le (by linarith)
      exact PointedCone.smul_mem _ (by positivity)
        (sub_smul_mem_of_le h.1 hε h1 (by positivity) h2)
    · match_scalars <;> field_simp
      ring

end Topology

end TopComb
