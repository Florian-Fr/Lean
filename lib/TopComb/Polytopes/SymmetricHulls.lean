module

public import TopComb.PolytopeTverberg.VertexFaces

/-!
# Symmetric hulls

For a family of vectors `v i`, `i ∈ ι`, `csHull v` is the convex hull of the points `± v i`.

* `TopComb.Polytopes.affineDim_csHull`: its dimension is the dimension of the span of the vectors.
* `TopComb.Polytopes.exists_eq_csHull`: **every polytope `P = -P` with `2 m` vertices is `csHull v`
  for a family of `m` vectors.**
* `TopComb.Polytopes.extremePoints_csHull_of_ncard`: if `csHull v` has `2 m` vertices for a family
  of `m` vectors, then the points `± v i` are distinct, and they are the vertices.
* `TopComb.Polytopes.isFace_csHull`: faces of `csHull v` from linear functionals.
-/

@[expose] public section

open Set Convex Module
open scoped Pointwise

namespace TopComb.Polytopes

section Module

variable {ι κ E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- The convex hull of the points `v i` and `-v i`. -/
def csHull (v : ι → E) : Set E := convexHull ℝ (range v ∪ range (-v))

theorem csHull_eq_convexHull_range (v : ι → E) :
    csHull v = convexHull ℝ (range (Sum.elim v (-v))) := by rw [Sum.elim_range, csHull]

theorem isPolytope_csHull [Finite ι] (v : ι → E) : IsPolytope (csHull v) :=
  ⟨(finite_range (Sum.elim v (-v))).toFinset, by
    rw [Finite.coe_toFinset, csHull_eq_convexHull_range]⟩

/-- The polytope `csHull v` is centrally symmetric. -/
theorem neg_csHull (v : ι → E) : -csHull v = csHull v := by
  have h : -(range v ∪ range (-v)) = range v ∪ range (-v) := by
    have h1 : ∀ w : ι → E, -range w = range (-w) := fun w => by
      rw [← image_neg_eq_neg, ← range_comp]
      rfl
    rw [union_neg, h1, h1, neg_neg, union_comm]
  rw [csHull, ← convexHull_neg, h]

theorem image_csHull (L : E →ₗ[ℝ] F) (v : ι → E) : L '' csHull v = csHull (L ∘ v) := by
  rw [csHull, csHull, L.image_convexHull, image_union, ← range_comp, ← range_comp]
  congr 3
  funext i
  exact map_neg L (v i)

theorem csHull_comp_equiv (v : ι → E) (σ : κ ≃ ι) : csHull (v ∘ σ) = csHull v := by
  have h : -(v ∘ σ) = (-v) ∘ σ := rfl
  rw [csHull, csHull, h, σ.surjective.range_comp, σ.surjective.range_comp]

/-- The dimension of `csHull v` is the dimension of the span of the vectors `v i`. -/
theorem affineDim_csHull (v : ι → E) :
    affineDim (csHull v) = finrank ℝ (Submodule.span ℝ (range v)) := by
  suffices h : vectorSpan ℝ (csHull v) = Submodule.span ℝ (range v) by rw [affineDim_def, h]
  rw [← direction_affineSpan, csHull, affineSpan_convexHull, direction_affineSpan]
  apply le_antisymm
  · have h1 : ∀ x ∈ range v ∪ range (-v), x ∈ Submodule.span ℝ (range v) := by
      rintro _ (h | ⟨i, rfl⟩)
      · exact Submodule.subset_span h
      · exact neg_mem (Submodule.subset_span ⟨i, rfl⟩)
    refine Submodule.span_le.2 ?_
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact sub_mem (h1 x hx) (h1 y hy)
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    have h1 : v i -ᵥ (-v) i ∈ vectorSpan ℝ (range v ∪ range (-v)) :=
      vsub_mem_vectorSpan ℝ (Or.inl ⟨i, rfl⟩) (Or.inr ⟨i, rfl⟩)
    have h2 : (1 / 2 : ℝ) • (v i -ᵥ (-v) i) = v i := by
      rw [vsub_eq_sub, Pi.neg_apply, sub_neg_eq_add, ← two_smul ℝ, smul_smul]
      norm_num
    exact h2 ▸ Submodule.smul_mem _ (1 / 2) h1

/-- The vertices of `csHull v` are among the points `± v i`. -/
theorem extremePoints_csHull_subset (v : ι → E) :
    (csHull v).extremePoints ℝ ⊆ range (Sum.elim v (-v)) := by
  rw [csHull_eq_convexHull_range]
  exact extremePoints_convexHull_subset

end Module

section Enumeration

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E}

/-- The antipode of a vertex of `P = -P` is a vertex. -/
theorem neg_mem_extremePoints (hP : -P = P) {x : E} (hx : x ∈ P.extremePoints ℝ) :
    -x ∈ P.extremePoints ℝ := by
  have h : ∀ {y}, y ∈ P → -y ∈ P := fun hy => by rwa [← hP, Set.neg_mem_neg]
  rw [mem_extremePoints_iff_left] at hx ⊢
  refine ⟨h hx.1, fun y hy z hz hyz => ?_⟩
  rw [← hx.2 (-y) (h hy) (-z) (h hz), neg_neg]
  obtain ⟨a, b, ha, hb, hab, h1⟩ := hyz
  exact ⟨a, b, ha, hb, hab, by rw [smul_neg, smul_neg, ← neg_add, h1, neg_neg]⟩

/-- **Every polytope `P = -P` with `2 m` vertices is the convex hull of `m` points and their
antipodes.** -/
theorem exists_eq_csHull (hP : IsPolytope P) (hneg : -P = P) {m : ℕ}
    (hm : (P.extremePoints ℝ).ncard = 2 * m) : ∃ v : Fin m → E, P = csHull v := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : Finset E, (S : Set E) = P.extremePoints ℝ :=
    ⟨(IsPolytope.extremePoints_finite hP).toFinset, by rw [Finite.coe_toFinset]⟩
  have hSneg : ∀ {x}, x ∈ S → -x ∈ S := fun {x} hx => by
    rw [← Finset.mem_coe, hS] at hx ⊢
    exact neg_mem_extremePoints hneg hx
  rw [← hS, ncard_coe_finset] at hm
  -- the point `0` is not a vertex, because otherwise it is the only vertex
  have h0 : ∀ x ∈ S, x ≠ -x := by
    intro x hx hxx
    have hx0 : x = 0 := by
      have h1 : (2 : ℝ) • x = 0 := by rw [two_smul, add_eq_zero_iff_eq_neg, ← hxx]
      exact (smul_eq_zero.1 h1).resolve_left two_ne_zero
    subst hx0
    have h1 : S = {0} := by
      refine Finset.eq_singleton_iff_unique_mem.2 ⟨hx, fun y hy => ?_⟩
      have hy' : -y ∈ S := hSneg hy
      rw [← Finset.mem_coe, hS] at hx hy hy'
      refine (mem_extremePoints_iff_left.1 hx).2 y hy.1 (-y) hy'.1 ?_
      exact ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by simp⟩
    rw [h1, Finset.card_singleton] at hm
    omega
  -- a maximal set of vertices without antipodes contains one point of each pair
  obtain ⟨T, hT⟩ := (S.powerset.filter fun T => ∀ x ∈ T, -x ∉ T).exists_maximal
    ⟨∅, by simp⟩
  obtain ⟨hTmem, hTmax⟩ := hT
  rw [Finset.mem_filter, Finset.mem_powerset] at hTmem
  have hunion : S = T ∪ T.image (-·) := by
    refine subset_antisymm (fun x hx => ?_) ?_
    · rw [Finset.mem_union, Finset.mem_image]
      by_contra hcon
      push Not at hcon
      have hx' : -x ∉ T := fun h => hcon.2 _ h (neg_neg x)
      refine hcon.1 (hTmax (y := insert x T) ?_ (Finset.subset_insert x T)
        (Finset.mem_insert_self x T))
      refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 ?_, ?_⟩
      · exact Finset.insert_subset hx hTmem.1
      intro y hy hy'
      rw [Finset.mem_insert] at hy hy'
      rcases hy with rfl | hy
      · exact hy'.elim (fun h => h0 _ hx h.symm) hx'
      · refine hy'.elim (fun h => hx' ?_) (hTmem.2 y hy)
        rwa [← h, neg_neg]
    · refine Finset.union_subset hTmem.1 fun x hx => ?_
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      exact hSneg (hTmem.1 hy)
  have hcard : T.card = m := by
    have h1 : Disjoint T (T.image (-·)) := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx'
      exact hTmem.2 y hy hx
    have h2 := Finset.card_union_of_disjoint h1
    rw [← hunion, Finset.card_image_of_injective _ neg_injective, hm] at h2
    omega
  refine ⟨fun i => ((T.equivFinOfCardEq hcard).symm i : E), ?_⟩
  have h1 : range (fun i => ((T.equivFinOfCardEq hcard).symm i : E)) = T := by
    have := (T.equivFinOfCardEq hcard).symm.surjective.range_comp (fun x : T => (x : E))
    exact this.trans Subtype.range_coe
  have h2 : range (-fun i => ((T.equivFinOfCardEq hcard).symm i : E)) = (T.image (-·) : Set E) := by
    rw [Finset.coe_image, ← h1, ← range_comp]
    rfl
  rw [csHull, h1, h2, ← Finset.coe_union, ← hunion, hS, ← hP.convexHull_extremePoints]

end Enumeration

section Faces

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E] {v : ι → E}

/-- If `csHull v` has `2 m` vertices for `m` vectors `v i`, then the vertices are the points `± v i`
and these points are distinct. -/
theorem extremePoints_csHull_of_ncard
    (h : ((csHull v).extremePoints ℝ).ncard = 2 * Fintype.card ι) :
    (csHull v).extremePoints ℝ = range (Sum.elim v (-v)) ∧
      Function.Injective (Sum.elim v (-v)) := by
  classical
  have hcard : Fintype.card (ι ⊕ ι) = 2 * Fintype.card ι := by rw [Fintype.card_sum, two_mul]
  have h1 : (range (Sum.elim v (-v))).ncard ≤ 2 * Fintype.card ι := by
    rw [← hcard, ← image_univ, ← Nat.card_eq_fintype_card, ← ncard_univ]
    exact ncard_image_le finite_univ
  have h2 : (csHull v).extremePoints ℝ = range (Sum.elim v (-v)) :=
    eq_of_subset_of_ncard_le (extremePoints_csHull_subset v) (h1.trans h.ge) (finite_range _)
  refine ⟨h2, injOn_univ.1 (injOn_of_ncard_image_eq ?_ finite_univ)⟩
  rw [image_univ, ← h2, h, ncard_univ, Nat.card_eq_fintype_card, hcard]

variable [FiniteDimensional ℝ E]

/-- A linear functional with the values `s i = ± 1` on the vectors `v i`, `i ∈ I`, and values of
absolute value less than `1` on the other vectors shows that the points `s i • v i`, `i ∈ I`, span a
face. -/
theorem isFace_csHull {I : Finset ι} (hI : I.Nonempty) {s : ι → ℝ}
    (hs : ∀ i, s i = 1 ∨ s i = -1) (f : E →ₗ[ℝ] ℝ) (h1 : ∀ i ∈ I, f (v i) = s i)
    (h2 : ∀ i ∉ I, |f (v i)| < 1) :
    IsFace (csHull v) (convexHull ℝ ((fun i => s i • v i) '' I)) := by
  have hcases : ∀ i, i ∈ I ∧ s i = 1 ∧ f (v i) = 1 ∨ i ∈ I ∧ s i = -1 ∧ f (v i) = -1 ∨
      i ∉ I ∧ -1 < f (v i) ∧ f (v i) < 1 := by
    intro i
    by_cases hi : i ∈ I
    · rcases hs i with h | h
      · exact Or.inl ⟨hi, h, (h1 i hi).trans h⟩
      · exact Or.inr (Or.inl ⟨hi, h, (h1 i hi).trans h⟩)
    · exact Or.inr (Or.inr ⟨hi, abs_lt.1 (h2 i hi)⟩)
  let σ : Set (ι ⊕ ι) := {t | Sum.elim (fun i => i ∈ I ∧ s i = 1) (fun i => i ∈ I ∧ s i = -1) t}
  have hσ : (fun i => s i • v i) '' I = Sum.elim v (-v) '' σ := by
    ext x
    constructor
    · rintro ⟨i, hi, rfl⟩
      rcases hs i with h | h
      · exact ⟨Sum.inl i, ⟨hi, h⟩, by simp [h]⟩
      · exact ⟨Sum.inr i, ⟨hi, h⟩, by simp [h]⟩
    · rintro ⟨i | i, ⟨hi, h⟩, rfl⟩ <;> exact ⟨i, hi, by simp [h]⟩
  rw [csHull_eq_convexHull_range, hσ]
  refine PolytopeTverberg.isFace_convexHull_image ?_ f.toContinuousLinearMap (c := 1) ?_ ?_
  · obtain ⟨i, hi⟩ := hI
    rcases hs i with h | h
    · exact ⟨Sum.inl i, hi, h⟩
    · exact ⟨Sum.inr i, hi, h⟩
  · rintro (i | i) <;>
    · change f _ ≤ 1
      simp only [Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, map_neg]
      rcases hcases i with h | h | h <;> linarith [h.2.1, h.2.2]
  · rintro (i | i)
    · change f (v i) = 1 ↔ i ∈ I ∧ s i = 1
      rcases hcases i with ⟨h, h', h''⟩ | ⟨h, h', h''⟩ | ⟨h, h', h''⟩
      · simp [h, h', h'']
      · norm_num [h', h'']
      · simp [h, h''.ne]
    · change f (-v i) = 1 ↔ i ∈ I ∧ s i = -1
      rw [map_neg]
      rcases hcases i with ⟨h, h', h''⟩ | ⟨h, h', h''⟩ | ⟨h, h', h''⟩
      · norm_num [h', h'']
      · simp [h, h', h'']
      · simp only [h, false_and, iff_false]
        intro h3
        linarith

end Faces

end TopComb.Polytopes
