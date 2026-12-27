module

public import TopComb.Polytopes.Bipyramids
public import TopComb.Polytopes.HalfspaceCuts

/-!
# Triangles in the graph of a polytope of dimension three

Three pairwise adjacent vertices of a polytope `P` of dimension three span a plane that meets `P`
exactly in the triangle. Hence no edge of `P` crosses the plane, and if the triangle does not
separate the graph, then all other vertices lie on one side of the plane.

* `TopComb.Polytopes.mem_convexHull_of_mem_affineSpan`: a point of `P` in the plane of the triangle
  lies in the triangle.
* `TopComb.Polytopes.isFacet_convexHull_triangle`: **a triangle that does not separate the graph of
  a polytope of dimension three is a facet**.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Sections 4.1 and 4.2.
-/

@[expose] public section

open Set Convex

namespace TopComb.Polytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E} {a b c x : E}

/-- An edge `[a, b]` of `P` is cut out by a functional that is smaller at every other vertex. -/
theorem exists_functional_of_edge (hS : IsFace P (segment ℝ a b)) (hc : c ∈ P.extremePoints ℝ)
    (hca : c ≠ a) (hcb : c ≠ b) :
    ∃ l : E →ₗ[ℝ] ℝ, (∀ x ∈ P, l x ≤ l a) ∧ l b = l a ∧ l c < l a := by
  obtain ⟨l, hl⟩ := hS ⟨a, left_mem_segment ℝ a b⟩
  have ha : a ∈ {x ∈ P | ∀ y ∈ P, l y ≤ l x} := hl ▸ left_mem_segment ℝ a b
  have hb : b ∈ {x ∈ P | ∀ y ∈ P, l y ≤ l x} := hl ▸ right_mem_segment ℝ a b
  refine ⟨l.toLinearMap, ha.2, (ha.2 b hb.1).antisymm (hb.2 a ha.1),
    (ha.2 c hc.1).lt_of_ne fun h => ?_⟩
  have h1 : c ∈ segment ℝ a b := by
    rw [hl]
    exact ⟨hc.1, fun y hy => (ha.2 y hy).trans h.ge⟩
  have h2 := (mem_extremePoints_face hS).2 ⟨hc, h1⟩
  rw [extremePoints_segment_eq] at h2
  exact h2.elim hca hcb

section Triangle

variable (ha : a ∈ P.extremePoints ℝ) (hb : b ∈ P.extremePoints ℝ) (hc : c ∈ P.extremePoints ℝ)
  (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hSab : IsFace P (segment ℝ a b))
include hc hab hac hbc hSab

/-- Three vertices, two of which are joined by an edge, are affinely independent. -/
theorem affineIndependent_of_edge : AffineIndependent ℝ ![a, b, c] := by
  obtain ⟨l, -, h1, h2⟩ := exists_functional_of_edge hSab hc hac.symm hbc.symm
  have h3 : ∀ x ∈ affineSpan ℝ {a, b}, l x = l a := fun x hx =>
    eq_of_mem_affineSpan (l := l) (c := l a) (by
      rintro _ (rfl | rfl)
      exacts [rfl, h1]) hx
  exact affineIndependent_of_ne_of_mem_of_mem_of_notMem hab
    (subset_affineSpan ℝ _ (Or.inl rfl)) (subset_affineSpan ℝ _ (Or.inr rfl))
    fun h => h2.ne (h3 c h)

include ha hb in
/-- **The plane of a triangle.** Let `a`, `b`, `c` be pairwise adjacent vertices of `P`. Then every
point of `P` in the affine hull of the three points lies in their convex hull. -/
theorem mem_convexHull_of_mem_affineSpan (hSac : IsFace P (segment ℝ a c))
    (hSbc : IsFace P (segment ℝ b c)) (hx : x ∈ P) (hx' : x ∈ affineSpan ℝ {a, b, c}) :
    x ∈ convexHull ℝ {a, b, c} := by
  have hr : range ![a, b, c] = {a, b, c} := by
    rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, union_empty]
    rfl
  rw [← hr] at hx'
  obtain ⟨w, hw, hxw⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hx'
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw] at hxw
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    at hw hxw
  -- the coordinates are nonnegative, by the functionals of the edges
  have hval (l : E →ₗ[ℝ] ℝ) : l x = w 0 * l a + w 1 * l b + w 2 * l c := by
    rw [hxw]
    simp only [map_add, map_smul, smul_eq_mul]
  have key {t m m' : ℝ} (h1 : m' < m) (h2 : (1 - t) * m + t * m' ≤ m) : 0 ≤ t := by
    by_contra! ht
    nlinarith [mul_pos_of_neg_of_neg ht (sub_neg.2 h1)]
  have h2 : 0 ≤ w 2 := by
    obtain ⟨l, h1, h2, h3⟩ := exists_functional_of_edge hSab hc hac.symm hbc.symm
    refine key h3 ?_
    have := h1 x hx
    rw [hval, h2] at this
    linear_combination this - l a * hw
  have h1 : 0 ≤ w 1 := by
    obtain ⟨l, h1, h2, h3⟩ := exists_functional_of_edge hSac hb hab.symm hbc
    refine key h3 ?_
    have := h1 x hx
    rw [hval, h2] at this
    linear_combination this - l a * hw
  have h0 : 0 ≤ w 0 := by
    obtain ⟨l, h1, h2, h3⟩ := exists_functional_of_edge hSbc ha hab hac
    refine key h3 ?_
    have := h1 x hx
    rw [hval, h2] at this
    linear_combination this - l b * hw
  rw [hxw]
  have hconv := convex_convexHull ℝ ({a, b, c} : Set E)
  have hmem {y : E} (hy : y ∈ ({a, b, c} : Set E)) := subset_convexHull ℝ _ hy
  have := hconv.sum_mem (t := Finset.univ) (w := w) (z := ![a, b, c])
    (fun i _ => by fin_cases i <;> assumption) (by rw [Fin.sum_univ_three]; exact hw)
    (fun i _ => hmem (by rw [← hr]; exact mem_range_self i))
  simpa only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    using this

end Triangle

variable [FiniteDimensional ℝ E]

/-- **Nonseparating triangles are facets.** Let `a`, `b`, `c` be pairwise adjacent vertices of a
polytope of dimension three. If the graph without these vertices is connected, or empty, then the
triangle `a b c` is a facet (G. M. Ziegler, *Lectures on Polytopes*, Section 4.1). -/
theorem isFacet_convexHull_triangle (hP : IsPolytope P) (hd : affineDim P = 3)
    {a b c : P.extremePoints ℝ} (hab : (graph P).Adj a b) (hac : (graph P).Adj a c)
    (hbc : (graph P).Adj b c)
    (hconn : ((graph P).induce ({a, b, c} : Set (P.extremePoints ℝ))ᶜ).Preconnected) :
    IsFacet P (convexHull ℝ {(a : E), (b : E), (c : E)}) := by
  have hab' : (a : E) ≠ b := fun h => hab.1 (Subtype.ext h)
  have hac' : (a : E) ≠ c := fun h => hac.1 (Subtype.ext h)
  have hbc' : (b : E) ≠ c := fun h => hbc.1 (Subtype.ext h)
  have hai := affineIndependent_of_edge c.2 hab' hac' hbc' hab.2
  have hr : range ![(a : E), (b : E), (c : E)] = {(a : E), (b : E), (c : E)} := by
    rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, union_empty]
    rfl
  have hT2 : Module.finrank ℝ (vectorSpan ℝ {(a : E), (b : E), (c : E)}) = 2 := by
    rw [← hr]
    exact hai.finrank_vectorSpan (Fintype.card_fin 3)
  have hTP : {(a : E), (b : E), (c : E)} ⊆ P := by
    rintro _ (rfl | rfl | rfl)
    exacts [a.2.1, b.2.1, c.2.1]
  -- a plane through the three points
  obtain ⟨f, hf, y, hy, z, hz, hyz⟩ := exists_functional (P := P)
    (T := {(a : E), (b : E), (c : E)}) (toFinite _) (insert_nonempty _ _) (by
      rw [hd]
      refine (ncard_insert_le _ _).trans (Nat.succ_le_succ ((ncard_insert_le _ _).trans ?_))
      rw [ncard_singleton])
  have hfb : f b = f a := hf _ (by simp) _ (by simp)
  have hfc : f c = f a := hf _ (by simp) _ (by simp)
  -- the plane meets `P` in the triangle
  have hspan : vectorSpan ℝ {(a : E), (b : E), (c : E)} = vectorSpan ℝ P ⊓ LinearMap.ker f := by
    refine Submodule.eq_of_le_of_finrank_eq (le_inf (vectorSpan_mono ℝ hTP) ?_) ?_
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨u, hu, v, hv, rfl⟩
      change f (u - v) = 0
      rw [map_sub, sub_eq_zero]
      exact hf u hu v hv
    · have h1 := CW.ConeChains.finrank_inf_ker_add_one (vectorSpan ℝ P) f
        ⟨z - y, vsub_mem_vectorSpan ℝ hz hy, by rw [map_sub]; exact (sub_pos.2 hyz).ne'⟩
      rw [affineDim_def] at hd
      omega
  have hplane {x : E} (hx : x ∈ P) (hxf : f x = f a) :
      x ∈ convexHull ℝ {(a : E), (b : E), (c : E)} := by
    refine mem_convexHull_of_mem_affineSpan a.2 b.2 c.2 hab' hac' hbc' hab.2 hac.2 hbc.2 hx ?_
    have h1 : x - a ∈ vectorSpan ℝ {(a : E), (b : E), (c : E)} := by
      rw [hspan]
      refine ⟨vsub_mem_vectorSpan ℝ hx a.2.1, ?_⟩
      change f (x - a) = 0
      rw [map_sub, hxf, sub_self]
    have h2 := AffineSubspace.vadd_mem_of_mem_direction
      ((direction_affineSpan ℝ {(a : E), (b : E), (c : E)}).symm ▸ h1)
      (subset_affineSpan ℝ _ (mem_insert _ _))
    simpa using h2
  have hle {x : E} (hx : x ∈ convexHull ℝ {(a : E), (b : E), (c : E)}) : f x = f a := by
    have h1 : convexHull ℝ {(a : E), (b : E), (c : E)} ⊆ f ⁻¹' {f a} := by
      refine convexHull_min ?_ ((convex_singleton _).linear_preimage f)
      rintro _ (rfl | rfl | rfl)
      exacts [rfl, hfb, hfc]
    exact h1 hx
  -- no other vertex lies in the plane, and no edge crosses the plane
  have hoff (u : P.extremePoints ℝ) (hu : u ∈ ({a, b, c} : Set (P.extremePoints ℝ))ᶜ) :
      f u ≠ f a := fun h => by
    have h1 := extremePoints_convexHull_subset (inter_extremePoints_subset_extremePoints_of_subset
      (convexHull_min hTP hP.convex) ⟨hplane u.2.1 h, u.2⟩)
    refine hu ?_
    simpa only [mem_insert_iff, mem_singleton_iff, Subtype.ext_iff] using h1
  have hcross (u v : P.extremePoints ℝ) (hu : u ∈ ({a, b, c} : Set (P.extremePoints ℝ))ᶜ)
      (hv : v ∈ ({a, b, c} : Set (P.extremePoints ℝ))ᶜ) (huv : (graph P).Adj u v) :
      f u < f a → f v < f a := by
    intro h1
    by_contra! h2
    have h3 : f a ∈ f '' segment ℝ (u : E) v :=
      ((convex_segment (u : E) v).linear_image f).ordConnected.out
        (mem_image_of_mem f (left_mem_segment ℝ _ _)) (mem_image_of_mem f (right_mem_segment ℝ _ _))
        ⟨h1.le, h2⟩
    obtain ⟨x, hx, hxf⟩ := h3
    have hxT := hplane (huv.2.subset hx) hxf
    -- the points of `P` outside of the edge form a convex set
    obtain ⟨l, hl⟩ := huv.2 ⟨x, hx⟩
    have hx' := hx
    rw [hl] at hx'
    have h4 : ∃ t ∈ ({(a : E), (b : E), (c : E)} : Set E), l x ≤ l t := by
      by_contra! hcon
      have h5 : convexHull ℝ {(a : E), (b : E), (c : E)} ⊆ l.toLinearMap ⁻¹' Iio (l x) :=
        convexHull_min hcon ((convex_Iio (l x)).linear_preimage l.toLinearMap)
      exact lt_irrefl _ (h5 hxT)
    obtain ⟨t, htT, ht⟩ := h4
    have htS : t ∈ segment ℝ (u : E) v := by
      rw [hl]
      exact ⟨hTP htT, fun y hy => (hx'.2 y hy).trans ht⟩
    obtain ⟨t', ht', rfl⟩ : ∃ t' ∈ ({a, b, c} : Set (P.extremePoints ℝ)), (t' : E) = t := by
      rcases htT with rfl | rfl | rfl
      exacts [⟨a, by simp, rfl⟩, ⟨b, by simp, rfl⟩, ⟨c, by simp, rfl⟩]
    have h6 := (mem_extremePoints_face huv.2).2 ⟨t'.2, htS⟩
    rw [extremePoints_segment_eq] at h6
    rcases h6 with h6 | h6
    · exact hu (Subtype.ext h6 ▸ ht')
    · exact hv (Subtype.ext h6 ▸ ht')
  -- all other vertices lie on one side
  have hside (u v : P.extremePoints ℝ) (hu : u ∈ ({a, b, c} : Set (P.extremePoints ℝ))ᶜ)
      (hv : v ∈ ({a, b, c} : Set (P.extremePoints ℝ))ᶜ) (h1 : f u < f a) : f v < f a := by
    obtain ⟨p⟩ := hconn ⟨u, hu⟩ ⟨v, hv⟩
    have key {u' v' : (({a, b, c} : Set (P.extremePoints ℝ))ᶜ : Set _)}
        (p : ((graph P).induce ({a, b, c} : Set (P.extremePoints ℝ))ᶜ).Walk u' v') :
        f u'.1 < f a → f v'.1 < f a := by
      induction p with
      | nil => exact id
      | cons h _ ih => exact fun h' => ih (hcross _ _ (Subtype.prop _) (Subtype.prop _) h h')
    exact key p h1
  -- the inequality on `P`
  have hface (g : E →ₗ[ℝ] ℝ) (hg : ∀ x ∈ P, g x = g a ↔ f x = f a)
      (hgv : ∀ u : P.extremePoints ℝ, g u ≤ g a) :
      IsFace P (convexHull ℝ {(a : E), (b : E), (c : E)}) := by
    have hgP : ∀ x ∈ P, g x ≤ g a := by
      have h1 : convexHull ℝ (P.extremePoints ℝ) ⊆ g ⁻¹' Iic (g a) :=
        convexHull_min (fun u hu => hgv ⟨u, hu⟩) ((convex_Iic _).linear_preimage g)
      rw [← hP.convexHull_extremePoints] at h1
      exact h1
    refine fun _ => ⟨g.toContinuousLinearMap, Subset.antisymm (fun x hx => ?_) fun x hx => ?_⟩
    · have hxP := convexHull_min hTP hP.convex hx
      exact ⟨hxP, fun y hy => (hgP y hy).trans ((hg x hxP).2 (hle hx)).ge⟩
    · exact hplane hx.1 ((hg x hx.1).1 ((hgP x hx.1).antisymm (hx.2 a a.2.1)))
  have hF : IsFace P (convexHull ℝ {(a : E), (b : E), (c : E)}) := by
    by_cases h : ∃ u : P.extremePoints ℝ, u ∈ ({a, b, c} : Set (P.extremePoints ℝ))ᶜ ∧ f u < f a
    · obtain ⟨u, hu, huf⟩ := h
      refine hface f (fun _ _ => Iff.rfl) fun v => ?_
      by_cases hv : v ∈ ({a, b, c} : Set (P.extremePoints ℝ))
      · rcases hv with rfl | rfl | rfl
        exacts [le_rfl, hfb.le, hfc.le]
      · exact (hside u v hu hv huf).le
    · push Not at h
      refine hface (-f) (fun x _ => by simp) fun v => ?_
      by_cases hv : v ∈ ({a, b, c} : Set (P.extremePoints ℝ))
      · rcases hv with rfl | rfl | rfl
        exacts [le_rfl, by simp [hfb], by simp [hfc]]
      · exact neg_le_neg (h v hv)
  have hdim : affineDim (convexHull ℝ {(a : E), (b : E), (c : E)}) = 2 := by
    rw [affineDim_def, Polytope.vectorSpan_convexHull, hT2]
  refine ⟨hF, ⟨a, subset_convexHull ℝ _ (mem_insert _ _)⟩, fun h => ?_, by omega⟩
  rw [h] at hdim
  omega

end TopComb.Polytopes
