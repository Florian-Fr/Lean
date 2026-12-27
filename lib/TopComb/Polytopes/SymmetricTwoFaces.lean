module

public import TopComb.Polytopes.CentralSymmetry
public import TopComb.Polytopes.ZonotopeVertices

/-!
# Polytopes with centrally symmetric faces of dimension two are zonotopes

* `Polytopes.exists_translate_of_apply_eq_zero`: let all faces of `P` of dimension two be centrally
  symmetric, and let `w` be the difference of the ends of an edge. Then every face of `P` on which a
  linear form `ψ` with `ψ w = 0` is largest contains a translate of this edge.
* `Polytopes.isZonotope_iff_two_faces`: **a polytope is a zonotope if and only if all its faces of
  dimension two are centrally symmetric.**

For the first result one takes among the edges that are translates of the given edge one where `ψ`
is largest. If `ψ` is larger somewhere on `P`, then one projects along `w`. The edge is mapped to a
vertex of the image, this vertex has a neighbor where the form is larger, and the edge between them
is the image of a face of dimension two. The opposite edge of this face is a translate of the given
edge, and `ψ` is larger there. For the second result, one attaches to a vertex the signs of a linear
form that is largest there on the edge vectors. This gives the vertices of a zonotope, and the
difference of corresponding vertices does not change along an edge of `P`.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, p. 200.
* E. D. Bolker, *A class of convex bodies*, Trans. Amer. Math. Soc. 145 (1969), 323-345.
-/

@[expose] public section

open Set Module Convex TopComb.AffineArrangement

namespace TopComb.Polytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E}

/-- The differences of the ends of the edges of `P`. -/
def edgeVectors (P : Set E) : Set E := {w | ∃ a ∈ P.extremePoints ℝ, a + w ∈ neighbors P a}

theorem neg_mem_edgeVectors {w : E} (h : w ∈ edgeVectors P) : -w ∈ edgeVectors P := by
  obtain ⟨a, ha, h1, h2, h3⟩ := h
  refine ⟨a + w, h1, ?_⟩
  rw [add_neg_cancel_right]
  exact ⟨ha, h2.symm, segment_symm ℝ a _ ▸ h3⟩

theorem ne_zero_of_mem_edgeVectors {w : E} (h : w ∈ edgeVectors P) : w ≠ 0 := by
  obtain ⟨a, -, -, h2, -⟩ := h
  rintro rfl
  exact h2 (add_zero a)

theorem finite_edgeVectors (hP : IsPolytope P) : (edgeVectors P).Finite := by
  refine ((hP.extremePoints_finite.prod hP.extremePoints_finite).image
    fun p : E × E => p.2 - p.1).subset ?_
  rintro w ⟨a, ha, h⟩
  exact ⟨(a, a + w), ⟨ha, h.1⟩, add_sub_cancel_left a w⟩

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- The ends of a segment that is a face are vertices. -/
private theorem mem_extremePoints_of_isFace_segment {a b : E} (h : IsFace P (segment ℝ a b))
    (hab : a ≠ b) : a ∈ P.extremePoints ℝ := by
  refine ((mem_extremePoints_face h).1 ?_).1
  refine mem_extremePoints_iff_left.2 ⟨left_mem_segment ℝ a b, fun x hx y hy hxy => ?_⟩
  rw [segment_eq_image'] at hx hy
  obtain ⟨s, hs, rfl⟩ := hx
  obtain ⟨t, ht, rfl⟩ := hy
  obtain ⟨p, q, hp, hq, hpq, h⟩ := hxy
  dsimp only at h ⊢
  have h1 : (p * s + q * t) • (b - a) = 0 := by
    have h2 : p • (a + s • (b - a)) + q • (a + t • (b - a)) =
        (p + q) • a + (p * s + q * t) • (b - a) := by module
    rw [h2, hpq, one_smul] at h
    exact add_eq_left.1 h
  have h2 := (smul_eq_zero.1 h1).resolve_right (sub_ne_zero.2 hab.symm)
  have h3 : s = 0 := by
    have := mul_nonneg hq.le ht.1
    have h4 : p * s = 0 := le_antisymm (by linarith) (mul_nonneg hp.le hs.1)
    exact (mul_eq_zero.1 h4).resolve_left hp.ne'
  rw [h3, zero_smul, add_zero]

/-- **Translates of an edge.** If all faces of dimension two are centrally symmetric, then every
face on which a linear form `ψ` is largest contains translates of all edges on which `ψ` is
constant. -/
theorem exists_translate_of_apply_eq_zero (hP : IsPolytope P)
    (h : ∀ F, IsKFace P 2 F → IsCentrallySymmetric F) {w : E} (hw : w ∈ edgeVectors P)
    {ψ : E →ₗ[ℝ] ℝ} (hψ : ψ w = 0) :
    ∃ a ∈ P, a + w ∈ P ∧ ∀ y ∈ P, ψ y ≤ ψ a := by
  have hw0 := ne_zero_of_mem_edgeVectors hw
  obtain ⟨a, ⟨ha, haw⟩, hmax⟩ := (hP.extremePoints_finite.subset
    (show {a | a ∈ P.extremePoints ℝ ∧ a + w ∈ neighbors P a} ⊆ P.extremePoints ℝ from
      fun a ha => ha.1)).exists_maximalFor ψ _ hw
  refine ⟨a, ha.1, haw.1.1, fun y hy => ?_⟩
  by_contra! hlt
  -- the projection along `w`
  obtain ⟨f, hf⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ) (fun _ : Unit => w)
    fun _ => hw0
  have hf1 : f w ≠ 0 := hf ()
  let π : E →ₗ[ℝ] E := LinearMap.id - ((f w)⁻¹ • f).smulRight w
  have hπ : ∀ x, π x = x - ((f w)⁻¹ * f x) • w := fun _ => rfl
  have hπw : π w = 0 := by rw [hπ, inv_mul_cancel₀ hf1, one_smul, sub_self]
  have hker : ∀ x, π x = 0 → ∃ t : ℝ, x = t • w := fun x hx => ⟨_, sub_eq_zero.1 hx⟩
  have hψπ : ∀ x, ∀ χ : E →ₗ[ℝ] ℝ, χ w = 0 → χ (π x) = χ x := fun x χ hχ => by
    rw [hπ, map_sub, map_smul, hχ, smul_zero, sub_zero]
  have hQ : IsPolytope (π.toAffineMap '' P) :=
    TopComb.Polytope.isPolytope_image_affineMap hP π.toAffineMap
  -- the image of the edge is a vertex
  have hq : π a ∈ (π.toAffineMap '' P).extremePoints ℝ := by
    refine (isFace_singleton_iff hQ).1 fun _ => ?_
    obtain ⟨χ, hχ⟩ := haw.2.2 ⟨a, left_mem_segment ℝ _ _⟩
    have h1 : a ∈ {x ∈ P | ∀ y ∈ P, χ y ≤ χ x} := hχ ▸ left_mem_segment ℝ a (a + w)
    have h2 : a + w ∈ {x ∈ P | ∀ y ∈ P, χ y ≤ χ x} := hχ ▸ right_mem_segment ℝ a (a + w)
    have h3 : χ.toLinearMap w = 0 := by
      have h4 := (h1.2 _ h2.1).antisymm (h2.2 _ h1.1)
      rw [map_add] at h4
      exact add_eq_left.1 h4
    refine ⟨χ, Subset.antisymm ?_ ?_⟩
    · rintro _ rfl
      refine ⟨⟨a, ha.1, rfl⟩, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      have h4 := hψπ y χ.toLinearMap h3
      have h5 := hψπ a χ.toLinearMap h3
      exact (h4.trans_le (h1.2 y hy)).trans_eq h5.symm
    · rintro _ ⟨⟨y, hy, rfl⟩, h6⟩
      have h4 : χ (π y) = χ y := hψπ y χ.toLinearMap h3
      have h5 : χ (π a) = χ a := hψπ a χ.toLinearMap h3
      have h7 : y ∈ segment ℝ a (a + w) := by
        rw [hχ]
        refine ⟨hy, fun x hx => (h1.2 x hx).trans ?_⟩
        rw [← h4, ← h5]
        exact h6 _ ⟨a, ha.1, rfl⟩
      rw [segment_eq_image'] at h7
      obtain ⟨t, -, rfl⟩ := h7
      change π (a + t • (a + w - a)) = π a
      rw [add_sub_cancel_left, map_add, map_smul, hπw, smul_zero, add_zero]
  -- a neighbor of this vertex and the face of dimension two over the edge between them
  obtain ⟨q, hqn, hlt'⟩ := exists_adj_lt hQ hq ψ (mem_image_of_mem _ hy) (by
    change ψ (π a) < ψ (π y)
    rwa [hψπ _ _ hψ, hψπ _ _ hψ])
  set F : Set E := P ∩ π.toAffineMap ⁻¹' segment ℝ (π a) q with hF
  have hFP : IsFace P F := TopComb.Polytope.isFace_inter_preimage hP π.toAffineMap hqn.2.2
  have haF : a ∈ F := ⟨ha.1, left_mem_segment ℝ _ _⟩
  have hawF : a + w ∈ F := ⟨haw.1.1, by
    change π (a + w) ∈ segment ℝ (π a) q
    rw [map_add, hπw, add_zero]
    exact left_mem_segment ℝ _ _⟩
  obtain ⟨p, hp, hpq⟩ := hqn.1.1
  have hpq' : π p = q := hpq
  have hpF : p ∈ F := ⟨hp, by
    change π p ∈ segment ℝ (π a) q
    rw [hpq']
    exact right_mem_segment ℝ _ _⟩
  have hspan : vectorSpan ℝ F = Submodule.span ℝ {w, p - a} := by
    refine le_antisymm ?_ (Submodule.span_le.2 ?_)
    · rw [vectorSpan_eq_span_vsub_set_right ℝ haF]
      refine Submodule.span_le.2 ?_
      rintro _ ⟨x, hx, rfl⟩
      have h1 : π x ∈ segment ℝ (π a) q := hx.2
      rw [segment_eq_image'] at h1
      obtain ⟨t, -, ht⟩ := h1
      dsimp only at ht
      obtain ⟨s, hs⟩ := hker (x - a - t • (p - a)) (by
        rw [map_sub, map_sub, map_smul, map_sub, ← ht, hpq']
        abel)
      refine Submodule.mem_span_pair.2 ⟨s, t, ?_⟩
      rw [← hs]
      exact sub_add_cancel _ _
    · rintro _ (rfl | rfl)
      · simpa using vsub_mem_vectorSpan ℝ hawF haF
      · exact vsub_mem_vectorSpan ℝ hpF haF
  have hF2 : IsKFace P 2 F := by
    refine ⟨hFP, ⟨a, haF⟩, ?_⟩
    have hli : LinearIndependent ℝ ![w, p - a] := by
      refine LinearIndependent.pair_iff.2 fun s t hst => ?_
      have h1 : t • (q - π a) = 0 := by
        have h2 := congrArg π hst
        rwa [map_add, map_smul, map_smul, hπw, smul_zero, zero_add, map_sub, hpq', map_zero] at h2
      have h2 := (smul_eq_zero.1 h1).resolve_right (sub_ne_zero.2 hqn.2.1)
      rw [h2, zero_smul, add_zero] at hst
      exact ⟨(smul_eq_zero.1 hst).resolve_right hw0, h2⟩
    have h1 := finrank_span_eq_card hli
    rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, union_empty,
      singleton_union, Fintype.card_fin] at h1
    rw [affineDim, hspan, h1]
  -- the opposite edge of this face
  obtain ⟨c, hc⟩ := h F hF2
  rw [isCenter_iff] at hc
  have hFpol := hP.of_isFace hFP
  let R : E ≃ᵃ[ℝ] E := AffineEquiv.pointReflection ℝ c
  have hR : ∀ y, R y = c + c - y := fun y => by
    change c - y + c = _
    abel
  have hRF : R.toAffineMap '' F = F := by
    refine Subset.antisymm ?_ fun y hy => ⟨c + c - y, hc y hy, ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      change R y ∈ F
      rw [hR]
      exact hc y hy
    · change R _ = y
      rw [hR, sub_sub_cancel]
  have heF : IsFace F (segment ℝ a (a + w)) :=
    isFace_of_subset haw.2.2 hFP (hFP.convex hP.convex |>.segment_subset haF hawF)
  have hopp : IsFace F (segment ℝ (c + c - (a + w)) (c + c - (a + w) + w)) := by
    have h1 := TopComb.Polytope.isFace_image_of_injective hFpol heF R.toAffineMap R.injective
    rw [hRF, image_segment] at h1
    have h2 : R.toAffineMap a = c + c - (a + w) + w := by
      change R a = _
      rw [hR]
      abel
    rw [h2, show R.toAffineMap (a + w) = c + c - (a + w) from hR _, segment_symm] at h1
    exact h1
  have hoppP : IsFace P (segment ℝ (c + c - (a + w)) (c + c - (a + w) + w)) :=
    Convex.IsFace.trans hP hFP hopp
  have hne : c + c - (a + w) ≠ c + c - (a + w) + w := fun h => hw0 (left_eq_add.1 h)
  have hmem : c + c - (a + w) ∈ {a | a ∈ P.extremePoints ℝ ∧ a + w ∈ neighbors P a} :=
    ⟨mem_extremePoints_of_isFace_segment hoppP hne,
      mem_extremePoints_of_isFace_segment (segment_symm ℝ _ (c + c - (a + w) + w) ▸ hoppP) hne.symm,
      hne.symm, hoppP⟩
  -- it lies over the other end of the edge
  have hq' : q = (2 : ℝ) • π c - π a := by
    refine eq_sub_of_segment_symmetric hqn.2.1 fun r hr => ?_
    obtain ⟨x, hx, hxr⟩ := hqn.2.2.subset hr
    have hxr' : π x = r := hxr
    have h1 : x ∈ F := ⟨hx, by
      change π x ∈ segment ℝ (π a) q
      rwa [hxr']⟩
    have h2 : π (c + c - x) ∈ segment ℝ (π a) q := (hc x h1).2
    rwa [map_sub, map_add, ← two_smul ℝ, hxr'] at h2
  have h1 : ψ (c + c - (a + w)) = ψ q := by
    rw [hq', two_smul, map_sub, map_sub, map_add, map_add, map_add, hψπ _ _ hψ, hψπ _ _ hψ, hψ,
      add_zero]
  rw [hψπ _ _ hψ, ← h1] at hlt'
  exact hlt'.not_ge (hmax hmem hlt'.le)

/-! ### The edge vectors generate the polytope -/

/-- Parallel edges have the same length. -/
theorem eq_or_eq_neg_of_mem_edgeVectors (hP : IsPolytope P)
    (h : ∀ F, IsKFace P 2 F → IsCentrallySymmetric F) {v w : E} (hv : v ∈ edgeVectors P)
    (hw : w ∈ edgeVectors P) (hvw : v ∈ Submodule.span ℝ {w}) : v = w ∨ v = -w := by
  have key : ∀ {v w : E}, v ∈ edgeVectors P → w ∈ edgeVectors P → v ∈ Submodule.span ℝ {w} →
      ∃ c : ℝ, |c| ≤ 1 ∧ w = c • v := by
    intro v w hv hw hvw
    have hv0 := ne_zero_of_mem_edgeVectors hv
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hvw
    have ht : t ≠ 0 := by
      rintro rfl
      exact hv0 (zero_smul ℝ w)
    obtain ⟨x, hx, hxn⟩ := hv
    obtain ⟨χ, hχ⟩ := hxn.2.2 ⟨x, left_mem_segment ℝ _ _⟩
    have h1 : x ∈ {x ∈ P | ∀ y ∈ P, χ y ≤ χ x} := hχ ▸ left_mem_segment ℝ x _
    have h2 : x + t • w ∈ {x ∈ P | ∀ y ∈ P, χ y ≤ χ x} := hχ ▸ right_mem_segment ℝ x _
    have h3 : χ.toLinearMap w = 0 := by
      have h4 := (h1.2 _ h2.1).antisymm (h2.2 _ h1.1)
      rw [map_add, map_smul, smul_eq_mul] at h4
      exact (mul_eq_zero.1 (add_eq_left.1 h4)).resolve_left ht
    obtain ⟨a, ha, haw, hmax⟩ := exists_translate_of_apply_eq_zero hP h hw h3
    have h4 : a ∈ segment ℝ x (x + t • w) := hχ ▸ ⟨ha, hmax⟩
    have h5 : a + w ∈ segment ℝ x (x + t • w) := by
      rw [hχ]
      refine ⟨haw, fun y hy => (hmax y hy).trans_eq ?_⟩
      change χ.toLinearMap a = χ.toLinearMap (a + w)
      rw [map_add, h3, add_zero]
    rw [segment_eq_image'] at h4 h5
    obtain ⟨r, hr, h4⟩ := h4
    obtain ⟨s, hs, h5⟩ := h5
    refine ⟨s - r, abs_le.2 ⟨by linarith [hs.1, hr.2], by linarith [hs.2, hr.1]⟩, ?_⟩
    dsimp only at h4 h5
    calc w = a + w - a := (add_sub_cancel_left a w).symm
      _ = (s - r) • t • w := by
        rw [← h5, ← h4]
        module
  have hv0 := ne_zero_of_mem_edgeVectors hv
  obtain ⟨c, hc, h1⟩ := key hv hw hvw
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact ne_zero_of_mem_edgeVectors hw (h1.trans (zero_smul ℝ v))
  obtain ⟨d, hd, h2⟩ := key hw hv (h1 ▸ Submodule.smul_mem _ _
    (Submodule.mem_span_singleton_self v))
  have h3 : (d * c - 1) • v = 0 := by
    rw [sub_smul, one_smul, mul_smul, ← h1, ← h2, sub_self]
  have h4 : d * c = 1 := sub_eq_zero.1 ((smul_eq_zero.1 h3).resolve_right hv0)
  have h5 : |d| = 1 := by
    refine le_antisymm hd ?_
    have h6 : |d| * |c| = 1 := by rw [← abs_mul, h4, abs_one]
    nlinarith [abs_nonneg c, abs_nonneg d]
  rcases (abs_eq zero_le_one).1 h5 with rfl | rfl
  · exact Or.inl (by rw [h2, one_smul])
  · exact Or.inr (by rw [h2, neg_one_smul])

/-- Two linear forms that are largest at the same point have the same signs on the edge vectors
where both are not zero. -/
private theorem sign_eq_of_forall_le (hP : IsPolytope P)
    (h : ∀ F, IsKFace P 2 F → IsCentrallySymmetric F) {w x : E} (hw : w ∈ edgeVectors P)
    (hx : x ∈ P) {φ ψ : E →ₗ[ℝ] ℝ} (hφ : ∀ y ∈ P, φ y ≤ φ x) (hψ : ∀ y ∈ P, ψ y ≤ ψ x)
    (hφ0 : φ w ≠ 0) (hψ0 : ψ w ≠ 0) : SignType.sign (φ w) = SignType.sign (ψ w) := by
  have key : ∀ {φ ψ : E →ₗ[ℝ] ℝ}, (∀ y ∈ P, φ y ≤ φ x) → (∀ y ∈ P, ψ y ≤ ψ x) → 0 < φ w →
      ψ w < 0 → False := by
    intro φ ψ hφ hψ h1 h2
    obtain ⟨a, ha, haw, hmax⟩ := exists_translate_of_apply_eq_zero hP h hw
      (ψ := (-ψ w) • φ + φ w • ψ) (by
        simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
        ring)
    have h3 := hmax x hx
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at h3
    have h4 := hφ _ haw
    have h5 := hψ a ha
    rw [map_add] at h4
    nlinarith [mul_pos (neg_pos.2 h2) h1]
  rcases lt_or_gt_of_ne hφ0 with h1 | h1 <;> rcases lt_or_gt_of_ne hψ0 with h2 | h2
  · rw [sign_neg h1, sign_neg h2]
  · exact (key hψ hφ h2 h1).elim
  · exact (key hφ hψ h1 h2).elim
  · rw [sign_pos h1, sign_pos h2]

/-- Every vertex is the maximum of a linear form that is not zero on the edge vectors. -/
private theorem exists_generic_max (hP : IsPolytope P) {x : E} (hx : x ∈ P.extremePoints ℝ) :
    ∃ φ : E →ₗ[ℝ] ℝ, (∀ y ∈ P, φ y ≤ φ x) ∧ ∀ w ∈ edgeVectors P, φ w ≠ 0 := by
  obtain ⟨l, hl⟩ := exists_strict_max hP hx
  obtain ⟨φ, hinj, hφ⟩ := exists_generic_perturbation hP l.toLinearMap
  refine ⟨φ, fun y hy => ?_, ?_⟩
  · obtain ⟨u, hu, hmax⟩ := exists_vertex_max hP ⟨x, hx.1⟩ (LinearMap.toContinuousLinearMap φ)
    refine (hmax y hy).trans ?_
    by_cases hux : u = x
    · rw [hux]
      rfl
    · exact (hφ u hu x hx (hl u hu.1 hux)).le
  · rintro w ⟨a, ha, haw⟩ h0
    refine haw.2.1 (hinj haw.1 ha ?_)
    rw [map_add, h0, add_zero]

/-- **Polytopes with centrally symmetric faces of dimension two are zonotopes** (G. M. Ziegler,
*Lectures on Polytopes*, p. 200). -/
theorem exists_zonotope_eq_of_two_faces (hP : IsPolytope P) (hne : P.Nonempty)
    (h : ∀ F, IsKFace P 2 F → IsCentrallySymmetric F) :
    ∃ (m : ℕ) (v : Fin m → E) (z : E), IsSimpleFamily ℝ v ∧ P = zonotopeCell v z 0 := by
  classical
  -- one edge vector for every class of parallel edges
  obtain ⟨φ₀, -, hφ₀⟩ := exists_generic_max hP (exists_vertex_max hP hne 0).choose_spec.1
  let D := {w // w ∈ edgeVectors P ∧ 0 < φ₀ w}
  have hDfin : Finite D := ((finite_edgeVectors hP).subset
    (show {w | w ∈ edgeVectors P ∧ 0 < φ₀ w} ⊆ edgeVectors P from fun w hw => hw.1)).to_subtype
  have := Fintype.ofFinite D
  have hDpar : ∀ i j : D, (j : E) ∈ Submodule.span ℝ {(i : E)} → j = i := by
    intro i j hij
    rcases eq_or_eq_neg_of_mem_edgeVectors hP h j.2.1 i.2.1 hij with h1 | h1
    · exact Subtype.ext h1
    · have h2 := j.2.2
      rw [h1, map_neg] at h2
      linarith [i.2.2]
  have hDex : ∀ w ∈ edgeVectors P, ∃ i : D, w = i ∨ w = -(i : E) := by
    intro w hw
    rcases lt_or_gt_of_ne (hφ₀ w hw) with h1 | h1
    · exact ⟨⟨-w, neg_mem_edgeVectors hw, by rw [map_neg]; linarith⟩, Or.inr (neg_neg w).symm⟩
    · exact ⟨⟨w, hw, h1⟩, Or.inl rfl⟩
  let u : D → E := fun i => (2⁻¹ : ℝ) • (i : E)
  -- the vertex of the zonotope for a linear form
  let Y : (E →ₗ[ℝ] ℝ) → E := fun φ => ∑ i : D, (SignType.sign (φ i) : ℝ) • u i
  have hY : ∀ {x : E} {φ ψ : E →ₗ[ℝ] ℝ}, x ∈ P → (∀ y ∈ P, φ y ≤ φ x) → (∀ y ∈ P, ψ y ≤ ψ x) →
      (∀ w ∈ edgeVectors P, φ w ≠ 0) → (∀ w ∈ edgeVectors P, ψ w ≠ 0) → Y φ = Y ψ := by
    intro x φ ψ hx hφ hψ hφ0 hψ0
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sign_eq_of_forall_le hP h i.2.1 hx hφ hψ (hφ0 _ i.2.1) (hψ0 _ i.2.1)]
  choose! Φ hΦ hΦ0 using fun x (hx : x ∈ P.extremePoints ℝ) => exists_generic_max hP hx
  -- the difference does not change along an edge
  have hstep : ∀ x ∈ P.extremePoints ℝ, ∀ y ∈ neighbors P x, y - Y (Φ y) = x - Y (Φ x) := by
    intro x hx y hy
    have hw : y - x ∈ edgeVectors P := ⟨x, hx, by rwa [add_sub_cancel]⟩
    obtain ⟨χ, hχ⟩ := hy.2.2 ⟨x, left_mem_segment ℝ _ _⟩
    have hxF : x ∈ {x ∈ P | ∀ y ∈ P, χ y ≤ χ x} := hχ ▸ left_mem_segment ℝ x y
    have hyF : y ∈ {x ∈ P | ∀ y ∈ P, χ y ≤ χ x} := hχ ▸ right_mem_segment ℝ x y
    obtain ⟨i, hi⟩ := hDex _ hw
    -- the other edge vectors have the same signs
    have hj : ∀ j : D, j ≠ i → SignType.sign (Φ y j) = SignType.sign (Φ x j) := by
      intro j hji
      have hχj : χ.toLinearMap j ≠ 0 := by
        intro h0
        obtain ⟨a, ha, haw, hmax⟩ := exists_translate_of_apply_eq_zero hP h j.2.1 h0
        have h4 : a ∈ segment ℝ x y := hχ ▸ ⟨ha, hmax⟩
        have h5 : a + j ∈ segment ℝ x y := by
          rw [hχ]
          refine ⟨haw, fun y hy => (hmax y hy).trans_eq ?_⟩
          change χ.toLinearMap a = χ.toLinearMap (a + j)
          rw [map_add, h0, add_zero]
        rw [segment_eq_image'] at h4 h5
        obtain ⟨r, -, h4⟩ := h4
        obtain ⟨s, -, h5⟩ := h5
        dsimp only at h4 h5
        have h6 : (j : E) = (s - r) • (y - x) := by
          calc (j : E) = a + j - a := (add_sub_cancel_left a _).symm
            _ = (s - r) • (y - x) := by
              rw [← h5, ← h4]
              module
        refine hji (hDpar i j ?_)
        rw [h6]
        refine Submodule.smul_mem _ _ ?_
        rcases hi with hi | hi <;> rw [hi]
        · exact Submodule.mem_span_singleton_self _
        · exact neg_mem (Submodule.mem_span_singleton_self _)
      rw [sign_eq_of_forall_le hP h j.2.1 hy.1.1 (hΦ y hy.1) (ψ := χ.toLinearMap) hyF.2
        (hΦ0 y hy.1 _ j.2.1) hχj, sign_eq_of_forall_le hP h j.2.1 hx.1 (hΦ x hx)
        (ψ := χ.toLinearMap) hxF.2 (hΦ0 x hx _ j.2.1) hχj]
    have h1 : 0 < Φ y (y - x) := by
      refine lt_of_le_of_ne ?_ (hΦ0 y hy.1 _ hw).symm
      rw [map_sub]
      linarith [hΦ y hy.1 x hx.1]
    have h2 : Φ x (y - x) < 0 := by
      refine lt_of_le_of_ne ?_ (hΦ0 x hx _ hw)
      rw [map_sub]
      linarith [hΦ x hx y hy.1.1]
    have h3 : Y (Φ y) - Y (Φ x) = y - x := by
      change ∑ i : D, _ - ∑ i : D, _ = _
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i (fun j _ hji => by
        rw [hj j hji, sub_self]) fun h => absurd (Finset.mem_univ i) h]
      rcases hi with hi | hi
      · rw [hi] at h1 h2 ⊢
        rw [sign_pos h1, sign_neg h2, SignType.coe_one, SignType.coe_neg_one]
        module
      · rw [hi, map_neg] at h1 h2
        rw [hi, sign_neg (neg_pos.1 h1), sign_pos (neg_lt_zero.1 h2), SignType.coe_one,
          SignType.coe_neg_one]
        module
    rw [sub_eq_sub_iff_sub_eq_sub, h3]
  -- so it is constant
  obtain ⟨x₀, hx₀, -⟩ := exists_vertex_max hP hne 0
  set z := x₀ - Y (Φ x₀) with hz
  have hconst : ∀ x ∈ P.extremePoints ℝ, x = z + Y (Φ x) := by
    intro x hx
    obtain ⟨p⟩ := (connected_graph hP hne).preconnected ⟨x₀, hx₀⟩ ⟨x, hx⟩
    have key : ∀ {a b : P.extremePoints ℝ}, (graph P).Walk a b →
        (b : E) - Y (Φ b) = a - Y (Φ a) := by
      intro a b p
      induction p with
      | nil => rfl
      | @cons a b c hab _ ih =>
        exact ih.trans (hstep a a.2 b ⟨b.2, fun h => hab.1 (Subtype.ext h.symm), hab.2⟩)
    rw [hz, ← key p, sub_add_cancel]
  have hu0 : ∀ i : D, u i ≠ 0 := fun i =>
    smul_ne_zero (by norm_num) (ne_zero_of_mem_edgeVectors i.2.1)
  have hZ : IsPolytope (zonotopeCell u z 0) := isPolytope_zonotopeCell u z 0
  have hPZ : P = zonotopeCell u z 0 := by
    refine Subset.antisymm ?_ ?_
    · rw [hP.convexHull_extremePoints]
      refine convexHull_min (fun x hx => ?_) hZ.convex
      rw [hconst x hx]
      exact zonotopeCell_subset_zonotope u z _
        (center_mem_zonotopeCell u z fun i => SignType.sign (Φ x i))
    · rw [hZ.convexHull_extremePoints]
      refine convexHull_min (fun y hy => ?_) hP.convex
      obtain ⟨σ, ⟨φ, hφ, rfl⟩, rfl⟩ := (bijOn_regions_extremePoints hu0 z).surjOn hy
      have hφu : ∀ i : D, φ (u i) = 2⁻¹ * φ i := fun i => by
        change φ ((2⁻¹ : ℝ) • (i : E)) = _
        rw [map_smul, smul_eq_mul]
      have hφi : ∀ i : D, φ i ≠ 0 := fun i h0 => hφ i (by
        change φ (u i) = 0
        rw [hφu, h0, mul_zero])
      have hφ0 : ∀ w ∈ edgeVectors P, φ w ≠ 0 := fun w hw => by
        obtain ⟨i, rfl | rfl⟩ := hDex w hw
        · exact hφi i
        · rw [map_neg, neg_ne_zero]
          exact hφi i
      obtain ⟨x, hx, hmax⟩ := exists_vertex_max hP hne (LinearMap.toContinuousLinearMap φ)
      have h1 : signedSum u z (fun i => SignType.sign (centralForms (evalForms u) i φ)) =
          z + Y φ := by
        refine congrArg (z + ·) (Finset.sum_congr rfl fun i _ => ?_)
        have h2 : centralForms (evalForms u) i φ = 2⁻¹ * φ i := hφu i
        beta_reduce
        rw [h2, sign_mul, sign_pos (by norm_num : (0 : ℝ) < 2⁻¹), one_mul]
      rw [h1, hY (φ := φ) hx.1 hmax (hΦ x hx) hφ0 (hΦ0 x hx), ← hconst x hx]
      exact hx.1
  obtain ⟨m, v, -, hv, hv'⟩ := exists_isSimpleFamily_zonotope_eq u z
  exact ⟨m, v, z, hv, hPZ.trans hv'⟩

/-- **A nonempty polytope is a zonotope if and only if all its faces of dimension two are centrally
symmetric** (G. M. Ziegler, *Lectures on Polytopes*, p. 200). -/
theorem isZonotope_iff_two_faces (hP : IsPolytope P) (hne : P.Nonempty) :
    (∃ (m : ℕ) (v : Fin m → E) (z : E), P = zonotopeCell v z 0) ↔
      ∀ F, IsKFace P 2 F → IsCentrallySymmetric F := by
  constructor
  · rintro ⟨m, v, z, rfl⟩ F hF
    obtain ⟨X, -, rfl⟩ := (isFace_zonotope_iff hF.2.1).1 hF.1
    exact ⟨_, isCenter_iff.2 fun x hx => by
      rw [← two_smul ℝ]
      exact sub_mem_zonotopeCell hx⟩
  · intro h
    obtain ⟨m, v, z, -, h1⟩ := exists_zonotope_eq_of_two_faces hP hne h
    exact ⟨m, v, z, h1⟩

end TopComb.Polytopes
