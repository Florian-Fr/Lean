module

public import TopComb.Polytopes.CappedPolytopes
public import TopComb.Polytopes.ConnectedSums
public import TopComb.Polytopes.ProductFaces
public import TopComb.Subdivisions.Representation

/-!
# Connected sums of two simplices are capped prisms

* `TopComb.Polytopes.exists_projectiveMap_truncated_simplex`: if a vertex is cut off from a simplex,
  a projective map sends the rest to the prism `[0, 1] × D` over a simplex `D`, and the section to
  the base `{0} × D`.
* `TopComb.Polytopes.IsSimplex.exists_eq_pyramid`: a simplex is a pyramid over each of its facets.
* `TopComb.Polytopes.IsConnectedSum.nonempty_orderIso_cappedPrism`: **a connected sum of two
  simplices of dimension `d` has the face lattice of a capped prism**, the convex hull of a prism
  over a simplex of dimension `d - 1` and a point beyond its base.

In homogeneous coordinates the lines through the vertex that is cut off are the lines in the
direction of the height of the prism.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Example 8.41.
-/

public section

open Set Convex TopComb.Polytope

namespace TopComb.Polytopes

variable {E E' V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {P F S : Set E} {Q : Set E'} {D : Set V} {v : E'} {f : E' →ₗ[ℝ] ℝ} {c : ℝ}

omit [FiniteDimensional ℝ E] in
/-- The points of the convex hull of finitely many points in homogeneous coordinates. -/
theorem mem_convexHull_range_iff_prod_one {ι : Type*} [Fintype ι] (b : ι → E) {x : E} :
    x ∈ convexHull ℝ (range b) ↔
      ∃ a : ι → ℝ, (∀ i, 0 ≤ a i) ∧ ∑ i, a i • (b i, (1 : ℝ)) = (x, 1) := by
  have h1 : ∀ a : ι → ℝ, ∑ i, a i • (b i, (1 : ℝ)) = (∑ i, a i • b i, ∑ i, a i) := fun a => by
    ext <;> simp [Prod.fst_sum, Prod.snd_sum]
  constructor
  · intro hx
    obtain ⟨a, h2, h3, h4⟩ := Subdivisions.mem_convexHull_range_iff.1 hx
    exact ⟨a, h2, by rw [h1, h3, h4]⟩
  · rintro ⟨a, h2, h3⟩
    rw [h1, Prod.mk.injEq] at h3
    exact Subdivisions.mem_convexHull_range_iff.2 ⟨a, h2, h3.2, h3.1⟩

/-- Affinely independent points are linearly independent in homogeneous coordinates. -/
private theorem linearIndependent_prod_one {ι X : Type*} [Fintype ι] [AddCommGroup X] [Module ℝ X]
    {b : ι → X} (hb : AffineIndependent ℝ b) : LinearIndependent ℝ fun i => (b i, (1 : ℝ)) := by
  refine Fintype.linearIndependent_iff.2 fun g hg i => ?_
  refine affineIndependent_iff.1 hb Finset.univ g ?_ ?_ i (Finset.mem_univ i)
  · simpa [Prod.snd_sum] using congrArg Prod.snd hg
  · simpa [Prod.fst_sum] using congrArg Prod.fst hg

/-- A linear map with given values on a linearly independent family. -/
private theorem exists_linearMap_apply_eq {ι X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] {u : ι → X} (hu : LinearIndependent ℝ u) (w : ι → Y) :
    ∃ T : X →ₗ[ℝ] Y, ∀ i, T (u i) = w i := by
  obtain ⟨T, hT⟩ := ((Module.Basis.span hu).constr ℝ w).exists_extend
  refine ⟨T, fun i => ?_⟩
  have h1 := LinearMap.congr_fun hT (Module.Basis.span hu i)
  rwa [Module.Basis.constr_basis, LinearMap.comp_apply, Submodule.subtype_apply,
    Module.Basis.span_apply] at h1

omit [FiniteDimensional ℝ E'] [FiniteDimensional ℝ V] in
/-- The linear map on homogeneous coordinates that sends the point `b none` to the direction of the
height of the prism and `b (some i)` to a multiple of the vertex `(1, p i)`. -/
private theorem exists_linearMap_prism {ι : Type*} [Fintype ι] {b : Option ι → E'} (p : ι → V)
    (hbA : AffineIndependent ℝ b) (ν : ι → ℝ) :
    ∃ T : E' × ℝ →ₗ[ℝ] (ℝ × V) × ℝ,
      ∀ a : Option ι → ℝ, T (∑ o, a o • (b o, (1 : ℝ))) =
        ((∑ i, a (some i) * ν i - a none, ∑ i, (a (some i) * ν i) • p i),
          ∑ i, a (some i) * ν i) := by
  have hu : LinearIndependent ℝ fun o => (b o, (1 : ℝ)) :=
    linearIndependent_prod_one hbA
  obtain ⟨T, hTu⟩ := exists_linearMap_apply_eq hu
    fun o => o.elim (((-1 : ℝ), (0 : V)), (0 : ℝ)) fun i => ((ν i, ν i • p i), ν i)
  refine ⟨T, fun a => ?_⟩
  rw [map_sum, Fintype.sum_option, map_smul, hTu]
  simp only [map_smul, hTu, Option.elim]
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · simp [Prod.fst_sum, sub_eq_neg_add]
  · simp [Prod.fst_sum, Prod.snd_sum, smul_smul]
  · simp [Prod.snd_sum]

omit [FiniteDimensional ℝ E'] [FiniteDimensional ℝ V] in
/-- The linear map of the prism separates the points of the affine hull. -/
private theorem eq_of_linearMap_prism {ι : Type*} [Fintype ι] {b : Option ι → E'} {p : ι → V}
    (hpA : AffineIndependent ℝ p) {ν : ι → ℝ} (hν : ∀ i, 0 < ν i)
    {T : E' × ℝ →ₗ[ℝ] (ℝ × V) × ℝ} (hTsum : ∀ a : Option ι → ℝ,
      T (∑ o, a o • (b o, (1 : ℝ))) =
        ((∑ i, a (some i) * ν i - a none, ∑ i, (a (some i) * ν i) • p i),
          ∑ i, a (some i) * ν i))
    {a a' : Option ι → ℝ} {x y : E'} (hax : ∑ o, a o • (b o, (1 : ℝ)) = (x, 1))
    (hay : ∑ o, a' o • (b o, (1 : ℝ)) = (y, 1)) {r : ℝ} (hxy : T (x, 1) = r • T (y, 1)) :
    x = y := by
  have h0 : ∑ o, (a o - r * a' o) • (b o, (1 : ℝ)) = (x, 1) - r • (y, 1) := by
    rw [← hax, ← hay, Finset.smul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun o _ => by rw [sub_smul, mul_smul]
  have h1 : T (∑ o, (a o - r * a' o) • (b o, (1 : ℝ))) = 0 := by
    rw [h0, map_sub, map_smul, hxy, sub_self]
  rw [hTsum, Prod.mk_eq_zero, Prod.mk_eq_zero] at h1
  obtain ⟨⟨h3, h4⟩, h2⟩ := h1
  have hu : LinearIndependent ℝ fun i => (p i, (1 : ℝ)) :=
    linearIndependent_prod_one hpA
  have h5 := Fintype.linearIndependent_iff.1 hu
    (fun i => (a (some i) - r * a' (some i)) * ν i) (by
      ext
      · simpa [Prod.fst_sum] using h4
      · simpa [Prod.snd_sum] using h2)
  have h6 : ∀ o, a o - r * a' o = 0 := by
    rintro (_ | i)
    · linarith
    · exact (mul_eq_zero.1 (h5 i)).resolve_right (hν i).ne'
  have h7 : (x, (1 : ℝ)) = r • (y, (1 : ℝ)) := by
    rw [← hax, ← hay, Finset.smul_sum]
    exact Finset.sum_congr rfl fun o _ => by rw [smul_smul, sub_eq_zero.1 (h6 o)]
  have h8 : (1 : ℝ) = r := by simpa using congrArg Prod.snd h7
  have h9 := congrArg Prod.fst h7
  rwa [← h8, one_smul] at h9

omit [FiniteDimensional ℝ E'] [FiniteDimensional ℝ V] in
/-- The projective map for a simplex with the vertices `b o`, where `b none` is cut off. -/
private theorem exists_projectiveMap_of_family {ι : Type*} [Fintype ι] {b : Option ι → E'}
    {p : ι → V} (hbA : AffineIndependent ℝ b) (hpA : AffineIndependent ℝ p)
    (hQb : Q = convexHull ℝ (range b)) (hDp : D = convexHull ℝ (range p)) (hv : f (b none) < c)
    (hb : ∀ i, c < f (b (some i))) :
    ∃ T : E' × ℝ →ₗ[ℝ] (ℝ × V) × ℝ, upperPart Q f c ⊆ projectiveDomain T ∧
      InjOn (projectiveMap T) (upperPart Q f c) ∧
      projectiveMap T '' upperPart Q f c = Icc (0 : ℝ) 1 ×ˢ D ∧
      projectiveMap T '' {x ∈ Q | f x = c} = {(0 : ℝ)} ×ˢ D := by
  set κ := c - f (b none) with hκ
  have hκ0 : 0 < κ := sub_pos.2 hv
  set ν : ι → ℝ := fun i => (f (b (some i)) - c) / κ with hνd
  have hν : ∀ i, 0 < ν i := fun i => div_pos (sub_pos.2 (hb i)) hκ0
  obtain ⟨T, hTsum⟩ := exists_linearMap_prism p hbA ν
  -- the first coordinate is given by the functional
  have hf : ∀ (a : Option (ι) → ℝ) (x : E'), ∑ o, a o • (b o, (1 : ℝ)) = (x, 1) →
      ∑ i, a (some i) * ν i - a none = (f x - c) / κ ∧ a none + ∑ i, a (some i) = 1 := by
    intro a x hx
    rw [Fintype.sum_option] at hx
    have h1 := congrArg Prod.fst hx
    have h2 := congrArg Prod.snd hx
    simp only [Prod.smul_mk, smul_eq_mul, mul_one, Prod.fst_add, Prod.snd_add, Prod.fst_sum,
      Prod.snd_sum] at h1 h2
    refine ⟨?_, h2⟩
    rw [eq_div_iff hκ0.ne', ← h1, map_add, map_sum, map_smul, sub_mul, Finset.sum_mul]
    have h3 : ∀ i, a (some i) * ν i * κ = a (some i) * f (b (some i)) - a (some i) * c := by
      intro i
      rw [mul_assoc, div_mul_cancel₀ _ hκ0.ne', mul_sub]
    simp only [h3, Finset.sum_sub_distrib, ← Finset.sum_mul, map_smul, smul_eq_mul]
    rw [hκ]
    linear_combination (-c) * h2
  have hU : ∀ x ∈ upperPart Q f c, ∃ a : Option (ι) → ℝ, (∀ o, 0 ≤ a o) ∧
      ∑ o, a o • (b o, (1 : ℝ)) = (x, 1) ∧ 0 < ∑ i, a (some i) * ν i := by
    rintro x ⟨hx, hxc⟩
    rw [hQb] at hx
    obtain ⟨a, ha, hax⟩ := (mem_convexHull_range_iff_prod_one b).1 hx
    obtain ⟨h1, h2⟩ := hf a x hax
    have h3 : 0 ≤ (f x - c) / κ := div_nonneg (sub_nonneg.2 hxc) hκ0.le
    have h4 : ∀ i ∈ Finset.univ, 0 ≤ a (some i) * ν i := fun i _ => mul_nonneg (ha _) (hν i).le
    refine ⟨a, ha, hax, (Finset.sum_nonneg h4).lt_of_ne fun h5 => ?_⟩
    have h6 := (Finset.sum_eq_zero_iff_of_nonneg h4).1 h5.symm
    have h7 : ∑ i, a (some i) = 0 := Finset.sum_eq_zero fun i hi =>
      (mul_eq_zero.1 (h6 i hi)).resolve_right (hν i).ne'
    have := ha none
    linarith
  -- the values of the projective map
  have hval : ∀ (a : Option (ι) → ℝ) (x : E'), ∑ o, a o • (b o, (1 : ℝ)) = (x, 1) →
      0 < ∑ i, a (some i) * ν i → projectiveDenom T x = ∑ i, a (some i) * ν i ∧
      projectiveMap T x = ((∑ i, a (some i) * ν i)⁻¹ * ((f x - c) / κ),
        (∑ i, a (some i) * ν i)⁻¹ • ∑ i, (a (some i) * ν i) • p i) := by
    intro a x hx h0
    have h1 := hTsum a
    rw [hx, (hf a x hx).1] at h1
    have h2 : projectiveDenom T x = ∑ i, a (some i) * ν i := by rw [projectiveDenom_apply, h1]
    refine ⟨h2, ?_⟩
    rw [projectiveMap, h2, h1]
    rfl
  have hdom : upperPart Q f c ⊆ projectiveDomain T := by
    intro x hx
    obtain ⟨a, -, hax, h0⟩ := hU x hx
    rw [mem_projectiveDomain, (hval a x hax h0).1]
    exact h0
  have hinj : InjOn (projectiveMap T) (upperPart Q f c) := by
    intro x hx y hy hxy
    obtain ⟨a, -, hax, -⟩ := hU x hx
    obtain ⟨a', -, hay, -⟩ := hU y hy
    refine eq_of_linearMap_prism hpA hν hTsum hax hay
      (r := projectiveDenom T x / projectiveDenom T y) ?_
    rw [map_prod_one (hdom hx).ne', map_prod_one (hdom hy).ne', hxy, smul_smul,
      div_mul_cancel₀ _ (hdom hy).ne']
  have himg : projectiveMap T '' upperPart Q f c = Icc (0 : ℝ) 1 ×ˢ D := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨a, ha, hax, h0⟩ := hU x hx
      have h1 := (hf a x hax).1
      have h2 : 0 ≤ (f x - c) / κ := div_nonneg (sub_nonneg.2 hx.2) hκ0.le
      rw [(hval a x hax h0).2]
      refine ⟨⟨mul_nonneg (inv_nonneg.2 h0.le) h2, ?_⟩, ?_⟩
      · change _ * _ ≤ (1 : ℝ)
        rw [← div_eq_inv_mul, div_le_one h0, ← h1]
        exact sub_le_self _ (ha none)
      · rw [hDp, mem_convexHull_range_iff_prod_one]
        refine ⟨fun i => (∑ i, a (some i) * ν i)⁻¹ * (a (some i) * ν i),
          fun i => mul_nonneg (inv_nonneg.2 h0.le) (mul_nonneg (ha _) (hν i).le), ?_⟩
        ext
        · simp [Prod.fst_sum, Finset.smul_sum, smul_smul]
        · simp [Prod.snd_sum, ← Finset.mul_sum, inv_mul_cancel₀ h0.ne']
    · rintro ⟨t, y⟩ ⟨⟨ht0, ht1⟩, hy⟩
      change (0 : ℝ) ≤ t at ht0
      change t ≤ (1 : ℝ) at ht1
      change y ∈ D at hy
      rw [hDp, mem_convexHull_range_iff_prod_one] at hy
      obtain ⟨ρ, hρ, hρy⟩ := hy
      have h1 : ∑ i, ρ i = 1 := by simpa [Prod.snd_sum] using congrArg Prod.snd hρy
      have h2 : ∑ i, ρ i • p i = y := by simpa [Prod.fst_sum] using congrArg Prod.fst hρy
      let a' : Option (ι) → ℝ := fun o => o.elim (1 - t) fun i => ρ i / ν i
      have ha' : ∀ o, 0 ≤ a' o := by
        rintro (_ | i)
        · exact sub_nonneg.2 ht1
        · exact div_nonneg (hρ i) (hν i).le
      have h3 : ∀ i, a' (some i) * ν i = ρ i := fun i => div_mul_cancel₀ _ (hν i).ne'
      set R := ∑ o, a' o with hR
      have hR0 : 0 < R := by
        refine (Finset.sum_nonneg fun o _ => ha' o).lt_of_ne fun h4 => ?_
        have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun o _ => ha' o).1 h4.symm
        refine one_ne_zero (h1.symm.trans (Finset.sum_eq_zero fun i _ => ?_))
        rw [← h3 i, h5 _ (Finset.mem_univ _), zero_mul]
      let a : Option (ι) → ℝ := fun o => R⁻¹ * a' o
      have ha : ∀ o, 0 ≤ a o := fun o => mul_nonneg (inv_nonneg.2 hR0.le) (ha' o)
      have hax : ∑ o, a o • (b o, (1 : ℝ)) = (∑ o, a o • b o, 1) := by
        ext
        · simp [Prod.fst_sum]
        · have : ∑ o, a o = 1 := by rw [← Finset.mul_sum, ← hR, inv_mul_cancel₀ hR0.ne']
          simpa [Prod.snd_sum] using this
      have h4 : ∀ i, a (some i) * ν i = R⁻¹ * ρ i := fun i => by
        rw [← h3 i]
        exact mul_assoc _ _ _
      have h5 : ∑ i, a (some i) * ν i = R⁻¹ := by
        simp_rw [h4]
        rw [← Finset.mul_sum, h1, mul_one]
      have h6 := (hf a _ hax).1
      have h7 : (f (∑ o, a o • b o) - c) / κ = R⁻¹ * t := by
        rw [← h6, h5]
        change R⁻¹ - R⁻¹ * (1 - t) = _
        ring
      have h8 := (hval a _ hax (h5 ▸ inv_pos.2 hR0)).2
      refine ⟨∑ o, a o • b o, ⟨?_, ?_⟩, ?_⟩
      · rw [hQb]
        exact (mem_convexHull_range_iff_prod_one b).2 ⟨a, ha, hax⟩
      · change c ≤ _
        have h9 : 0 ≤ (f (∑ o, a o • b o) - c) / κ :=
          h7 ▸ mul_nonneg (inv_nonneg.2 hR0.le) ht0
        have h10 := mul_nonneg h9 hκ0.le
        rw [div_mul_cancel₀ _ hκ0.ne'] at h10
        exact sub_nonneg.1 h10
      · rw [h8, h5, h7, inv_inv, mul_inv_cancel_left₀ hR0.ne']
        simp_rw [h4, mul_smul]
        rw [← Finset.smul_sum, h2, smul_inv_smul₀ hR0.ne']
  refine ⟨T, hdom, hinj, himg, ?_⟩
  -- the section is the part with the first coordinate zero
  have h1 : ∀ x ∈ upperPart Q f c, (projectiveMap T x).1 = 0 ↔ f x = c := by
    intro x hx
    obtain ⟨a, -, hax, h0⟩ := hU x hx
    rw [(hval a x hax h0).2]
    change _ * _ = (0 : ℝ) ↔ _
    rw [mul_eq_zero, or_iff_right (inv_ne_zero h0.ne'), div_eq_zero_iff, or_iff_left hκ0.ne',
      sub_eq_zero]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x, ⟨hx, hxc⟩, rfl⟩
    have hx' : x ∈ upperPart Q f c := ⟨hx, hxc.ge⟩
    exact ⟨(h1 x hx').2 hxc, (himg ▸ mem_image_of_mem _ hx' : _ ∈ Icc (0 : ℝ) 1 ×ˢ D).2⟩
  · rintro ⟨t, y⟩ ⟨ht, hy⟩
    obtain rfl : t = 0 := ht
    obtain ⟨x, hx, hxy⟩ := himg.ge
      (show ((0 : ℝ), y) ∈ Icc (0 : ℝ) 1 ×ˢ D from ⟨⟨le_rfl, zero_le_one⟩, hy⟩)
    exact ⟨x, ⟨hx.1, (h1 x hx).1 (by rw [hxy])⟩, hxy⟩

omit [FiniteDimensional ℝ E'] [FiniteDimensional ℝ V] in
/-- **A simplex without the neighbourhood of a vertex is a projective prism.** If the vertex `v` is
cut off from the simplex `Q`, then a projective map, defined and injective on the rest, sends it
to the prism `[0, 1] × D` over any simplex `D` with one vertex less than `Q`, and the
section to the base `{0} × D`. -/
theorem exists_projectiveMap_truncated_simplex (hQ : IsSimplex Q) (h : IsCutOff Q v f c)
    (hD : IsSimplex D) (hdim : faceRank D + 1 = faceRank Q) :
    ∃ T : E' × ℝ →ₗ[ℝ] (ℝ × V) × ℝ, upperPart Q f c ⊆ projectiveDomain T ∧
      InjOn (projectiveMap T) (upperPart Q f c) ∧
      projectiveMap T '' upperPart Q f c = Icc (0 : ℝ) 1 ×ˢ D ∧
      projectiveMap T '' {x ∈ Q | f x = c} = {(0 : ℝ)} ×ˢ D := by
  classical
  -- the vertices of the two simplices
  have hfin := IsPolytope.extremePoints_finite hQ.isPolytope
  have hcD : (D.extremePoints ℝ).ncard = faceRank D :=
    (isSimplex_iff_ncard_extremePoints hD.isPolytope).1 hD
  have hcQ : (Q.extremePoints ℝ \ {v}).ncard = faceRank D := by
    rw [ncard_sdiff_singleton_of_mem h.mem_extremePoints,
      (isSimplex_iff_ncard_extremePoints hQ.isPolytope).1 hQ]
    omega
  have := (hfin.subset (sdiff_subset (t := {v}))).to_subtype
  have := (IsPolytope.extremePoints_finite hD.isPolytope).to_subtype
  let eQ := Finite.equivFinOfCardEq hcQ
  let eD := Finite.equivFinOfCardEq hcD
  let b : Option (Fin (faceRank D)) → E' := fun o => o.elim v fun i => (eQ.symm i).1
  let p : Fin (faceRank D) → V := fun i => (eD.symm i).1
  have hb : range b = Q.extremePoints ℝ := by
    have h1 : range b = {v} ∪ range (Subtype.val ∘ eQ.symm) := by
      ext x
      simp only [mem_range, Option.exists, singleton_union, mem_insert_iff, b, Option.elim,
        Function.comp_apply, eq_comm (a := x)]
    rw [h1]
    clear h1
    rw [eQ.symm.surjective.range_comp, Subtype.range_coe, union_sdiff_cancel
      (singleton_subset_iff.2 h.mem_extremePoints)]
  have hp : range p = D.extremePoints ℝ := by
    change range (Subtype.val ∘ eD.symm) = _
    rw [eD.symm.surjective.range_comp, Subtype.range_coe]
  have hbi : Function.Injective b := by
    rintro (_ | i) (_ | j) hij
    · rfl
    · exact absurd hij.symm (eQ.symm j).2.2
    · exact absurd hij (eQ.symm i).2.2
    · exact congrArg some (eQ.symm.injective (Subtype.ext hij))
  have hpi : Function.Injective p := Subtype.val_injective.comp eD.symm.injective
  have hbA : AffineIndependent ℝ b := by
    refine AffineIndependent.of_set_of_injective ?_ hbi
    rw [hb]
    exact hQ.2
  have hpA : AffineIndependent ℝ p := by
    refine AffineIndependent.of_set_of_injective ?_ hpi
    rw [hp]
    exact hD.2
  have hQb : Q = convexHull ℝ (range b) := by
    rw [hb]
    exact hQ.isPolytope.convexHull_extremePoints
  have hDp : D = convexHull ℝ (range p) := by
    rw [hp]
    exact hD.isPolytope.convexHull_extremePoints
  exact exists_projectiveMap_of_family hbA hpA hQb hDp h.lt
    fun i => h.gt _ (eQ.symm i).2.1 (eQ.symm i).2.2

omit [FiniteDimensional ℝ E] in
/-- **A simplex is a pyramid over each of its facets.** -/
theorem IsSimplex.exists_eq_pyramid (hP : IsSimplex P) (hF : IsFacet P F) :
    ∃ x, P = pyramid F x := by
  have hFs := hP.of_isFace hF.1
  have h1 := (isSimplex_iff_ncard_extremePoints hP.isPolytope).1 hP
  have h2 := (isSimplex_iff_ncard_extremePoints hFs.isPolytope).1 hFs
  have h3 : F.extremePoints ℝ ⊆ P.extremePoints ℝ := fun x hx =>
    ((mem_extremePoints_face hF.1).1 hx).1
  have h4 : faceRank P = faceRank F + 1 := by
    rw [faceRank_of_nonempty hF.2.1, faceRank_of_nonempty (hF.2.1.mono hF.1.subset), hF.2.2.2]
  have hfin := IsPolytope.extremePoints_finite hP.isPolytope
  have h5 : (P.extremePoints ℝ \ F.extremePoints ℝ).ncard = 1 := by
    rw [ncard_sdiff h3 (hfin.subset h3)]
    omega
  obtain ⟨x, hx⟩ := ncard_eq_one.1 h5
  refine ⟨x, ?_⟩
  have h6 := hP.isPolytope.convexHull_extremePoints
  rw [← union_sdiff_cancel h3, hx, ← convexHull_convexHull_union_left,
    ← hFs.isPolytope.convexHull_extremePoints] at h6
  rw [pyramid_eq_convexHull_union]
  exact h6

/-- **A connected sum of two simplices is combinatorially a capped prism.** Let `P` and `Q` be
simplices of the same dimension `d`, and let `S` be a connected sum. For every simplex `D` of
dimension `d - 1` and every point `a` beyond the base `{0} × D` of the prism `[0, 1] × D` the
polytope `S` has the face lattice of the convex hull of the prism and `a`. -/
theorem IsConnectedSum.nonempty_orderIso_cappedPrism (h : IsConnectedSum P F Q v S)
    (hP : IsSimplex P) (hQ : IsSimplex Q) (hdim : affineDim P = affineDim Q) (hD : IsSimplex D)
    (hDd : faceRank D = affineDim P) {a : ℝ × V}
    (ha : IsBeyond (Icc (0 : ℝ) 1 ×ˢ D) ({(0 : ℝ)} ×ˢ D) a) :
    Nonempty (FaceLattice S ≃o FaceLattice (convexHull ℝ (insert a (Icc (0 : ℝ) 1 ×ˢ D)))) := by
  obtain ⟨f, c, T, h0, h1, h2, h3, h4, rfl⟩ := h
  obtain ⟨x, rfl⟩ := hP.exists_eq_pyramid h4.left
  have hd : 1 ≤ affineDim Q := hdim ▸ h4.left.affineDim_pos
  have hU := isPolytope_upperPart hQ.isPolytope f c
  have hV := h0.isFacet_level hQ.isPolytope hd
  obtain ⟨T', h5, h6, h7, h8⟩ := exists_projectiveMap_truncated_simplex hQ h0 hD (by
    rw [hDd, faceRank_of_nonempty (nonempty_of_affineDim_pos hd), hdim])
  have hF' : IsFacet (Icc (0 : ℝ) 1 ×ˢ D) ({(0 : ℝ)} ×ˢ D) := by
    rw [← h7, ← h8]
    exact (isFacet_image_projectiveMap_iff hU.convex h5 h6 hV.1.subset).2 hV
  have hI := hU.image_projectiveMap h5
  rw [h7] at hI
  let e : FaceLattice (projectiveMap T '' upperPart Q f c) ≃o FaceLattice (Icc (0 : ℝ) 1 ×ˢ D) :=
    ((projectiveFaceOrderIso hU.convex h1 h2).symm.trans
      (projectiveFaceOrderIso hU.convex h5 h6)).trans (FaceLattice.congr h7)
  refine h4.exists_orderIso_cap (hU.image_projectiveMap h1) hI e ?_ hF' ha
  have h9 : (projectiveFaceOrderIso hU.convex h1 h2).symm ⟨F, h4.right.1⟩ = ⟨_, hV.1⟩ := by
    rw [OrderIso.symm_apply_eq]
    exact Subtype.ext h3.symm
  change projectiveMap T' '' ((projectiveFaceOrderIso hU.convex h1 h2).symm ⟨F, h4.right.1⟩).1 = _
  rw [h9]
  exact h8

end TopComb.Polytopes
