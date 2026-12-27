module

public import TopComb.Polytopes.FacetInequalities
public import TopComb.Polytope.Skeleton
public import TopComb.Polytope.BoundaryCx

/-!
# Interior and relative interior points of a polytope

Characterizations of the points of the relative interior of a polytope by faces, by valid
inequalities, and by positive combinations of affinely independent points, and the same for the
interior.

* `TopComb.Polytopes.tfae_mem_intrinsicInterior`: for a point `y` of a polytope `P` of dimension `k`
  the following are equivalent: `y` is in the relative interior; `y` is in no proper face; every
  valid inequality that is tight at `y` is an equation on `P`; `y` is a combination with positive
  weights of `k + 1` affinely independent points of `P`; `y` is the barycenter of such points.
* `TopComb.Polytopes.tfae_mem_interior`: the corresponding list for the interior.
* `sum_smul_mem_intrinsicInterior`, `barycenter_vertices_mem_intrinsicInterior`: positive
  combinations of points that span the affine hull, in particular the barycenter of the vertices,
  lie in the relative interior.
* `intrinsicFrontier_eq_sUnion_facets`, `frontier_eq_sUnion_facets`: **the relative boundary of a
  polytope is the union of its facets**.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Lemmas 2.8 and 2.9.
-/

@[expose] public section

open Set Convex Filter Topology

namespace TopComb.Polytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E} {y : E}

/-- The relative interior of a set that spans the space is its interior. -/
theorem intrinsicInterior_eq_interior (h : affineSpan ℝ P = ⊤) :
    intrinsicInterior ℝ P = interior P := by
  ext x
  rw [TauCeti.mem_intrinsicInterior_iff_eventually, h, mem_interior_iff_mem_nhds]
  simp only [AffineSubspace.mem_top, true_and, true_imp_iff]
  rfl

/-- If a combination with positive weights of points of `P` that span the affine hull of `P`
satisfies a valid inequality with equality, then the inequality is an equation on `P`. -/
theorem eq_of_sum_smul_eq {ι : Type*} [Fintype ι] {x : ι → E} (hx : ∀ i, x i ∈ P)
    (hspan : affineSpan ℝ (range x) = affineSpan ℝ P) {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (hw1 : ∑ i, w i = 1) {l : StrongDual ℝ E} {c : ℝ} (hl : ∀ z ∈ P, l z ≤ c)
    (hy : l (∑ i, w i • x i) = c) : ∀ z ∈ P, l z = c := by
  have h1 : ∑ i, w i * (c - l (x i)) = 0 := by
    simp only [map_sum, map_smul, smul_eq_mul] at hy
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, hy]
    ring
  have h2 : ∀ i, l (x i) = c := fun i => by
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      mul_nonneg (hw i).le (sub_nonneg.2 (hl _ (hx i)))).1 h1 i (Finset.mem_univ i)
    rcases mul_eq_zero.1 h3 with h | h
    · exact absurd h (hw i).ne'
    · linarith
  intro z hz
  have h3 : z ∈ affineSpan ℝ (range x) := hspan ▸ subset_affineSpan ℝ P hz
  exact eq_of_mem_affineSpan (l := l.toLinearMap) (by rintro _ ⟨i, rfl⟩; exact h2 i) h3

variable [FiniteDimensional ℝ E]

/-- For a nonempty polytope of the dimension of the space the affine hull is the space. -/
theorem affineSpan_eq_top_iff (hne : P.Nonempty) :
    affineSpan ℝ P = ⊤ ↔ affineDim P = Module.finrank ℝ E := by
  rw [affineDim_eq_finrank_direction_affineSpan, ← AffineSubspace.direction_eq_top_iff_of_nonempty
    ((affineSpan_nonempty ℝ).2 hne)]
  exact ⟨fun h => by rw [h, finrank_top], Submodule.eq_top_of_finrank_eq⟩

/-- **Characterizations of relative interior points** (G. M. Ziegler, *Lectures on Polytopes*,
Lemma 2.9). -/
theorem tfae_mem_intrinsicInterior (hP : IsPolytope P) (hy : y ∈ P) {k : ℕ} (hk : affineDim P = k) :
    [y ∈ intrinsicInterior ℝ P,
      ∀ F, IsFace P F → y ∈ F → F = P,
      ∀ (l : StrongDual ℝ E) (c : ℝ), (∀ x ∈ P, l x ≤ c) → l y = c → ∀ x ∈ P, l x = c,
      ∃ (x : Fin (k + 1) → E) (w : Fin (k + 1) → ℝ), AffineIndependent ℝ x ∧ (∀ i, x i ∈ P) ∧
        (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧ y = ∑ i, w i • x i,
      ∃ x : Fin (k + 1) → E, AffineIndependent ℝ x ∧ (∀ i, x i ∈ P) ∧
        y = (1 / (k + 1) : ℝ) • ∑ i, x i].TFAE := by
  tfae_have 1 → 5 := by
    intro h
    obtain ⟨t, htP, htspan, hti⟩ := exists_affineIndependent ℝ E P
    have htfin : t.Finite := (finiteDimensional_iff_setFinite ℝ hti).1 inferInstance
    have := htfin.fintype
    have hne : t.Nonempty := (affineSpan_nonempty ℝ).1 (htspan ▸ (affineSpan_nonempty ℝ).2 ⟨y, hy⟩)
    have hcard : Fintype.card t = k + 1 := by
      have := hne.to_subtype
      have h1 := hti.finrank_vectorSpan_add_one
      rw [Subtype.range_coe, ← direction_affineSpan, htspan,
        ← affineDim_eq_finrank_direction_affineSpan, hk] at h1
      exact h1.symm
    let e : Fin (k + 1) ≃ t := (Fintype.equivFinOfCardEq hcard).symm
    let p : Fin (k + 1) → E := fun i => (e i : E)
    have hpi : AffineIndependent ℝ p := hti.comp_embedding e.toEmbedding
    have hpP : ∀ i, p i ∈ P := fun i => htP (e i).2
    have hk0 : (0 : ℝ) < k + 1 := by positivity
    let c : E := ∑ i, (1 / (k + 1) : ℝ) • p i
    have hc : c ∈ affineSpan ℝ P := (affineSpan ℝ P).convex.sum_mem (fun _ _ => by positivity)
      (by simp [hk0.ne']) fun i _ => subset_affineSpan ℝ P (hpP i)
    have hev : ∀ᶠ ε : ℝ in 𝓝 0, ∀ i, y + ε • (p i - c) ∈ P := eventually_all.2 fun i =>
      TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior h
        (AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ P (hpP i)) hc)
    obtain ⟨ε, hε, hε0⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    let f : E →ᵃ[ℝ] E := ε • AffineMap.id ℝ E + AffineMap.const ℝ E (y - ε • c)
    have hf : ∀ x, f x = y + ε • (x - c) := fun x => by
      change ε • x + (y - ε • c) = _
      rw [smul_sub]
      abel
    have hfi : Function.Injective f := fun a b hab => by
      rw [hf, hf, add_right_inj] at hab
      exact sub_left_injective (smul_right_injective E (ne_of_gt hε0) hab)
    refine ⟨f ∘ p, hpi.map' f hfi, fun i => ?_, ?_⟩
    · rw [Function.comp_apply, hf]
      exact hε i
    · have h1 : (1 / (k + 1) : ℝ) • ∑ i, p i = c := Finset.smul_sum
      have h2 : ∑ i, p i = (k + 1 : ℝ) • c := by
        rw [← h1, smul_smul, mul_one_div_cancel hk0.ne', one_smul]
      have h3 : ∑ i, (f ∘ p) i = (k + 1 : ℝ) • y := by
        simp only [Function.comp_apply, hf, Finset.sum_add_distrib, ← Finset.smul_sum,
          Finset.sum_sub_distrib, h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_add, Nat.cast_one, sub_self, smul_zero, add_zero]
      rw [h3, smul_smul, one_div_mul_cancel hk0.ne', one_smul]
  tfae_have 5 → 4 := by
    rintro ⟨x, hx, hxP, h⟩
    have hk0 : (0 : ℝ) < k + 1 := by positivity
    exact ⟨x, fun _ => 1 / (k + 1), hx, hxP, fun _ => by positivity, by simp [hk0.ne'],
      by rw [h, Finset.smul_sum]⟩
  tfae_have 4 → 3 := by
    rintro ⟨x, w, hx, hxP, hw, hw1, rfl⟩ l c hl hlc
    refine eq_of_sum_smul_eq hxP ?_ hw hw1 hl hlc
    refine hx.affineSpan_eq_of_le_of_card_eq_finrank_add_one
      (affineSpan_mono ℝ (range_subset_iff.2 hxP)) ?_
    rw [Fintype.card_fin, ← affineDim_eq_finrank_direction_affineSpan, hk]
  tfae_have 3 → 2 := by
    intro h F hF hyF
    obtain ⟨l, c, hl, rfl⟩ := exists_functional_of_isFace hF ⟨y, hyF⟩
    exact (sep_subset _ _).antisymm fun x hx => ⟨hx, h l c hl hyF.2 x hx⟩
  tfae_have 2 → 1 := by
    intro h
    have h1 := mem_intrinsicInterior_minimalFace hP hy
    rwa [h _ (isFace_minimalFace hP hy) (mem_minimalFace P y)] at h1
  tfae_finish

/-- A combination with positive weights of points of a polytope that span its affine hull is a
relative interior point. -/
theorem sum_smul_mem_intrinsicInterior (hP : IsPolytope P) {ι : Type*} [Fintype ι] {x : ι → E}
    (hx : ∀ i, x i ∈ P) (hspan : affineSpan ℝ (range x) = affineSpan ℝ P) {w : ι → ℝ}
    (hw : ∀ i, 0 < w i) (hw1 : ∑ i, w i = 1) : ∑ i, w i • x i ∈ intrinsicInterior ℝ P :=
  ((tfae_mem_intrinsicInterior hP (hP.convex.sum_mem (fun i _ => (hw i).le) hw1 fun i _ => hx i)
    rfl).out 1 3).2 fun _ _ hl h => eq_of_sum_smul_eq hx hspan hw hw1 hl h

/-- **The barycenter of the vertices** of a nonempty polytope is a relative interior point. -/
theorem barycenter_vertices_mem_intrinsicInterior (hP : IsPolytope P) (hne : P.Nonempty)
    [Fintype (P.extremePoints ℝ)] :
    (1 / Fintype.card (P.extremePoints ℝ) : ℝ) • ∑ v : P.extremePoints ℝ, (v : E) ∈
      intrinsicInterior ℝ P := by
  have hv : (P.extremePoints ℝ).Nonempty := by
    rw [← convexHull_nonempty_iff (𝕜 := ℝ), ← hP.convexHull_extremePoints]
    exact hne
  have := hv.to_subtype
  have hc : (0 : ℝ) < Fintype.card (P.extremePoints ℝ) := Nat.cast_pos.2 Fintype.card_pos
  rw [Finset.smul_sum]
  refine sum_smul_mem_intrinsicInterior hP (fun v => v.2.1) ?_ (fun _ => by positivity)
    (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div_cancel hc.ne'])
  rw [Subtype.range_coe]
  conv_rhs => rw [hP.convexHull_extremePoints, affineSpan_convexHull]

/-- **The relative boundary of a polytope is the union of its facets.** -/
theorem intrinsicFrontier_eq_sUnion_facets (hP : IsPolytope P) :
    intrinsicFrontier ℝ P = ⋃₀ {H | IsFacet P H} := by
  rw [TopComb.Polytope.intrinsicFrontier_eq_sUnion hP]
  refine Subset.antisymm (sUnion_subset ?_) (sUnion_subset ?_)
  · rintro F ⟨hF, hne, hFP⟩
    obtain ⟨H, hH, hFH⟩ := exists_isFacet_superset hP hF hne hFP
    exact subset_sUnion_of_subset _ H hFH hH
  · exact fun H hH => subset_sUnion_of_mem ⟨hH.1, hH.2.1, hH.2.2.1⟩

/-- **The boundary of a full-dimensional polytope is the union of its facets.** -/
theorem frontier_eq_sUnion_facets (hP : IsPolytope P) (hint : (interior P).Nonempty) :
    frontier P = ⋃₀ {H | IsFacet P H} := by
  have h : affineSpan ℝ P = ⊤ :=
    affineSpan_eq_top_of_nonempty_interior (hint.mono (interior_mono (subset_convexHull ℝ P)))
  rw [← intrinsicFrontier_eq_sUnion_facets hP, ← closure_sdiff_intrinsicInterior,
    intrinsicInterior_eq_interior h]
  rfl

/-- **Characterizations of interior points** (G. M. Ziegler, *Lectures on Polytopes*, Lemma 2.8).
Here `d` is the dimension of the space. -/
theorem tfae_mem_interior (hP : IsPolytope P) (hy : y ∈ P) {d : ℕ} (hd : Module.finrank ℝ E = d) :
    [y ∈ interior P,
      ∀ F, IsFace P F → y ∈ F → ¬ affineDim F < d,
      ∀ (l : StrongDual ℝ E) (c : ℝ), l y = c → l ≠ 0 → ¬ ∀ x ∈ P, l x ≤ c,
      ∃ (x : Fin (d + 1) → E) (w : Fin (d + 1) → ℝ), AffineIndependent ℝ x ∧ (∀ i, x i ∈ P) ∧
        (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧ y = ∑ i, w i • x i,
      ∃ x : Fin (d + 1) → E, AffineIndependent ℝ x ∧ (∀ i, x i ∈ P) ∧
        y = (1 / (d + 1) : ℝ) • ∑ i, x i].TFAE := by
  have hne : P.Nonempty := ⟨y, hy⟩
  have hdim_le : affineDim P ≤ d := by
    rw [affineDim_eq_finrank_direction_affineSpan, ← hd]
    exact Submodule.finrank_le _
  tfae_have 1 → 3 := by
    rintro h l c hlc hl hle
    have h1 : IsMaxOn l P y := fun x hx => (hle x hx).trans_eq hlc.symm
    exact TopComb.Polytope.not_mem_interior_of_isMaxOn hl h1 h
  tfae_have 3 → 2 := by
    intro h F hF hyF hlt
    by_cases hFP : F = P
    · subst hFP
      obtain ⟨v, hv⟩ : ∃ v, v ∉ (affineSpan ℝ F).direction := by
        by_contra hcon
        push Not at hcon
        have h1 : (affineSpan ℝ F).direction = ⊤ := eq_top_iff.2 fun v _ => hcon v
        rw [affineDim_eq_finrank_direction_affineSpan, h1, finrank_top] at hlt
        omega
      obtain ⟨f, hfv, hf⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hv inferInstance
      let l : StrongDual ℝ E := LinearMap.toContinuousLinearMap f
      refine h l (l y) rfl (fun h0 => hfv ?_) fun x hx => ?_
      · exact DFunLike.congr_fun h0 v
      · have h1 : f (x - y) = 0 := by
          have h2 : f (x - y) ∈ (affineSpan ℝ F).direction.map f := Submodule.mem_map_of_mem
            (AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ F hx)
              (subset_affineSpan ℝ F hy))
          rwa [hf, Submodule.mem_bot] at h2
        rw [map_sub, sub_eq_zero] at h1
        exact h1.le
    · obtain ⟨l, c, hl, rfl⟩ := exists_functional_of_isFace hF ⟨y, hyF⟩
      refine h l c hyF.2 (fun h0 => hFP ?_) hl
      subst h0
      have hc : (0 : ℝ) = c := hyF.2
      exact (sep_subset _ _).antisymm fun x hx => ⟨hx, hc⟩
  have hint : ∀ h : affineDim P = d, intrinsicInterior ℝ P = interior P := fun h =>
    intrinsicInterior_eq_interior ((affineSpan_eq_top_iff hne).2 (h.trans hd.symm))
  tfae_have 2 → 1 := by
    intro h
    have hdim : affineDim P = d := by
      have := h P (isFace_self P) hy
      omega
    rw [← hint hdim]
    refine ((tfae_mem_intrinsicInterior hP hy hdim).out 1 2).2 fun F hF hyF => ?_
    by_contra hFP
    have := affineDim_lt_of_isFace_ne hP.convex hF ⟨y, hyF⟩ hFP
    exact h F hF hyF (by omega)
  tfae_have 1 → 5 := by
    intro h
    have hdim : affineDim P = d := by
      rw [← hd]
      exact (affineSpan_eq_top_iff hne).1
        (affineSpan_eq_top_of_nonempty_interior ⟨y, interior_mono (subset_convexHull ℝ P) h⟩)
    exact ((tfae_mem_intrinsicInterior hP hy hdim).out 1 5).1 (hint hdim ▸ h)
  tfae_have 5 → 4 := by
    rintro ⟨x, hx, hxP, h⟩
    have hk0 : (0 : ℝ) < d + 1 := by positivity
    exact ⟨x, fun _ => 1 / (d + 1), hx, hxP, fun _ => by positivity, by simp [hk0.ne'],
      by rw [h, Finset.smul_sum]⟩
  tfae_have 4 → 1 := by
    intro h
    have hdim : affineDim P = d := by
      obtain ⟨x, w, hx, hxP, -⟩ := h
      have h1 : Module.finrank ℝ (vectorSpan ℝ (range x)) = d :=
        hx.finrank_vectorSpan (Fintype.card_fin _)
      have h2 : affineDim (range x) ≤ affineDim P := affineDim_mono (range_subset_iff.2 hxP)
      rw [affineDim, h1] at h2
      omega
    rw [← hint hdim]
    exact ((tfae_mem_intrinsicInterior hP hy hdim).out 1 4).2 h
  tfae_finish

end TopComb.Polytopes
