module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import TopComb.Polytopes.AffineIsomorphism
public import TopComb.Polytopes.CyclicTypes
public import TopComb.Polytopes.GalePointConfigurations
public import TopComb.Polytopes.InteriorPoints
public import TopComb.Polytopes.SimplicialForms

/-!
# Small perturbations of the vertices of a simplicial polytope

Let `v i` be the vertices of a simplicial polytope `P` of full dimension in a finite-dimensional
space. If the points `w i` are sufficiently close to the points `v i`, then the `w i` are the
vertices of a simplicial polytope with the same combinatorial type, and the bijection `v i ↦ w i`
of the vertices induces an isomorphism of the face lattices.

* `TopComb.Polytopes.eventually_mem_interior_convexHull`: an interior point of the convex hull of
  finitely many points stays an interior point if the points move slightly.
* `TopComb.Polytopes.eventually_exists_functional`: an inequality that is tight exactly at the
  points of a basis can be moved with the points.
* `TopComb.Polytope.IsSimplicial.eventually_isFacet_iff`: for all points `w i` close to the
  vertices, the same sets of indices belong to facets.
* `TopComb.Polytope.IsSimplicial.eventually_exists_orderIso`: **the combinatorial type of a
  simplicial polytope of full dimension does not change under small perturbations of the
  vertices**.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Section 2.5.
-/

@[expose] public section

open Set Convex Filter Topology Module TopComb.Polytope

namespace TopComb.Polytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*} [Finite ι]
  {v : ι → E}

/-! ### Interior points -/

/-- **Interior points of the convex hull of finitely many points are stable**: if `p v` is an
interior point of the convex hull of the points `v i`, and if `p` is continuous at `v`, then `p w`
is an interior point of the convex hull of the points `w i` for all families `w` close to `v`. -/
theorem eventually_mem_interior_convexHull {p : (ι → E) → E} (hp : ContinuousAt p v)
    (h : p v ∈ interior (convexHull ℝ (range v))) :
    ∀ᶠ w in 𝓝 v, p w ∈ interior (convexHull ℝ (range w)) := by
  obtain ⟨R, hR, hRv⟩ := Metric.isOpen_iff.1 isOpen_interior _ h
  set r := R / 3 with hr
  have hr0 : 0 < r := by positivity
  have h1 : ∀ᶠ w in 𝓝 v, ∀ i, ‖v i - w i‖ < r := by
    refine eventually_all.2 fun i => ?_
    have hc : ContinuousAt (fun w : ι → E => ‖v i - w i‖) v :=
      (continuousAt_const.sub (continuous_apply i).continuousAt).norm
    exact hc.eventually_lt continuousAt_const (by simpa using hr0)
  filter_upwards [h1, hp.eventually (Metric.ball_mem_nhds _ hr0)] with w hw hpw
  refine mem_interior.2 ⟨Metric.ball (p w) r, fun z hz => ?_, Metric.isOpen_ball,
    Metric.mem_ball_self hr0⟩
  by_contra hcon
  -- a functional that separates `z` from the points `w i`
  obtain ⟨f, u, hfu, huz⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ (range w))
    ((finite_range w).isCompact_convexHull (𝕜 := ℝ)).isClosed hcon
  have hv : ∀ x ∈ convexHull ℝ (range v), f x ≤ u + ‖f‖ * r := by
    intro x hx
    refine convexHull_min ?_ (convex_halfSpace_le f.isLinear _) hx
    rintro _ ⟨i, rfl⟩
    have h2 := hfu _ (subset_convexHull ℝ _ (mem_range_self i))
    have h3 := (le_abs_self _).trans (f.le_opNorm (v i - w i))
    rw [map_sub] at h3
    have h4 := mul_le_mul_of_nonneg_left (hw i).le (norm_nonneg f)
    change f (v i) ≤ u + ‖f‖ * r
    linarith
  have hball : ∀ e : E, ‖e‖ < r → f e ≤ ‖f‖ * r - (f z - u) := by
    intro e he
    have h2 : z + e ∈ Metric.ball (p v) R := by
      rw [Metric.mem_ball] at hz ⊢
      rw [dist_eq_norm] at hz hpw ⊢
      calc ‖z + e - p v‖ = ‖(z - p w) + (p w - p v) + e‖ := by congr 1; abel
        _ ≤ ‖z - p w‖ + ‖p w - p v‖ + ‖e‖ := norm_add₃_le
        _ < r + r + r := by gcongr
        _ = R := by rw [hr]; ring
    have h3 := hv _ (interior_subset (hRv h2))
    rw [map_add] at h3
    linarith
  have hc : (‖f‖ * r - (f z - u)) / r < ‖f‖ := by
    rw [div_lt_iff₀ hr0]
    linarith
  obtain ⟨x, hx1, hx⟩ := f.exists_lt_apply_of_lt_opNorm hc
  rw [div_lt_iff₀ hr0] at hx
  have hnorm : ∀ s : ℝ, |s| = 1 → ‖(s * r) • x‖ < r := fun s hs => by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, hs, one_mul, abs_of_pos hr0]
    exact mul_lt_of_lt_one_right hr0 hx1
  have h5 := hball _ (hnorm 1 (by simp))
  have h6 := hball _ (hnorm (-1) (by simp))
  rw [map_smul, smul_eq_mul] at h5 h6
  rw [Real.norm_eq_abs] at hx
  rcases abs_cases (f x) with h7 | h7 <;> nlinarith

/-! ### Functionals -/

variable [FiniteDimensional ℝ E]

/-- **A supporting inequality moves with the points**: let the functional `l` be `1` at the points
`v i`, `i ∈ S`, which form a basis, and less than `1` at the other points `v i`. For all families
`w` close to `v` there is a functional with the same properties for the points `w i`. -/
theorem eventually_exists_functional {S : Set ι} (hli : LinearIndependent ℝ fun i : S => v i)
    (hspan : Submodule.span ℝ (v '' S) = ⊤) {l : StrongDual ℝ E} (h1 : ∀ i ∈ S, l (v i) = 1)
    (h2 : ∀ i ∉ S, l (v i) < 1) :
    ∀ᶠ w in 𝓝 v, ∃ l' : StrongDual ℝ E, (∀ i ∈ S, l' (w i) = 1) ∧ ∀ i ∉ S, l' (w i) < 1 := by
  have := Fintype.ofFinite S
  let L : (ι → E) → StrongDual ℝ E →L[ℝ] (S → ℝ) := fun w =>
    ContinuousLinearMap.pi fun i : S => ContinuousLinearMap.apply ℝ ℝ (w i)
  have hL : ∀ w l' (i : S), L w l' i = l' (w i) := fun _ _ _ => rfl
  have hLc : Continuous L := by
    refine continuous_clm_apply.2 fun l' => continuous_pi fun i => ?_
    exact l'.continuous.comp (continuous_apply (i : ι))
  have hinj : Function.Injective (L v) := fun l₁ l₂ h => by
    refine ContinuousLinearMap.coe_injective (LinearMap.ext_on hspan ?_)
    rintro _ ⟨i, hi, rfl⟩
    exact congrFun h ⟨i, hi⟩
  have hdim : finrank ℝ (StrongDual ℝ E) = finrank ℝ (S → ℝ) := by
    have h3 : finrank ℝ (StrongDual ℝ E) = finrank ℝ E := by
      rw [← LinearMap.toContinuousLinearMap.finrank_eq]
      exact Subspace.dual_finrank_eq
    have h4 := finrank_eq_card_basis (Basis.mk hli (by
      rw [← hspan, image_eq_range]))
    rw [h3, h4, finrank_fintype_fun_eq_card]
  let e : StrongDual ℝ E ≃L[ℝ] (S → ℝ) :=
    (LinearEquiv.ofInjectiveOfFinrankEq (L v).toLinearMap hinj hdim).toContinuousLinearEquiv
  have he : (e : StrongDual ℝ E →L[ℝ] (S → ℝ)) = L v := by
    ext l' i
    rfl
  -- the functional that is `1` at the moved points
  have hg : ContinuousAt (fun w => ContinuousLinearMap.inverse (L w) fun _ => 1) v := by
    have h3 : ContinuousAt ContinuousLinearMap.inverse (L v) := by
      rw [← he]
      exact (contDiffAt_map_inverse (n := 0) e).continuousAt
    exact (h3.comp hLc.continuousAt).clm_apply continuousAt_const
  have hgv : ContinuousLinearMap.inverse (L v) (fun _ => 1) = l := by
    rw [← he, ContinuousLinearMap.inverse_equiv]
    refine e.symm_apply_eq.2 (funext fun i => ?_)
    exact (h1 i i.2).symm
  have h3 : ∀ᶠ w in 𝓝 v, L w ∈ range ((↑) : (StrongDual ℝ E ≃L[ℝ] (S → ℝ)) → _) :=
    hLc.continuousAt.eventually (he ▸ e.nhds)
  have h4 : ∀ᶠ w in 𝓝 v, ∀ i ∉ S, ContinuousLinearMap.inverse (L w) (fun _ => 1) (w i) < 1 := by
    refine eventually_all.2 fun i => ?_
    by_cases hi : i ∈ S
    · exact Eventually.of_forall fun _ h => absurd hi h
    · refine ((hg.clm_apply (continuous_apply i).continuousAt).eventually_lt continuousAt_const
        ?_).mono fun _ h _ => h
      change ContinuousLinearMap.inverse (L v) (fun _ => 1) (v i) < 1
      rw [hgv]
      exact h2 i hi
  filter_upwards [h3, h4] with w ⟨e', he'⟩ hw
  refine ⟨_, fun i hi => ?_, hw⟩
  have h5 : L w (ContinuousLinearMap.inverse (L w) fun _ => 1) = fun _ => 1 := by
    rw [← he', ContinuousLinearMap.inverse_equiv]
    exact e'.apply_symm_apply _
  exact congrFun h5 ⟨i, hi⟩

/-! ### The facets of the perturbed polytope -/

omit [Finite ι] [FiniteDimensional ℝ E] in
/-- Affinely independent points on a hyperplane `l x = 1` are linearly independent. -/
theorem linearIndependent_of_affineIndependent {κ : Type*} {p : κ → E}
    (hp : AffineIndependent ℝ p) {l : StrongDual ℝ E} (hl : ∀ i, l (p i) = 1) :
    LinearIndependent ℝ p := by
  rw [linearIndependent_iff']
  intro s g hg
  refine affineIndependent_iff.1 hp s g ?_ hg
  have h := congrArg l hg
  simpa [map_sum, hl] using h

/-- Let the vertices of a simplicial polytope with the interior point `0` be labelled. The vertices
of a facet are linearly independent, they span the space, and their number is the dimension. -/
theorem _root_.TopComb.Polytope.IsSimplicial.basis_of_isFacet {P : Set E}
    (hP : IsPolytope P) (hs : IsSimplicial P)
    (h0 : 0 ∈ interior P) (hv : P.extremePoints ℝ = range v) (hvi : Function.Injective v)
    {S : Set ι} (hS : IsFacet P (convexHull ℝ (v '' S))) :
    (∃ l : StrongDual ℝ E, (∀ i ∈ S, l (v i) = 1) ∧ ∀ i ∉ S, l (v i) < 1) ∧
      LinearIndependent ℝ (fun i : S => v i) ∧ Submodule.span ℝ (v '' S) = ⊤ ∧
      S.ncard = finrank ℝ E := by
  have hsub : ∀ i, v i ∈ convexHull ℝ (v '' S) → i ∈ S := fun i hi => by
    have h1 : v i ∈ P.extremePoints ℝ := hv ▸ mem_range_self i
    have h2 : v i ∈ (convexHull ℝ (v '' S)).extremePoints ℝ := by
      rw [mem_extremePoints_face hS.1]
      exact ⟨h1, hi⟩
    obtain ⟨j, hj, hji⟩ := extremePoints_convexHull_subset h2
    exact hvi hji ▸ hj
  have hext : (convexHull ℝ (v '' S)).extremePoints ℝ = v '' S := by
    refine extremePoints_convexHull_subset.antisymm ?_
    rintro _ ⟨i, hi, rfl⟩
    rw [mem_extremePoints_face hS.1]
    exact ⟨hv ▸ mem_range_self i, subset_convexHull ℝ _ (mem_image_of_mem v hi)⟩
  obtain ⟨l, hl, hlS, -⟩ := StrongDual.existsUnique_facet_functional hP h0 hS
  have h1 : ∀ i ∈ S, l (v i) = 1 := fun i hi =>
    (hlS.subset (subset_convexHull ℝ _ (mem_image_of_mem v hi))).2
  have h2 : ∀ i ∉ S, l (v i) < 1 := fun i hi => by
    have hiP : v i ∈ P := (hv.ge (mem_range_self i)).1
    refine lt_of_le_of_ne
      (StrongDual.mem_oneSidedPolar.1 (extremePoints_subset hl) (v i) hiP) fun h =>
      hi (hsub i ?_)
    rw [hlS]
    exact ⟨hiP, h⟩
  have hsimp : IsSimplex (convexHull ℝ (v '' S)) :=
    (isSimplicial_iff_isSimplex hP).1 hs _ hS.1 hS.2.2.1
  have hind : AffineIndependent ℝ fun i : S => v i := by
    have h3 := hsimp.2
    rw [hext] at h3
    exact h3.comp_embedding (⟨fun i : S => ⟨v i, mem_image_of_mem v i.2⟩, fun i j h =>
      Subtype.ext (hvi (congrArg Subtype.val h))⟩ : S ↪ v '' S)
  have hli := linearIndependent_of_affineIndependent hind (l := l) fun i => h1 i i.2
  have hcard : S.ncard = finrank ℝ E := by
    have h3 : IsSimplicial P ↔ ∀ F, IsFacet P F → (F.extremePoints ℝ).ncard = affineDim P :=
      (isSimplicial_tfae hP).out 1 4
    have h3 := h3.1 hs _ hS
    rwa [hext, ncard_image_of_injective _ hvi, affineDim_eq_finrank ⟨0, h0⟩] at h3
  refine ⟨⟨l, h1, h2⟩, hli, ?_, hcard⟩
  have := Fintype.ofFinite S
  rw [image_eq_range]
  refine hli.span_eq_top_of_card_eq_finrank' ?_
  rw [← hcard, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

/-- **The facets of a simplicial polytope under small perturbations of the vertices.** Let the
simplicial polytope `P` have the vertices `v i` and the interior point `0`. For all families `w`
close to `v`, the points `w i` are different, they are the vertices of their convex hull, `0` is an
interior point of the convex hull, and the same sets of indices belong to facets. -/
theorem _root_.TopComb.Polytope.IsSimplicial.eventually_isFacet_iff {P : Set E}
    (hP : IsPolytope P) (hs : IsSimplicial P)
    (h0 : 0 ∈ interior P) (hv : P.extremePoints ℝ = range v) (hvi : Function.Injective v)
    (hd : 1 ≤ finrank ℝ E) :
    ∀ᶠ w in 𝓝 v, 0 ∈ interior (convexHull ℝ (range w)) ∧ Function.Injective w ∧
      (convexHull ℝ (range w)).extremePoints ℝ = range w ∧
      ∀ S : Set ι, IsFacet P (convexHull ℝ (v '' S)) ↔
        IsFacet (convexHull ℝ (range w)) (convexHull ℝ (w '' S)) := by
  classical
  have := Fintype.ofFinite ι
  have hPv : P = convexHull ℝ (range v) := by rw [← hv]; exact hP.convexHull_extremePoints
  have hdP : affineDim P = finrank ℝ E := affineDim_eq_finrank ⟨0, h0⟩
  have hvP : ∀ i, v i ∈ P := fun i => (hv.ge (mem_range_self i)).1
  -- the functionals of the facets move with the points
  have hA : ∀ᶠ w in 𝓝 v, ∀ S : Set ι, IsFacet P (convexHull ℝ (v '' S)) →
      (∃ l : StrongDual ℝ E, (∀ i ∈ S, l (w i) = 1) ∧ ∀ i ∉ S, l (w i) < 1) ∧
        LinearIndependent ℝ fun i : S => w i := by
    refine eventually_all.2 fun S => ?_
    by_cases hS : IsFacet P (convexHull ℝ (v '' S))
    · obtain ⟨⟨l, h1, h2⟩, hli, hspan, -⟩ := hs.basis_of_isFacet hP h0 hv hvi hS
      have hli' : ∀ᶠ w in 𝓝 v, LinearIndependent ℝ fun i : S => w i := by
        have hc : Continuous fun (w : ι → E) (i : S) => w i := by fun_prop
        exact hc.continuousAt.eventually (isOpen_setOfPred_linearIndependent.mem_nhds hli)
      filter_upwards [eventually_exists_functional hli hspan h1 h2, hli'] with w h3 h4 _
      exact ⟨h3, h4⟩
    · exact Eventually.of_forall fun _ h => absurd h hS
  -- the centers of the other sets of points stay in the interior
  have hB : ∀ᶠ w in 𝓝 v, ∀ S : Finset ι, S.Nonempty → (∀ H, IsFacet P H → ¬ v '' S ⊆ H) →
      (S.card : ℝ)⁻¹ • ∑ i ∈ S, w i ∈ interior (convexHull ℝ (range w)) := by
    refine eventually_all.2 fun S => ?_
    by_cases hS : S.Nonempty ∧ ∀ H, IsFacet P H → ¬ v '' S ⊆ H
    · refine (eventually_mem_interior_convexHull (p := fun w => (S.card : ℝ)⁻¹ • ∑ i ∈ S, w i)
        (by fun_prop) ?_).mono fun _ h _ _ => h
      have hc : (0 : ℝ) < S.card := Nat.cast_pos.2 hS.1.card_pos
      have hmem : (S.card : ℝ)⁻¹ • ∑ i ∈ S, v i ∈ P := by
        rw [Finset.smul_sum]
        exact hP.convex.sum_mem (fun _ _ => by positivity)
          (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hc.ne']) fun i _ => hvP i
      rw [← hPv]
      by_contra hcon
      have h1 : (S.card : ℝ)⁻¹ • ∑ i ∈ S, v i ∈ frontier P := ⟨subset_closure hmem, hcon⟩
      rw [frontier_eq_sUnion_facets hP ⟨0, h0⟩] at h1
      obtain ⟨H, hH, hcH⟩ := h1
      refine hS.2 H hH ?_
      obtain ⟨l, c, hlc, rfl⟩ := exists_functional_of_isFace hH.1 hH.2.1
      rintro _ ⟨i, hi, rfl⟩
      refine ⟨hvP i, ?_⟩
      have h2 := hcH.2
      rw [map_smul, map_sum, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ hc.ne'] at h2
      have h3 : ∑ i ∈ S, (c - l (v i)) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, h2, sub_self]
      have h4 := (Finset.sum_eq_zero_iff_of_nonneg
        fun i _ => sub_nonneg.2 (hlc _ (hvP i))).1 h3 i hi
      linarith
    · exact Eventually.of_forall fun _ h1 h2 => absurd ⟨h1, h2⟩ hS
  have hC : ∀ᶠ w in 𝓝 v, (0 : E) ∈ interior (convexHull ℝ (range w)) :=
    eventually_mem_interior_convexHull (p := fun _ => 0) continuousAt_const (hPv ▸ h0)
  filter_upwards [hA, hB, hC] with w hA hB hC
  set Q := convexHull ℝ (range w) with hQdef
  have hQ : IsPolytope Q := isPolytope_convexHull_range w
  have hwQ : ∀ i, w i ∈ Q := fun i => subset_convexHull ℝ _ (mem_range_self i)
  -- the facets of `P` give faces of the convex hull of the points `w i`
  have hface : ∀ S : Set ι, IsFacet P (convexHull ℝ (v '' S)) →
      IsFace Q (convexHull ℝ (w '' S)) ∧ convexHull ℝ (w '' S) ≠ Q ∧
        (∀ i, w i ∈ convexHull ℝ (w '' S) → i ∈ S) ∧ IsSimplex (convexHull ℝ (w '' S)) ∧
        (convexHull ℝ (w '' S)).extremePoints ℝ = w '' S ∧ InjOn w S := by
    intro S hS
    obtain ⟨⟨l, h1, h2⟩, hli⟩ := hA S hS
    have hle : ∀ x ∈ Q, l x ≤ 1 := fun x hx => by
      refine convexHull_min ?_ (convex_halfSpace_le l.isLinear 1) hx
      rintro _ ⟨i, rfl⟩
      by_cases hi : i ∈ S
      exacts [(h1 i hi).le, (h2 i hi).le]
    have hone : ∀ x ∈ convexHull ℝ (w '' S), l x = 1 := fun x hx => by
      refine convexHull_min ?_ (convex_hyperplane l.isLinear 1) hx
      rintro _ ⟨i, hi, rfl⟩
      exact h1 i hi
    have hF := isFace_setOf_eq_zero (P := Q) (l.toContinuousAffineMap -
      ContinuousAffineMap.const ℝ E (1 : ℝ)) fun x hx => by simpa using hle x hx
    have hFeq : {x ∈ Q | (l.toContinuousAffineMap - ContinuousAffineMap.const ℝ E (1 : ℝ)) x = 0} =
        convexHull ℝ (w '' S) := by
      rw [← convexHull_image_preimage_of_isFace hF]
      congr 2
      ext i
      have h3 : (l.toContinuousAffineMap - ContinuousAffineMap.const ℝ E (1 : ℝ)) (w i) =
          l (w i) - 1 := rfl
      rw [mem_preimage, mem_ofPred_eq, h3, sub_eq_zero]
      exact ⟨fun h => by_contra fun hi => (h2 i hi).ne h.2, fun hi => ⟨hwQ i, h1 i hi⟩⟩
    have hinjS : InjOn w S := fun i hi j hj h =>
      congrArg Subtype.val (hli.injective (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) h)
    have hind : AffineIndependent ℝ ((↑) : (w '' S : Set E) → E) := by
      have h3 := hli.affineIndependent.range
      rwa [← image_eq_range] at h3
    have hext : (convexHull ℝ (w '' S)).extremePoints ℝ = w '' S := by
      refine extremePoints_convexHull_subset.antisymm fun x hx => ?_
      have h3 := Polytope.isExposed_convexHull_subset hind (singleton_subset_iff.2 hx)
      rw [convexHull_singleton] at h3
      exact h3.isExtreme.mem_extremePoints
    refine ⟨hFeq ▸ hF, fun h => ?_, fun i hi => by_contra fun h => (h2 i h).ne (hone _ hi),
      ⟨⟨(S.toFinite.image w).toFinset, by rw [Finite.coe_toFinset]⟩, by rwa [hext]⟩, hext, hinjS⟩
    have h4 := hone 0 (h ▸ interior_subset hC)
    simp at h4
  -- every vertex lies in a facet
  have hvert : ∀ i, ∃ S, i ∈ S ∧ IsFacet P (convexHull ℝ (v '' S)) := fun i => by
    have hi : v i ∈ P.extremePoints ℝ := hv ▸ mem_range_self i
    obtain ⟨H, hH, hiH⟩ := exists_isFacet_superset hP (isFace_vertex hP ⟨v i, hi⟩)
      (singleton_nonempty _) fun h => by
        have h1 : affineDim ({v i} : Set E) = finrank ℝ E := by rw [← hdP]; exact congrArg _ h
        rw [affineDim_singleton] at h1
        omega
    refine ⟨v ⁻¹' H, hiH rfl, ?_⟩
    rwa [convexHull_image_preimage_of_extremePoints hP hv hH.1]
  have hwi : Function.Injective w := fun i j hij => by
    obtain ⟨S, hiS, hS⟩ := hvert i
    obtain ⟨-, -, h3, -, -, h4⟩ := hface S hS
    refine h4 hiS (h3 j ?_) hij
    rw [← hij]
    exact subset_convexHull ℝ _ (mem_image_of_mem w hiS)
  have hext : Q.extremePoints ℝ = range w := by
    refine extremePoints_convexHull_subset.antisymm ?_
    rintro _ ⟨i, rfl⟩
    obtain ⟨S, hiS, hS⟩ := hvert i
    obtain ⟨h1, -, -, -, h4, -⟩ := hface S hS
    have h5 : w i ∈ (convexHull ℝ (w '' S)).extremePoints ℝ := h4.symm ▸ mem_image_of_mem w hiS
    rw [mem_extremePoints_face h1] at h5
    exact h5.1
  have hfacet : ∀ S : Set ι, IsFacet P (convexHull ℝ (v '' S)) →
      IsFacet Q (convexHull ℝ (w '' S)) := fun S hS => by
    obtain ⟨h1, h2, -, h3, h4, -⟩ := hface S hS
    have hne : (convexHull ℝ (w '' S)).Nonempty :=
      ((convexHull_nonempty_iff.1 hS.2.1).of_image.image w).convexHull
    refine ⟨h1, hne, h2, ?_⟩
    have h5 := (isSimplex_iff_ncard_extremePoints h3.1).1 h3
    rw [h4, ncard_image_of_injective _ hwi, faceRank_of_nonempty hne,
      (hs.basis_of_isFacet hP h0 hv hvi hS).2.2.2] at h5
    rw [← h5, affineDim_eq_finrank ⟨0, hC⟩]
  refine ⟨hC, hwi, hext, fun S => ⟨hfacet S, fun hS => ?_⟩⟩
  have hSne : S.Nonempty := (convexHull_nonempty_iff.1 hS.2.1).of_image
  -- the indices of a facet of the perturbed polytope belong to a facet of `P`
  obtain ⟨H, hH, hSH⟩ : ∃ H, IsFacet P H ∧ v '' S ⊆ H := by
    by_contra! hcon
    have h1 := hB S.toFinset (toFinset_nonempty.2 hSne) (by simpa using hcon)
    have h2 : ((S.toFinset.card : ℝ)⁻¹ • ∑ i ∈ S.toFinset, w i) ∈ convexHull ℝ (w '' S) := by
      have hc : (0 : ℝ) < S.toFinset.card :=
        Nat.cast_pos.2 (Finset.card_pos.2 (toFinset_nonempty.2 hSne))
      rw [Finset.smul_sum]
      exact (convex_convexHull ℝ _).sum_mem (fun _ _ => by positivity)
        (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hc.ne'])
        fun i hi => subset_convexHull ℝ _ (mem_image_of_mem w (mem_toFinset.1 hi))
    have h3 : ((S.toFinset.card : ℝ)⁻¹ • ∑ i ∈ S.toFinset, w i) ∈ frontier Q := by
      rw [frontier_eq_sUnion_facets hQ ⟨0, hC⟩]
      exact ⟨_, hS, h2⟩
    exact h3.2 h1
  have hT : IsFacet P (convexHull ℝ (v '' (v ⁻¹' H))) := by
    rwa [convexHull_image_preimage_of_extremePoints hP hv hH.1]
  have hST : S ⊆ v ⁻¹' H := image_subset_iff.1 hSH
  have hT' := hfacet _ hT
  have heq := hS.eq_of_subset hQ hT'.1 hT'.2.2.1 (convexHull_mono (image_mono hST))
  have : S = v ⁻¹' H := hST.antisymm fun i hi => by
    have h1 : w i ∈ convexHull ℝ (w '' S) :=
      heq ▸ subset_convexHull ℝ _ (mem_image_of_mem w hi)
    have h2 : w i ∈ (convexHull ℝ (w '' S)).extremePoints ℝ := by
      rw [mem_extremePoints_face hS.1, hext]
      exact ⟨mem_range_self i, h1⟩
    obtain ⟨j, hj, hji⟩ := extremePoints_convexHull_subset h2
    exact hwi hji ▸ hj
  rwa [this]

omit [Finite ι] in
/-- The vertices of the image of a polytope under an injective affine map. -/
theorem extremePoints_image_of_injective {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {P : Set E} (hP : IsPolytope P) {f : E →ᵃ[ℝ] F}
    (hf : Function.Injective f) : (f '' P).extremePoints ℝ = f '' P.extremePoints ℝ := by
  have hfP : IsPolytope (f '' P) := AffinelyIsomorphic.isPolytope hP ⟨f, hf.injOn.bijOn_image⟩
  have key : ∀ x ∈ P, f x ∈ (f '' P).extremePoints ℝ ↔ x ∈ P.extremePoints ℝ := fun x hx => by
    rw [← isFace_singleton_iff hfP, ← isFace_singleton_iff hP, ← image_singleton,
      isFace_image_iff_of_injOn hf.injOn (singleton_subset_iff.2 hx)]
  ext y
  constructor
  · intro hy
    obtain ⟨x, hx, rfl⟩ := hy.1
    exact ⟨x, (key x hx).1 hy, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact (key x hx.1).2 hx

/-- **The combinatorial type of a simplicial polytope does not change under small perturbations of
the vertices** (G. M. Ziegler, *Lectures on Polytopes*, Section 2.5). Let `P` be a simplicial
polytope of full dimension with the vertices `v i`. For all families `w` close to `v`, the points
`w i` are different, they are the vertices of their convex hull, and `v i ↦ w i` induces an
isomorphism of the face lattices. -/
theorem _root_.TopComb.Polytope.IsSimplicial.eventually_exists_orderIso {P : Set E}
    (hP : IsPolytope P) (hs : IsSimplicial P) (hint : (interior P).Nonempty)
    (hv : P.extremePoints ℝ = range v) (hvi : Function.Injective v) :
    ∀ᶠ w in 𝓝 v, Function.Injective w ∧
      (convexHull ℝ (range w)).extremePoints ℝ = range w ∧
      ∃ e : FaceLattice P ≃o FaceLattice (convexHull ℝ (range w)),
        ∀ F i, w i ∈ (e F).1 ↔ v i ∈ F.1 := by
  have hPv : P = convexHull ℝ (range v) := by rw [← hv]; exact hP.convexHull_extremePoints
  rcases Nat.eq_zero_or_pos (finrank ℝ E) with h0 | hd
  · have := finrank_zero_iff.1 h0
    refine Eventually.of_forall fun w => ?_
    obtain rfl : w = v := Subsingleton.elim _ _
    exact ⟨hvi, hPv ▸ hv, FaceLattice.congr hPv, fun _ _ => Iff.rfl⟩
  obtain ⟨c, hc⟩ := hint
  -- translation of `c` to the origin
  let τ : E →ᵃ[ℝ] E := AffineMap.id ℝ E - AffineMap.const ℝ E c
  have hτ : ∀ x, τ x = x - c := fun _ => rfl
  have hτi : Function.Injective τ := fun x y h => sub_left_injective (hτ x ▸ hτ y ▸ h)
  have hrange : ∀ w : ι → E, range (fun i => w i - c) = τ '' range w := fun w =>
    (range_comp τ w)
  have hhull : ∀ w : ι → E, convexHull ℝ (range fun i => w i - c) = τ '' convexHull ℝ (range w) :=
    fun w => by rw [hrange, AffineMap.image_convexHull]
  have hP' : IsPolytope (τ '' P) := by
    rw [hPv, ← hhull]
    exact isPolytope_convexHull_range _
  have hint' : 0 ∈ interior (τ '' P) := by
    have h1 : τ '' interior P = interior (τ '' P) := (Homeomorph.subRight c).image_interior P
    rw [← h1]
    exact ⟨c, hc, by simp [hτ]⟩
  have hs' : IsSimplicial (τ '' P) :=
    (isSimplicial_iff_of_orderIso hP hP' (imageFaceOrderIso hτi.injOn)).1 hs
  have hv' : (τ '' P).extremePoints ℝ = range fun i => v i - c := by
    rw [extremePoints_image_of_injective hP hτi, hv, hrange]
  have hcont : ContinuousAt (fun (w : ι → E) i => w i - c) v :=
    (continuous_pi fun i => (continuous_apply i).sub continuous_const).continuousAt
  filter_upwards [hcont.eventually (hs'.eventually_isFacet_iff hP' hint' hv'
    (fun i j h => hvi (sub_left_injective h)) hd)] with w hw
  obtain ⟨-, hwi, hext, hF⟩ := hw
  have hQ := isPolytope_convexHull_range w
  obtain ⟨e, he⟩ := exists_orderIso_of_isFacet_iff hP' (isPolytope_convexHull_range _) hv' hext
    (fun i j h => hvi (sub_left_injective h)) hwi hF
  have hwi' : Function.Injective w := fun i j h => hwi (congrArg (· - c) h)
  refine ⟨hwi', ?_, ((imageFaceOrderIso hτi.injOn).trans e).trans
    ((FaceLattice.congr (hhull w)).trans (imageFaceOrderIso hτi.injOn).symm), fun F i => ?_⟩
  · rw [hhull, extremePoints_image_of_injective hQ hτi, hrange] at hext
    exact hτi.image_injective hext
  · have h1 := he (imageFaceOrderIso hτi.injOn F) i
    have h2 : v i - c ∈ τ '' F.1 ↔ v i ∈ F.1 := hτi.mem_set_image
    refine Iff.trans ?_ (h1.trans h2)
    exact and_iff_right (subset_convexHull ℝ _ (mem_range_self i))

end TopComb.Polytopes
