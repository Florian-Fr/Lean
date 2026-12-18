module

public import GeodesicComplexity.OctaWalk
public import GeodesicComplexity.OctaStrata

@[expose] public section

/-! # Polynomial comparisons of developed lengths

For the regular octahedron of Section 3.3 of arXiv:2508.19362, a pair of folded endpoints
has four free coordinates. Each squared developed distance is polynomial in those four
coordinates. Together with the zero tests on all six absolute coordinates these comparisons
give five locally closed sets on which both the face data and comparisons are locally constant.
-/

noncomputable section

namespace GeodesicComplexity.Octahedron

open Set Filter Topology MvPolynomial

private abbrev R := MvPolynomial (Fin 4) ℝ

private def chartPair (x : Surface × Surface) : Fin 4 → ℝ :=
  ![fold x.1 0, fold x.1 1, fold x.2 0, fold x.2 1]

private lemma continuous_chartPair : Continuous chartPair := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [chartPair] <;> fun_prop

private def leftPoly : Fin 3 → R :=
  ![X 0, X 1, C (Real.sqrt 6) - X 0 - X 1]

private def rightPoly : Fin 3 → R :=
  ![X 2, X 3, C (Real.sqrt 6) - X 2 - X 3]

private lemma eval_leftPoly (x : Surface × Surface) (i : Fin 3) :
    eval (chartPair x) (leftPoly i) = fold x.1 i := by
  have h := sum_fold x.1
  rw [Fin.sum_univ_three] at h
  fin_cases i <;> simp [leftPoly, chartPair]
  linarith

private lemma eval_rightPoly (x : Surface × Surface) (i : Fin 3) :
    eval (chartPair x) (rightPoly i) = fold x.2 i := by
  have h := sum_fold x.2
  rw [Fin.sum_univ_three] at h
  fin_cases i <;> simp [rightPoly, chartPair]
  linarith

private def imagePoly : List (Fin 3) → Fin 3 → R
  | [] => rightPoly
  | i :: l => fun j =>
    if j = i then -imagePoly l i else imagePoly l j + imagePoly l i

private lemma eval_imagePoly (x : Surface × Surface) (l : List (Fin 3)) (i : Fin 3) :
    eval (chartPair x) (imagePoly l i) = unfoldList l (fold x.2) i := by
  induction l generalizing i with
  | nil => exact eval_rightPoly x i
  | cons j l ih =>
    change _ = bounce j (unfoldList l (fold x.2)) i
    simp only [imagePoly, apply_ite (eval _), map_neg, map_add, ih, bounce_apply]

private def costPoly (l : List (Fin 3)) : R :=
  ∑ i, (leftPoly i - imagePoly l i) ^ 2

private lemma eval_costPoly (x : Surface × Surface) (l : List (Fin 3)) :
    eval (chartPair x) (costPoly l) = cost l x ^ 2 := by
  simp only [costPoly, map_sum, map_pow, map_sub, eval_leftPoly, eval_imagePoly, cost,
    dist_eq_norm, EuclideanSpace.real_norm_sq_eq, PiLp.sub_apply]

private lemma sign_near {X : Type*} [TopologicalSpace X] (x : X)
    {f : X → ℝ} (h : Continuous f) :
    ∀ᶠ y in 𝓝 x, (f y = 0 ↔ f x = 0) → (f y < 0 ↔ f x < 0) := by
  rcases lt_trichotomy (f x) 0 with hn | he | hp
  · filter_upwards [h.continuousAt.eventually_lt continuousAt_const hn] with y hy
    exact fun _ => iff_of_true hy hn
  · exact Eventually.of_forall fun y hy => by rw [hy.mpr he, he]
  · filter_upwards [continuousAt_const.eventually_lt h.continuousAt hp] with y hy
    exact fun _ => iff_of_false hy.not_gt hp.not_gt

/-- A partition into five locally closed sets which freeze both face data and comparisons
of developed distances locally for the octahedron of Section 3.3 of arXiv:2508.19362. -/
theorem exists_cost_strata (L : Finset (List (Fin 3))) :
    ∃ S : Fin 5 → Set (Surface × Surface), IsPartition S ∧ (∀ j, IsLocallyClosed (S j)) ∧
    ∀ j, ∀ x ∈ S j, ∀ᶠ y in 𝓝[S j] x,
      (∀ i, (pos y.1 i < 0 ↔ pos x.1 i < 0) ∧ (pos y.1 i = 0 ↔ pos x.1 i = 0) ∧
        (pos y.2 i < 0 ↔ pos x.2 i < 0) ∧ (pos y.2 i = 0 ↔ pos x.2 i = 0)) ∧
      ∀ l ∈ L, ∀ k ∈ L, (cost l y ≤ cost k y ↔ cost l x ≤ cost k x) := by
  let test : Fin 3 ⊕ Fin 3 ⊕ (↥L × ↥L) → R :=
    Sum.elim leftPoly (Sum.elim rightPoly (fun z => costPoly z.1 - costPoly z.2))
  obtain ⟨S, hS, hc, hs⟩ := exists_sign_strata test
  refine ⟨fun j => chartPair ⁻¹' S j, ⟨?_, ?_⟩, fun j => (hc j).preimage continuous_chartPair, ?_⟩
  · intro i j hij
    exact disjoint_left.mpr fun _ hx hy => disjoint_left.mp (hS.1 hij) hx hy
  · rw [← preimage_iUnion, hS.2, preimage_univ]
  intro j x hx
  have ht : Tendsto chartPair (𝓝[chartPair ⁻¹' S j] x) (𝓝[S j] (chartPair x)) :=
    continuous_chartPair.continuousWithinAt.tendsto_nhdsWithin (fun _ h => h)
  have hn := ht.eventually (hs j _ hx)
  have h1 := eventually_all.mpr (fun i : Fin 3 =>
    sign_near x (f := fun z => pos z.1 i) (by fun_prop))
  have h2 := eventually_all.mpr (fun i : Fin 3 =>
    sign_near x (f := fun z => pos z.2 i) (by fun_prop))
  filter_upwards [hn, eventually_nhdsWithin_of_eventually_nhds h1,
    eventually_nhdsWithin_of_eventually_nhds h2] with y h he hg
  constructor
  · intro i
    have hL := (h (.inl i)).1
    have hR := (h (.inr (.inl i))).1
    simp only [test, Sum.elim_inl, Sum.elim_inr, eval_leftPoly, eval_rightPoly,
      fold_apply, abs_eq_zero] at hL hR
    exact ⟨he i hL, hL, hg i hR, hR⟩
  · intro l hl k hk
    have hC := (h (.inr (.inr (⟨l, hl⟩, ⟨k, hk⟩)))).2
    simp only [test, Sum.elim_inr, map_sub, sub_nonpos, eval_costPoly] at hC
    exact (sq_le_sq₀ dist_nonneg dist_nonneg).symm.trans
      (hC.trans (sq_le_sq₀ dist_nonneg dist_nonneg))

end GeodesicComplexity.Octahedron
