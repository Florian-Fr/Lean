module

public import TopComb.Convex.ContactPointSelection
public import TopComb.Convex.InscribedEllipsoids
import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Measure.Regular

/-!
# Helly's theorem with volumes

If the intersection of a family of convex sets in `ℝ^d` has positive volume, then at most `2d`
members of the family have an intersection whose volume is at most `C e^d d^{2d}` times that of the
whole intersection, with a universal constant `C`. The existence of such a bound is due to
I. Bárány, M. Katchalski and J. Pach, who conjectured the order `d^{O(d)}`. This order is Theorem
1.1 of M. Naszódi, *Proof of a conjecture of Bárány, Katchalski and Pach*, arXiv:1503.07491.

* `TopComb.exists_subfamily_volume_sInter_le`: the theorem.
* `TopComb.exists_card_le_volume_biInter_le`: the same for indexed families, with the bound
  `2 e^{d+1} d^{3d/2}`.
* `TopComb.volume_iInter_cubeHalfSpace_eq_top`: the number `2d` is optimal. The cube is the
  intersection of `2d` half-spaces, and fewer of them have an intersection of infinite volume.
* `TopComb.isBounded_of_volume_ne_top`: a convex set with interior points and finite volume is
  bounded.

For finitely many closed sets one can assume that the unit ball is the inscribed ellipsoid of
largest volume in the intersection `K`. Every contact point `u` of the ball and the boundary of
`K` is on the boundary of a member of the family, which therefore lies in the half-space
`{y | ⟪u, y⟫ ≤ 1}`. So the theorem follows from the choice of at most `2d` contact points in
`TopComb.IsContactDecomposition.exists_card_le_volume_polar_le`. For infinite families, finitely
many of the closures have an intersection of at most twice the volume.
-/

@[expose] public section

open Module Set Metric MeasureTheory
open scoped RealInnerProductSpace

namespace TopComb

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A convex set with interior points and finite volume is bounded. -/
theorem isBounded_of_volume_ne_top {K : Set E} (hK : Convex ℝ K) (hi : (interior K).Nonempty)
    (hv : volume K ≠ ⊤) : Bornology.IsBounded K := by
  by_contra hb
  obtain ⟨p, hp⟩ := hi
  obtain ⟨r, hr, hrK⟩ := Metric.isOpen_iff.1 isOpen_interior p hp
  replace hrK := hrK.trans interior_subset
  have hv0 : volume (ball (0 : E) (r / 2)) ≠ 0 := (measure_ball_pos _ _ (by positivity)).ne'
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_mul_gt hv0 hv
  obtain ⟨q, hqK, hq⟩ : ∃ q ∈ K, 2 * N * r < ‖q - p‖ := by
    by_contra! h
    exact hb ((isBounded_closedBall (x := p) (r := 2 * N * r)).subset fun q hq => by
      rw [mem_closedBall, dist_eq_norm]
      exact h q hq)
  set R := ‖q - p‖ with hR
  have hR0 : 0 < R := lt_of_le_of_lt (by positivity) hq
  let c : ℕ → E := fun j => p + (j * r / R) • (q - p)
  have hsub : ∀ j ∈ Finset.range N, ball (c j) (r / 2) ⊆ K := by
    intro j hj y hy
    have hjN : (j : ℝ) ≤ N := by exact_mod_cast (Finset.mem_range.1 hj).le
    set t := j * r / R with ht
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t ≤ 1 / 2 := by
      rw [ht, div_le_iff₀ hR0]
      nlinarith
    have hs : 0 < 1 - t := by linarith
    have hy' : p + (1 - t)⁻¹ • (y - c j) ∈ K := by
      refine hrK ?_
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_inv,
        Real.norm_of_nonneg hs.le, inv_mul_lt_iff₀ hs]
      rw [mem_ball, dist_eq_norm] at hy
      nlinarith
    have h := hK hy' hqK hs.le ht0 (by ring)
    convert h using 1
    rw [smul_add, smul_inv_smul₀ hs.ne']
    simp only [c, ← ht]
    module
  have hdisj : (Finset.range N : Set ℕ).PairwiseDisjoint fun j => ball (c j) (r / 2) := by
    intro i _ j _ hij
    refine ball_disjoint_ball ?_
    have h1 : dist (c i) (c j) = |(i : ℝ) - j| * r := by
      rw [dist_eq_norm, show c i - c j = (((i : ℝ) - j) * r / R) • (q - p) by
        simp only [c]; module, norm_smul, ← hR, Real.norm_eq_abs, abs_div, abs_mul,
        abs_of_pos hr, abs_of_pos hR0, div_mul_cancel₀ _ hR0.ne']
    have h2 : (1 : ℝ) ≤ |(i : ℝ) - j| := by
      have : (1 : ℤ) ≤ |(i : ℤ) - j| := Int.one_le_abs (sub_ne_zero.2 (by exact_mod_cast hij))
      exact_mod_cast this
    rw [h1]
    nlinarith
  have h1 : (N : ENNReal) * volume (ball (0 : E) (r / 2)) ≤ volume K := by
    calc (N : ENNReal) * volume (ball (0 : E) (r / 2)) =
          ∑ j ∈ Finset.range N, volume (ball (c j) (r / 2)) := by
          simp [Measure.addHaar_ball_center]
      _ = volume (⋃ j ∈ Finset.range N, ball (c j) (r / 2)) :=
          (measure_biUnion_finset hdisj fun _ _ => measurableSet_ball).symm
      _ ≤ volume K := measure_mono (iUnion₂_subset hsub)
  exact h1.not_gt hN

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The closure of an intersection of convex sets with a common interior point. -/
theorem closure_iInter_of_convex {ι : Type*} {F : ι → Set E} (hF : ∀ i, Convex ℝ (F i))
    (hi : (interior (⋂ i, F i)).Nonempty) : closure (⋂ i, F i) = ⋂ i, closure (F i) := by
  refine Subset.antisymm
    (subset_iInter fun i => closure_mono (iInter_subset F i)) fun x hx => ?_
  obtain ⟨p, hp⟩ := hi
  have hp' : ∀ i, p ∈ interior (F i) := fun i => interior_mono (iInter_subset F i) hp
  have hseg : openSegment ℝ p x ⊆ ⋂ i, F i := fun y hy => mem_iInter.2 fun i =>
    interior_subset ((hF i).openSegment_interior_closure_subset_interior (hp' i)
      (mem_iInter.1 hx i) hy)
  refine closure_mono hseg ?_
  rw [closure_openSegment]
  exact right_mem_segment ℝ p x

/-- The case of finitely many convex sets with a compact intersection. -/
theorem exists_subset_card_le_volume_biInter_le (hE : 0 < finrank ℝ E) {ι : Type*} (t : Finset ι)
    {F : ι → Set E} (hF : ∀ i, Convex ℝ (F i))
    (hK : IsCompact (⋂ i ∈ t, F i)) (hi : (interior (⋂ i ∈ t, F i)).Nonempty) :
    ∃ s ⊆ t, s.card ≤ 2 * finrank ℝ E ∧ volume (⋂ i ∈ s, F i) ≤
      ENNReal.ofReal (Real.exp (finrank ℝ E + 1) * √(finrank ℝ E) ^ (3 * finrank ℝ E)) *
        volume (⋂ i ∈ t, F i) := by
  classical
  set K := ⋂ i ∈ t, F i with hKdef
  have hKconv : Convex ℝ K := convex_iInter₂ fun i _ => hF i
  obtain ⟨S, hS⟩ := exists_isMaxInscribedEllipsoid hK hi
  obtain ⟨c, T, rfl⟩ := hS.isEllipsoid
  obtain ⟨m, u, w, hu⟩ := hS.exists_isContactDecomposition hKconv hK
  set φ : E → E := fun x => c + T x with hφ
  have hφc : Continuous φ := by fun_prop
  have hB : closedBall (0 : E) 1 ⊆ φ ⁻¹' K := closedBall_subset_preimage_iff.2 hS.subset
  have hφK : φ ⁻¹' K = ⋂ i ∈ t, φ ⁻¹' F i := by rw [hKdef, preimage_iInter₂]
  -- every contact point is on the boundary of a member of the family
  have hj : ∀ l, ∃ i ∈ t, u l ∈ frontier (φ ⁻¹' F i) := by
    intro l
    have hcl : IsClosed (φ ⁻¹' K) := hK.isClosed.preimage hφc
    have h1 : u l ∈ φ ⁻¹' K := hcl.frontier_subset (hu.mem_frontier l)
    have h2 : u l ∉ interior (φ ⁻¹' K) := (hu.mem_frontier l).2
    rw [hφK] at h1
    rw [hφK, t.interior_iInter] at h2
    simp only [mem_iInter, not_forall] at h1 h2
    obtain ⟨i, hit, h3⟩ := h2
    exact ⟨i, hit, subset_closure (h1 i hit), h3⟩
  choose j hjt hj using hj
  obtain ⟨s, hs, hvol⟩ := hu.exists_card_le_volume_polar_le hE
  refine ⟨s.image j, Finset.image_subset_iff.2 fun l _ => hjt l, Finset.card_image_le.trans hs, ?_⟩
  have hsub : φ ⁻¹' (⋂ i ∈ s.image j, F i) ⊆ {y : E | ∀ l ∈ s, ⟪u l, y⟫ ≤ 1} := by
    intro y hy l hl
    have hyl : y ∈ φ ⁻¹' F (j l) := by
      have h1 : φ y ∈ ⋂ i ∈ s.image j, F i := hy
      exact mem_iInter₂.1 h1 _ (Finset.mem_image_of_mem j hl)
    refine inner_le_one_of_mem_frontier (convex_preimage_add_map (hF (j l)) c (T : E →L[ℝ] E))
      (hB.trans ?_) (hu.norm_eq_one l) (hj l) hyl
    rw [hφK]
    exact iInter₂_subset (j l) (hjt l)
  have hscale : ∀ A : Set E, volume (φ ⁻¹' A) =
      ENNReal.ofReal |(LinearMap.det (T : E →ₗ[ℝ] E))⁻¹| * volume A := by
    intro A
    have h1 : φ ⁻¹' A = (T : E →ₗ[ℝ] E) ⁻¹' ((fun x => c + x) ⁻¹' A) := rfl
    rw [h1, Measure.addHaar_preimage_linearMap _ (LinearEquiv.isUnit_det' T.toLinearEquiv).ne_zero,
      measure_preimage_add]
  have h1 := (measure_mono hsub).trans (hvol.trans (mul_le_mul_right (measure_mono hB) _))
  rw [hscale, hscale, mul_left_comm] at h1
  refine (ENNReal.mul_le_mul_iff_right ?_ ENNReal.ofReal_ne_top).1 h1
  rw [Ne, ENNReal.ofReal_eq_zero, not_le, abs_pos]
  exact inv_ne_zero (LinearEquiv.isUnit_det' T.toLinearEquiv).ne_zero

/-- **Helly's theorem with volumes, for indexed families.** Let `F i` be convex sets in an
`n`-dimensional Euclidean space whose intersection has positive volume. Then there are at most `2n`
indices for which the intersection has volume at most `2 e^{n+1} n^{3n/2}` times that of the whole
intersection (compare Theorem 1.1 of arXiv:1503.07491). -/
theorem exists_card_le_volume_biInter_le {ι : Type*} {F : ι → Set E} (hF : ∀ i, Convex ℝ (F i))
    (hpos : 0 < volume (⋂ i, F i)) : ∃ s : Finset ι, s.card ≤ 2 * finrank ℝ E ∧
      volume (⋂ i ∈ s, F i) ≤
        ENNReal.ofReal (2 * (Real.exp (finrank ℝ E + 1) * √(finrank ℝ E) ^ (3 * finrank ℝ E))) *
          volume (⋂ i, F i) := by
  set K₀ := ⋂ i, F i with hK₀
  have hconv : Convex ℝ K₀ := convex_iInter hF
  have hconst : 0 < Real.exp (finrank ℝ E + 1) * √(finrank ℝ E) ^ (3 * finrank ℝ E) := by
    refine mul_pos (Real.exp_pos _) ?_
    rcases Nat.eq_zero_or_pos (finrank ℝ E) with h | h
    · simp [h]
    · exact pow_pos (Real.sqrt_pos.2 (Nat.cast_pos.2 h)) _
  by_cases htop : volume K₀ = ⊤
  · refine ⟨∅, by simp, ?_⟩
    rw [htop, ENNReal.mul_top (by simpa using hconst)]
    exact le_top
  rcases Nat.eq_zero_or_pos (finrank ℝ E) with h0 | hE
  · have : Subsingleton E := finrank_zero_iff.1 h0
    have hne : K₀.Nonempty := nonempty_of_measure_ne_zero hpos.ne'
    refine ⟨∅, by simp, ?_⟩
    have h1 : K₀ = univ := Subsingleton.eq_univ_of_nonempty hne
    rw [h1, h0]
    refine le_mul_of_one_le_of_le ?_ (measure_mono (subset_univ _))
    rw [ENNReal.one_le_ofReal]
    simp
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hint : (interior K₀).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have h1 : K₀ ⊆ frontier K₀ := by
      rw [frontier, h, sdiff_empty]
      exact subset_closure
    exact hpos.ne' (measure_mono_null h1 (hconv.addHaar_frontier volume))
  -- the closures have an intersection with the same volume
  set K := closure K₀ with hK
  have hKF : K = ⋂ i, closure (F i) := closure_iInter_of_convex hF hint
  have hvK : volume K = volume K₀ := by
    refine le_antisymm ?_ (measure_mono subset_closure)
    calc volume K ≤ volume (K₀ ∪ frontier K₀) := measure_mono (closure_eq_self_union_frontier K₀).le
      _ ≤ volume K₀ + volume (frontier K₀) := measure_union_le _ _
      _ = volume K₀ := by rw [hconv.addHaar_frontier volume, add_zero]
  have hKb : Bornology.IsBounded K := (isBounded_of_volume_ne_top hconv hint htop).closure
  -- finitely many of the closures have an intersection of at most twice the volume
  obtain ⟨U, hKU, hUo, hUv⟩ := K.exists_isOpen_lt_of_lt (2 * volume K₀) (by
    rw [hvK, two_mul]
    exact ENNReal.lt_add_right htop hpos.ne')
  obtain ⟨R, hR⟩ := hKb.subset_ball (0 : E)
  set V := U ∩ ball (0 : E) R with hV
  have hVo : IsOpen V := hUo.inter isOpen_ball
  have hKV : K ⊆ V := subset_inter hKU hR
  have hVb : Bornology.IsBounded V := isBounded_ball.subset inter_subset_right
  have hfr : IsCompact (frontier V) := Metric.isCompact_of_isClosed_isBounded isClosed_frontier
    (hVb.closure.subset frontier_subset_closure)
  obtain ⟨t, ht⟩ := hfr.elim_finite_subfamily_closed (fun i => closure (F i))
    (fun _ => isClosed_closure) (by
      rw [← hKF, disjoint_left]
      exact fun x hx hxK => (hVo.frontier_eq ▸ hx).2 (hKV hxK))
  set D := ⋂ i ∈ t, closure (F i) with hD
  have hDconv : Convex ℝ D := convex_iInter₂ fun i _ => (hF i).closure
  have hKD : K ⊆ D := hKF ▸ fun x hx => mem_iInter₂.2 fun i _ => mem_iInter.1 hx i
  have hKne : K.Nonempty := (hint.mono interior_subset).closure
  have hDV : D ⊆ V := by
    refine hDconv.isPreconnected.subset_left_of_subset_union hVo
      isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure) (fun x hx => ?_)
      (hKne.mono (subset_inter hKD hKV))
    by_cases h : x ∈ closure V
    · by_contra h1
      exact disjoint_left.1 ht (hVo.frontier_eq ▸ ⟨h, fun h2 => h1 (Or.inl h2)⟩) hx
    · exact Or.inr h
  have hDc : IsCompact D := Metric.isCompact_of_isClosed_isBounded
    (isClosed_biInter fun _ _ => isClosed_closure) (hVb.subset hDV)
  have hDi : (interior D).Nonempty := hint.mono (interior_mono (subset_closure.trans hKD))
  obtain ⟨s, -, hs, hsv⟩ := exists_subset_card_le_volume_biInter_le hE t
    (fun i => (hF i).closure) hDc hDi
  refine ⟨s, hs, ?_⟩
  calc volume (⋂ i ∈ s, F i) ≤ volume (⋂ i ∈ s, closure (F i)) :=
        measure_mono (iInter₂_mono fun i _ => subset_closure)
    _ ≤ _ := hsv
    _ ≤ ENNReal.ofReal (Real.exp (finrank ℝ E + 1) * √(finrank ℝ E) ^ (3 * finrank ℝ E)) *
          (2 * volume K₀) := by
        gcongr
        exact (measure_mono (hDV.trans inter_subset_left)).trans hUv.le
    _ = _ := by
        rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, mul_left_comm, mul_assoc]

end General

/-- **Helly's theorem with volumes, with the order `d^{O(d)}`.** There is a constant `C > 0` such
that for every `d` and every family of convex sets in `ℝ^d` whose intersection has positive
volume, at most `2d` members of the family have an intersection of volume at most `C e^d d^{2d}`
times that of the whole intersection (Theorem 1.1 of arXiv:1503.07491, conjectured by I. Bárány,
M. Katchalski and J. Pach). One can take `C = 2e`. -/
theorem exists_subfamily_volume_sInter_le : ∃ C : ℝ, 0 < C ∧
    ∀ (d : ℕ) (ℱ : Set (Set (EuclideanSpace ℝ (Fin d)))), (∀ A ∈ ℱ, Convex ℝ A) →
      0 < volume (⋂₀ ℱ) → ∃ 𝒢 : Finset (Set (EuclideanSpace ℝ (Fin d))), ↑𝒢 ⊆ ℱ ∧
        𝒢.card ≤ 2 * d ∧ volume (⋂₀ (𝒢 : Set (Set (EuclideanSpace ℝ (Fin d))))) ≤
          ENNReal.ofReal (C * Real.exp d * (d : ℝ) ^ (2 * d)) * volume (⋂₀ ℱ) := by
  classical
  refine ⟨2 * Real.exp 1, by positivity, fun d ℱ hℱ hpos => ?_⟩
  rw [sInter_eq_iInter] at hpos ⊢
  obtain ⟨s, hs, hsv⟩ := exists_card_le_volume_biInter_le 
    (F := fun A : ℱ => (A : Set (EuclideanSpace ℝ (Fin d))))
    (fun A => hℱ A A.2) hpos
  rw [finrank_euclideanSpace_fin] at hs hsv
  refine ⟨s.image Subtype.val, ?_, Finset.card_image_le.trans hs, ?_⟩
  · intro A hA
    obtain ⟨B, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hA)
    exact B.2
  · have h1 : ⋂₀ ((s.image Subtype.val : Finset (Set (EuclideanSpace ℝ (Fin d)))) : Set (Set _)) =
        ⋂ A ∈ s, (A : Set (EuclideanSpace ℝ (Fin d))) := by
      ext x
      simp
    rw [h1]
    refine hsv.trans ?_
    gcongr ?_ * _
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : √(d : ℝ) ^ (3 * d) ≤ (d : ℝ) ^ (2 * d) := by
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · simp
      · have h3 : (1 : ℝ) ≤ √d := Real.one_le_sqrt.2 (by exact_mod_cast hd)
        calc √(d : ℝ) ^ (3 * d) ≤ √(d : ℝ) ^ (2 * (2 * d)) := pow_le_pow_right₀ h3 (by omega)
          _ = (d : ℝ) ^ (2 * d) := by rw [pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]
    rw [Real.exp_add]
    nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * (Real.exp d * Real.exp 1))]

/-! ### The number `2d` is optimal -/

/-- The half-space `{x | xᵢ ≤ 1}` for `ε = 1`, and `{x | -xᵢ ≤ 1}` for `ε = -1`. The cube
`[-1, 1]^d` is the intersection of these `2d` half-spaces. -/
def cubeHalfSpace {d : ℕ} (p : Fin d × ℤˣ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ((p.2 : ℤ) : ℝ) * x p.1 ≤ 1}

theorem convex_cubeHalfSpace {d : ℕ} (p : Fin d × ℤˣ) : Convex ℝ (cubeHalfSpace p) := by
  intro x hx y hy a b ha hb hab
  simp only [cubeHalfSpace, mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at *
  nlinarith

theorem ball_subset_iInter_cubeHalfSpace (d : ℕ) :
    ball (0 : EuclideanSpace ℝ (Fin d)) 1 ⊆ ⋂ p, cubeHalfSpace p := by
  refine fun x hx => mem_iInter.2 fun p => ?_
  have h1 : |x p.1| ≤ 1 := by
    have := PiLp.norm_apply_le x p.1
    rw [Real.norm_eq_abs] at this
    exact this.trans (mem_ball_zero_iff.1 hx).le
  change ((p.2 : ℤ) : ℝ) * x p.1 ≤ 1
  rcases Int.units_eq_one_or p.2 with h | h <;> rw [h] <;> simp <;> linarith [abs_le.1 h1]

/-- The cube has positive and finite volume. -/
theorem volume_iInter_cubeHalfSpace_pos_and_lt_top (d : ℕ) :
    0 < volume (⋂ p : Fin d × ℤˣ, cubeHalfSpace p) ∧
      volume (⋂ p : Fin d × ℤˣ, cubeHalfSpace p) < ⊤ := by
  refine ⟨(measure_ball_pos volume _ one_pos).trans_le
    (measure_mono (ball_subset_iInter_cubeHalfSpace d)), ?_⟩
  refine Bornology.IsBounded.measure_lt_top ((isBounded_closedBall (x := 0) (r := √d)).subset ?_)
  intro x hx
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i, ‖x i‖ ^ 2 ≤ ∑ _i : Fin d, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h1 : (((1 : ℤˣ) : ℤ) : ℝ) * x i ≤ 1 := mem_iInter.1 hx (i, 1)
        have h2 : (((-1 : ℤˣ) : ℤ) : ℝ) * x i ≤ 1 := mem_iInter.1 hx (i, -1)
        simp at h1 h2
        rw [Real.norm_eq_abs, sq_abs]
        nlinarith
    _ = d := by simp

/-- **The number `2d` is optimal**: fewer than `2d` of the `2d` half-spaces that define the cube
have an intersection of infinite volume (compare the remark after Theorem 1.1 of
arXiv:1503.07491). -/
theorem volume_iInter_cubeHalfSpace_eq_top {d : ℕ} (s : Finset (Fin d × ℤˣ))
    (hs : s.card < 2 * d) : volume (⋂ p ∈ s, cubeHalfSpace p) = ⊤ := by
  classical
  obtain ⟨p, hp⟩ : ∃ p, p ∉ s := by
    by_contra! h
    have h1 : s = Finset.univ := Finset.eq_univ_iff_forall.2 h
    rw [h1, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_units_int] at hs
    omega
  by_contra htop
  have hsub := (ball_subset_iInter_cubeHalfSpace d).trans
    (iInter_subset_iInter₂ (· ∈ s) (fun p => cubeHalfSpace p))
  have hint : (interior (⋂ p ∈ s, cubeHalfSpace p)).Nonempty :=
    ⟨0, interior_maximal hsub isOpen_ball (mem_ball_self one_pos)⟩
  obtain ⟨R, hR⟩ := (isBounded_of_volume_ne_top (convex_iInter₂ fun p _ => convex_cubeHalfSpace p)
    hint htop).subset_ball 0
  set r := max R 0 with hr
  have h1 : EuclideanSpace.single p.1 (((p.2 : ℤ) : ℝ) * r) ∈ ⋂ p ∈ s, cubeHalfSpace p := by
    refine mem_iInter₂.2 fun q hq => ?_
    change ((q.2 : ℤ) : ℝ) * EuclideanSpace.single p.1 (((p.2 : ℤ) : ℝ) * r) q.1 ≤ 1
    by_cases h : q.1 = p.1
    · have h2 : q.2 ≠ p.2 := fun h2 => hp (Prod.ext h h2 ▸ hq)
      have h3 : q.2 = -p.2 := by
        rcases Int.units_eq_one_or p.2 with h4 | h4 <;>
          rcases Int.units_eq_one_or q.2 with h5 | h5 <;> rw [h4, h5] at h2 ⊢ <;> simp at h2 ⊢
      have h6 : ((p.2 : ℤ) : ℝ) * ((p.2 : ℤ) : ℝ) = 1 := by
        exact_mod_cast Int.units_coe_mul_self p.2
      rw [h, h3, PiLp.single_apply, ite_eq_left rfl]
      push_cast
      nlinarith [le_max_right R 0]
    · rw [PiLp.single_apply, ite_eq_right h]
      simp
  have h2 := mem_ball_zero_iff.1 (hR h1)
  rw [PiLp.norm_single, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (le_max_right R 0)] at h2
  have h3 : |((p.2 : ℤ) : ℝ)| = 1 := by
    rcases Int.units_eq_one_or p.2 with h4 | h4 <;> simp [h4]
  rw [h3, one_mul] at h2
  exact h2.not_ge (le_max_left R 0)

end TopComb
