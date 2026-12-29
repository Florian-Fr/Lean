module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.Complex.Circle
public import TopComb.Planar.FivePointCurves
public import TopComb.Planar.DomainStars

@[expose] public section

/-!
# The cyclic order of finitely many sets at the boundary of a plane domain

Let `C` be an open set in the plane and let `X i` be finitely many disjoint subsets of `C`, for
example short curves that lead from points of the boundary of `C` into `C`. If `C` stays connected
when all sets `X j` but one are removed, then the sets `X i` have a cyclic order: there are numbers
`θ i` with the following property. If `θ i < θ j < θ k < θ l`, then a curve that joins `X i` and
`X k` and a curve that joins `X j` and `X l` have a common point, as long as the curves avoid
certain compact sets `K i ⊆ C` that belong to the other two indices
(`TopComb.exists_cyclicOrder`). In particular this holds for curves that run outside `C`, apart from
their first and last parts in the sets `X i`.

The domain `C` need not be simply connected and its boundary need not be connected.

**Proof.** After a homeomorphism of the plane that fixes all points outside `C` there are segments
from a point `c` of `C` to all sets `X i` that are disjoint apart from `c` and do not meet the other
sets (`TopComb.CyclicOrders.exists_star`). The number `θ i` is the direction of the segment for `i`
at `c`. For four indices the four segments, a circle around `c` and the two curves give ten curves
that join five points, and only two curves for disjoint pairs of points can meet
(`TopComb.exists_disjoint_pairs_joinedIn`).
-/

noncomputable section

open Set Metric Topology Complex

namespace TopComb

namespace CyclicOrders

/-! ### Two curves -/

/-- The arc of the circle with centre `c` and radius `R` between the angles `a` and `b`. -/
private def arc (c : ℂ) (R a b : ℝ) : Set ℂ := (fun θ : ℝ => c + R * exp (θ * I)) '' Icc a b

private theorem joinedIn_arc (c : ℂ) (R : ℝ) {a b : ℝ} (h : a ≤ b) :
    JoinedIn (arc c R a b) (c + R * exp (a * I)) (c + R * exp (b * I)) :=
  ((convex_Icc a b).isPathConnected ⟨a, left_mem_Icc.2 h⟩ |>.image
    (f := fun θ : ℝ => c + R * exp (θ * I)) (by fun_prop)).joinedIn _
    ⟨a, left_mem_Icc.2 h, rfl⟩ _ ⟨b, right_mem_Icc.2 h, rfl⟩

private theorem eq_of_exp_eq {R a b : ℝ} (hR : 0 < R) {c : ℂ}
    (h : c + R * exp (a * I) = c + R * exp (b * I)) (h1 : 0 < a - b) (h2 : a - b < 2 * Real.pi) :
    False := by
  have hR' : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (mul_left_cancel₀ hR' (add_left_cancel h))
  have h3 : a = b + n * (2 * Real.pi) := by
    have h4 : (a : ℂ) * I = ((b + n * (2 * Real.pi) : ℝ) : ℂ) * I := by rw [hn]; push_cast; ring
    exact_mod_cast mul_right_cancel₀ I_ne_zero h4
  have hpi := Real.pi_pos
  have h5 : (0 : ℝ) < n := by
    by_contra! h
    nlinarith
  have h6 : (n : ℝ) < 1 := by
    by_contra! h
    nlinarith
  have h7 : 0 < n := by exact_mod_cast h5
  have h8 : n < 1 := by exact_mod_cast h6
  omega

private theorem arc_disjoint_arc {c z : ℂ} {R a b a' b' : ℝ} (hR : 0 < R) (h1 : b < a')
    (h2 : b' < a + 2 * Real.pi) (h : z ∈ arc c R a b) (h' : z ∈ arc c R a' b') : False := by
  obtain ⟨u, hu, rfl⟩ := h
  obtain ⟨v, hv, huv⟩ := h'
  exact eq_of_exp_eq hR huv (by linarith [hu.2, hv.1]) (by linarith [hu.1, hv.2])

/-- An arc meets a segment from the centre only at the end of the segment. -/
private theorem arc_disjoint_segment {c z : ℂ} {R a b θ : ℝ} (hR : 0 < R)
    (hθ : (b < θ ∧ θ < a + 2 * Real.pi) ∨ (θ < a ∧ b < θ + 2 * Real.pi))
    (h : z ∈ arc c R a b) (h' : z ∈ segment ℝ c (c + R * exp (θ * I))) : False := by
  obtain ⟨u, hu, rfl⟩ := h
  obtain ⟨t, ht0, -, ht⟩ := mem_segment_iff.1 h'
  rw [add_sub_cancel_left] at ht
  have h1 := congrArg norm (add_left_cancel ht)
  simp only [norm_mul, norm_exp_ofReal_mul_I, norm_real, Real.norm_of_nonneg ht0,
    Real.norm_of_nonneg hR.le, mul_one] at h1
  have h2 : t = 1 := by
    by_contra h3
    exact h3 (mul_right_cancel₀ hR.ne' (by linarith))
  rw [h2, ofReal_one, one_mul] at ht
  rcases hθ with h3 | h3
  · exact eq_of_exp_eq hR ht.symm (by linarith [hu.2]) (by linarith [hu.1])
  · exact eq_of_exp_eq hR ht (by linarith [hu.1]) (by linarith [hu.2])

/-- **Two curves with interlacing ends meet.** Let four segments from `c` to the points `q i` have
only `c` in common, and let the directions of `q 0, …, q 3` at `c` be in cyclic order. If a curve
joins `q 0` and `q 2` and does not meet the segments to `q 1` and `q 3`, and a curve joins `q 1` and
`q 3` and does not meet the segments to `q 0` and `q 2`, then the curves have a common point. -/
theorem inter_nonempty_of_arg_lt {c : ℂ} {q : Fin 4 → ℂ} (hq : ∀ i, q i ≠ c)
    (hd : ∀ i j, i ≠ j → ∀ z ∈ segment ℝ c (q i), z ∈ segment ℝ c (q j) → z = c)
    (h01 : arg (q 0 - c) < arg (q 1 - c)) (h12 : arg (q 1 - c) < arg (q 2 - c))
    (h23 : arg (q 2 - c) < arg (q 3 - c)) {Z Z' : Set ℂ} (hZ : JoinedIn Z (q 0) (q 2))
    (hZ' : JoinedIn Z' (q 1) (q 3)) (hZ1 : Disjoint Z (segment ℝ c (q 1)))
    (hZ3 : Disjoint Z (segment ℝ c (q 3))) (hZ0 : Disjoint Z' (segment ℝ c (q 0)))
    (hZ2 : Disjoint Z' (segment ℝ c (q 2))) : (Z ∩ Z').Nonempty := by
  -- the points of the segments on a small circle
  obtain ⟨R, hR, hRq⟩ : ∃ R : ℝ, 0 < R ∧ ∀ i, R ≤ ‖q i - c‖ := by
    obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ (fun i => ‖q i - c‖) ⟨0, by simp⟩
    exact ⟨‖q i - c‖, norm_pos_iff.2 (sub_ne_zero.2 (hq i)), fun j => hi j (by simp)⟩
  set θ : Fin 4 → ℝ := fun i => arg (q i - c) with hθ
  set Q : Fin 4 → ℂ := fun i => c + R * exp (θ i * I) with hQ
  have hQe (i : Fin 4) : Q i = c + ((R / ‖q i - c‖ : ℝ) : ℂ) * (q i - c) := by
    have h1 : (‖q i - c‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 (sub_ne_zero.2 (hq i))).ne'
    have h2 : (‖q i - c‖ : ℂ) * exp (θ i * I) = q i - c := norm_mul_exp_arg_mul_I _
    have h3 : (R : ℂ) / ‖q i - c‖ * (‖q i - c‖ * exp (θ i * I)) = R * exp (θ i * I) := by
      rw [← mul_assoc, div_mul_cancel₀ _ h1]
    change c + (R : ℂ) * exp (θ i * I) = _
    rw [ofReal_div, ← h3, h2]
  have hQc (i : Fin 4) : Q i ≠ c := by
    simp [hQ, hR.ne']
  have hn (i : Fin 4) : 0 < ‖q i - c‖ := norm_pos_iff.2 (sub_ne_zero.2 (hq i))
  have hQm (i : Fin 4) : Q i ∈ segment ℝ c (q i) := mem_segment_iff.2
    ⟨R / ‖q i - c‖, by positivity, (div_le_one (hn i)).2 (hRq i), hQe i⟩
  have hsub1 (i : Fin 4) : segment ℝ c (Q i) ⊆ segment ℝ c (q i) :=
    (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) (hQm i)
  have hsub2 (i : Fin 4) : segment ℝ (Q i) (q i) ⊆ segment ℝ c (q i) :=
    (convex_segment _ _).segment_subset (hQm i) (right_mem_segment ℝ _ _)
  have hc2 (i : Fin 4) : c ∉ segment ℝ (Q i) (q i) := by
    intro h
    obtain ⟨t, ht0, ht1, ht⟩ := mem_segment_iff.1 h
    set r : ℝ := R / ‖q i - c‖ with hr
    have hr0 : 0 < r := div_pos hR (hn i)
    have h1 : ((r + t * (1 - r) : ℝ) : ℂ) * (q i - c) = 0 := by
      rw [hQe] at ht
      push_cast
      linear_combination -ht
    rw [mul_eq_zero, or_iff_left (sub_ne_zero.2 (hq i))] at h1
    have h2 : r + t * (1 - r) = 0 := by exact_mod_cast h1
    have h3 : r ≤ 1 := (div_le_one (hn i)).2 (hRq i)
    nlinarith
  have hpi (i : Fin 4) : -Real.pi < θ i ∧ θ i ≤ Real.pi := ⟨neg_pi_lt_arg _, arg_le_pi _⟩
  have hp0 := hpi 0
  have hp1 := hpi 1
  have hp2 := hpi 2
  have hp3 := hpi 3
  change θ 0 < θ 1 at h01
  change θ 1 < θ 2 at h12
  change θ 2 < θ 3 at h23
  have hcross (i j : Fin 4) (hij : i ≠ j) {z : ℂ} (h1 : z ∈ segment ℝ c (Q i))
      (h2 : z ∈ segment ℝ (Q j) (q j)) : False :=
    hc2 j (hd i j hij z (hsub1 i h1) (hsub2 j h2) ▸ h2)
  have hcross' (i j : Fin 4) (hij : i ≠ j) {z : ℂ} (h1 : z ∈ segment ℝ (Q i) (q i))
      (h2 : z ∈ segment ℝ (Q j) (q j)) : False :=
    hc2 j (hd i j hij z (hsub2 i h1) (hsub2 j h2) ▸ h2)
  -- the ten curves; the centre has the number `4`
  let W : Fin 5 → Fin 5 → Set ℂ := ![
    ![∅, arc c R (θ 0) (θ 1), segment ℝ (Q 0) (q 0) ∪ Z ∪ segment ℝ (Q 2) (q 2),
      arc c R (θ 3) (θ 0 + 2 * Real.pi), segment ℝ c (Q 0)],
    ![∅, ∅, arc c R (θ 1) (θ 2), segment ℝ (Q 1) (q 1) ∪ Z' ∪ segment ℝ (Q 3) (q 3),
      segment ℝ c (Q 1)],
    ![∅, ∅, ∅, arc c R (θ 2) (θ 3), segment ℝ c (Q 2)],
    ![∅, ∅, ∅, ∅, segment ℝ c (Q 3)],
    ![∅, ∅, ∅, ∅, ∅]]
  have hseg (a b : ℂ) : JoinedIn (segment ℝ a b) a b :=
    JoinedIn.of_segment_subset Subset.rfl
  have hdiag {Y : Set ℂ} (i j : Fin 4) (hY : JoinedIn Y (q i) (q j)) :
      JoinedIn (segment ℝ (Q i) (q i) ∪ Y ∪ segment ℝ (Q j) (q j)) (Q i) (Q j) :=
    (((hseg _ _).mono (subset_union_left.trans subset_union_left)).trans
      (hY.mono (subset_union_right.trans subset_union_left))).trans
      ((hseg _ _).symm.mono subset_union_right)
  obtain ⟨i, j, k, l, hij, hkl, h1, h2, h3, h4, z, hz, hz'⟩ :=
    exists_disjoint_pairs_joinedIn (Homeomorph.refl ℂ) ![Q 0, Q 1, Q 2, Q 3, c] W (by
      intro i j hij
      fin_cases i <;> fin_cases j <;> first
        | exact absurd hij (by decide)
        | exact joinedIn_arc c R h01.le
        | exact joinedIn_arc c R h12.le
        | exact joinedIn_arc c R h23.le
        | exact hdiag 0 2 hZ
        | exact hdiag 1 3 hZ'
        | exact (hseg _ _).symm
        | (have h5 := (joinedIn_arc c R (show θ 3 ≤ θ 0 + 2 * Real.pi by linarith)).symm
           have h6 : c + R * exp ((θ 0 + 2 * Real.pi : ℝ) * I) = Q 0 := by
             simp only [hQ]
             rw [ofReal_add, add_mul, exp_add]
             simp
           rwa [h6] at h5))
  have hdc {Y : Set ℂ} (i j k : Fin 4) (hi : i ≠ k) (hj : j ≠ k)
      (hY : Disjoint Y (segment ℝ c (q k)))
      (h : z ∈ segment ℝ (Q i) (q i) ∪ Y ∪ segment ℝ (Q j) (q j)) (h' : z ∈ segment ℝ c (Q k)) :
      False := by
    rcases h with (h | h) | h
    exacts [hcross k i hi.symm h' h, disjoint_left.1 hY h (hsub1 k h'), hcross k j hj.symm h' h]
  have hdd (h : z ∈ segment ℝ (Q 0) (q 0) ∪ Z ∪ segment ℝ (Q 2) (q 2))
      (h' : z ∈ segment ℝ (Q 1) (q 1) ∪ Z' ∪ segment ℝ (Q 3) (q 3)) : (Z ∩ Z').Nonempty := by
    rcases h with (h | h) | h <;> rcases h' with (h' | h') | h'
    · exact (hcross' 0 1 (by decide) h h').elim
    · exact (disjoint_left.1 hZ0 h' (hsub2 0 h)).elim
    · exact (hcross' 0 3 (by decide) h h').elim
    · exact (disjoint_left.1 hZ1 h (hsub2 1 h')).elim
    · exact ⟨z, h, h'⟩
    · exact (disjoint_left.1 hZ3 h (hsub2 3 h')).elim
    · exact (hcross' 2 1 (by decide) h h').elim
    · exact (disjoint_left.1 hZ2 h' (hsub2 2 h)).elim
    · exact (hcross' 2 3 (by decide) h h').elim
  -- the pairs of curves
  have key : ∀ i j k l : Fin 5, i < j → k < l → i < k → j ≠ k → j ≠ l → z ∈ W i j → z ∈ W k l →
      (Z ∩ Z').Nonempty := by
    clear hz hz' h1 h2 h3 h4 hij hkl i j k l
    intro i j k l hij hkl hik hjk hjl hz hz'
    fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
    all_goals
      fin_cases k <;> try first | exact absurd hik (by decide) | exact absurd rfl hjk
    all_goals
      fin_cases l <;> try first | exact absurd hkl (by decide) | exact absurd rfl hjl
    · exact (arc_disjoint_arc hR h12 (by linarith) hz hz').elim
    · exact (arc_disjoint_segment hR (Or.inl ⟨h12, by linarith⟩) hz hz').elim
    · exact (arc_disjoint_segment hR (Or.inl ⟨h12.trans h23, by linarith⟩) hz hz').elim
    · exact hdd hz hz'
    · exact (hdc 0 2 1 (by decide) (by decide) hZ1 hz hz').elim
    · exact (hdc 0 2 3 (by decide) (by decide) hZ3 hz hz').elim
    · exact (arc_disjoint_arc hR h23 (by linarith) hz' hz).elim
    · exact (arc_disjoint_segment hR (Or.inr ⟨h12.trans h23, by linarith⟩) hz hz').elim
    · exact (arc_disjoint_segment hR (Or.inr ⟨h23, by linarith⟩) hz hz').elim
    · exact (arc_disjoint_segment hR (Or.inr ⟨h01, by linarith⟩) hz' hz).elim
    · exact (hdc 1 3 0 (by decide) (by decide) hZ0 hz' hz).elim
    · exact (arc_disjoint_segment hR (Or.inr ⟨h01.trans h12, by linarith⟩) hz' hz).elim
    · exact (arc_disjoint_segment hR (Or.inl ⟨h23, by linarith⟩) hz hz').elim
    · exact (hdc 1 3 2 (by decide) (by decide) hZ2 hz hz').elim
    · exact (arc_disjoint_segment hR (Or.inr ⟨h12, by linarith⟩) hz' hz).elim
  rcases lt_or_gt_of_ne h1 with h | h
  · exact key i j k l hij hkl h h3 h4 hz hz'
  · exact key k l i j hkl hij h h2.symm h4.symm hz' hz

end CyclicOrders

open CyclicOrders

/-- **The cyclic order of finitely many sets in a plane domain.** Let `C` be an open set in the
plane, let `X i` be finitely many disjoint subsets of `C` that are not empty and closed in `C`, and
let `C` without all but one of these sets be connected. Then there are different numbers `θ i`,
compact sets `K i ⊆ C` that meet none of the other sets `X j`, and points `p i ∈ X i` with the
following property. If `θ i < θ j < θ k < θ l`, then a curve from `p i` to `p k` that avoids `K j`
and `K l` and a curve from `p j` to `p l` that avoids `K i` and `K k` have a common point. -/
theorem exists_cyclicOrder {ι : Type*} [Fintype ι] [DecidableEq ι] {C : Set ℂ} {X : ι → Set ℂ}
    (hC : IsOpen C) (hXC : ∀ i, X i ⊆ C) (hne : ∀ i, (X i).Nonempty)
    (hX : ∀ i, IsClosed (X i ∪ Cᶜ)) (hXd : ∀ i j, i ≠ j → Disjoint (X i) (X j))
    (hconn : ∀ k, IsPreconnected (C \ ⋃ j ∈ Finset.univ.erase k, X j))
    (hc : (C \ ⋃ i, X i).Nonempty) :
    ∃ (θ : ι → ℝ) (K : ι → Set ℂ) (p : ι → ℂ), Function.Injective θ ∧
      (∀ i, IsCompact (K i) ∧ K i ⊆ C ∧ p i ∈ X i ∧ ∀ j, j ≠ i → Disjoint (X j) (K i)) ∧
      ∀ i j k l, θ i < θ j → θ j < θ k → θ k < θ l → ∀ Z Z' : Set ℂ,
        JoinedIn Z (p i) (p k) → JoinedIn Z' (p j) (p l) →
        Disjoint Z (K j) → Disjoint Z (K l) → Disjoint Z' (K i) → Disjoint Z' (K k) →
        (Z ∩ Z').Nonempty := by
  obtain ⟨c, hc, hcX⟩ := hc
  obtain ⟨h, q, hfix, hch, hq, hd⟩ := exists_star hC hXC hne hX hXd hconn hc
    (by simpa using hcX) Finset.univ
  simp only [Finset.mem_univ, forall_true_left] at hq hd
  have hqc (i : ι) : q i ≠ c := fun h' => hch i (h' ▸ (hq i).2.1)
  choose hqC hqX hqd using hq
  choose p hp hpq using hqX
  refine ⟨fun i => arg (q i - c), fun i => h.symm '' segment ℝ c (q i), p, fun i j hij => ?_,
    fun i => ⟨(isCompact_segment _ _).image h.symm.continuous, ?_, hp i, fun j hji => ?_⟩, ?_⟩
  · -- different segments have different directions
    by_contra hne'
    have hi := norm_pos_iff.2 (sub_ne_zero.2 (hqc i))
    have hj := norm_pos_iff.2 (sub_ne_zero.2 (hqc j))
    refine ne_pos_mul (hqc i) (hqc j) (hd i j hne') (t := ‖q j - c‖ / ‖q i - c‖)
      (div_pos hj hi) ?_
    have hi' : (‖q i - c‖ : ℂ) ≠ 0 := by exact_mod_cast hi.ne'
    have h1 : (‖q i - c‖ : ℂ) * exp (arg (q i - c) * I) = q i - c := norm_mul_exp_arg_mul_I _
    have h2 : (‖q j - c‖ : ℂ) * exp (arg (q j - c) * I) = q j - c := norm_mul_exp_arg_mul_I _
    rw [ofReal_div, div_mul_eq_mul_div, eq_div_iff hi']
    simp only at hij
    rw [hij] at h1
    linear_combination (-(‖q i - c‖ : ℂ)) * h2 + (‖q j - c‖ : ℂ) * h1
  · rintro _ ⟨z, hz, rfl⟩
    by_contra h1
    have h2 := hfix _ h1
    rw [h.apply_symm_apply] at h2
    exact h1 (h2 ▸ hqC i hz)
  · rw [disjoint_left]
    rintro z hz ⟨y, hy, rfl⟩
    exact hji (hqd i y hy j ⟨_, hz, h.apply_symm_apply y⟩).1
  · intro i j k l hij hjk hkl Z Z' hZ hZ' hZj hZl hZi hZk
    have him {Y : Set ℂ} {m : ι} (hY : Disjoint Y (h.symm '' segment ℝ c (q m))) :
        Disjoint (h '' Y) (segment ℝ c (q m)) := by
      rw [disjoint_left] at hY ⊢
      rintro _ ⟨y, hy, rfl⟩ hy'
      exact hY hy ⟨_, hy', h.symm_apply_apply y⟩
    have hJ {Y : Set ℂ} {a b : ℂ} (hY : JoinedIn Y a b) : JoinedIn (h '' Y) (h a) (h b) := by
      obtain ⟨γ, hγ⟩ := hY
      exact ⟨γ.map h.continuous, fun t => ⟨_, hγ t, rfl⟩⟩
    have hne' {a b : ι} (h' : arg (q a - c) < arg (q b - c)) : a ≠ b := by
      rintro rfl
      exact lt_irrefl _ h'
    obtain ⟨_, ⟨y, hy, rfl⟩, y', hy', hyy⟩ := inter_nonempty_of_arg_lt
      (q := ![q i, q j, q k, q l]) (c := c)
      (by intro a; fin_cases a <;> exact hqc _)
      (by
        intro a b hab
        have h1 := hne' hij
        have h2 := hne' hjk
        have h3 := hne' hkl
        have h4 := hne' (hij.trans hjk)
        have h5 := hne' (hjk.trans hkl)
        have h6 := hne' (hij.trans (hjk.trans hkl))
        fin_cases a <;> fin_cases b <;> first
          | exact absurd rfl hab
          | exact hd _ _ (by assumption)
          | exact hd _ _ (Ne.symm (by assumption)))
      hij hjk hkl (Z := h '' Z) (Z' := h '' Z')
      (by have h1 := hJ hZ; rw [hpq, hpq] at h1; exact h1)
      (by have h1 := hJ hZ'; rw [hpq, hpq] at h1; exact h1)
      (him hZj) (him hZl) (him hZi) (him hZk)
    exact ⟨y, hy, h.injective hyy ▸ hy'⟩
end TopComb
