module

public import TopComb.SpinorBundles.SignCocycles

/-!
# Transition functions of a family of Clifford modules

Let `c x`, `x ∈ X`, be a family of Clifford multiplications with the almost multiplicative unitary
elements `a x y` of `TopComb.CliffordRep.exists_connection`. Near a point the unitary elements of a
chart can be multiplied by signs such that they are almost compatible with `a`
(`TopComb.CliffordRep.exists_isAdapted`). For two adapted charts the products `B x * (B' x)^*`,
which intertwine the continuous families of the charts, are continuous
(`TopComb.CliffordRep.IsAdapted.continuousAt_transition`), although `B` and `B'` need not be.
-/

@[expose] public section

noncomputable section

open Topology Module Filter

namespace TopComb.CliffordRep

open ZMod2

variable {E A V X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedRing A]
  [NormedAlgebra ℝ A] [StarRing A] {M : CliffordRep E A} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [CStarRing A] [Nontrivial A] [ProperSpace A] [StarModule ℝ A] [TopologicalSpace X]

variable (M) in
/-- **Adapted charts** over the open set `U`: a continuous family `m` and unitary elements `B x`
that intertwine `c x` with `m x`, are almost compatible with the elements `a x y`, and have degrees
that differ from `b` by the constant `t`. -/
structure IsAdapted (c : X → V →L[ℝ] A) (a : X → X → A) (b : X → ZMod 2) (U : Set X)
    (m : X → V →L[ℝ] A) (B : X → A) (t : ZMod 2) : Prop where
  isOpen : IsOpen U
  continuousAt : ∀ x ∈ U, ContinuousAt m x
  mem_unitary : ∀ x ∈ U, B x ∈ unitary A
  mul_eq : ∀ x ∈ U, ∀ w, B x * c x w = m x w * B x
  isDeg : ∀ x ∈ U, M.IsDeg (b x + t) (B x)
  norm_sub_lt : ∀ x ∈ U, ∀ y ∈ U, ‖B x * a x y - B y‖ < 5 / 16

variable {c m m' : X → V →L[ℝ] A} {a : X → X → A} {b : X → ZMod 2}

omit [CStarRing A] [Nontrivial A] [ProperSpace A] [StarModule ℝ A] in
theorem IsDeg.sgn_smul {d : ZMod 2} {B : A} (h : M.IsDeg d B) (t : ZMod 2) :
    M.IsDeg d (sgn t • B) := by
  rw [IsDeg, smul_mul_assoc, h, mul_smul_comm, smul_comm]

/-- **Adapted charts exist** near each point. -/
theorem exists_isAdapted (hc : ∀ x, M.Spans (c x)) (ha : ∀ x y, a x y ∈ unitary A) {p : X}
    (ha₁ : ∀ᶠ U in (𝓝 p).smallSets, ∀ x ∈ U, ∀ y ∈ U, Near (M.eps / 2) (c x) (c y) (a x y))
    (ha₂ : ∀ᶠ U in (𝓝 p).smallSets, ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, ‖a x y * a y z - a x z‖ < 3 / 16)
    {B : X → A} {d : X → ZMod 2} (hm : ∀ᶠ x in 𝓝 p, ContinuousAt m x) (hB : IsChart c m B p)
    (hd : ∀ᶠ x in 𝓝 p, M.IsDeg (d x) (B x))
    (hb : ∀ᶠ U in (𝓝 p).smallSets, ∀ x ∈ U, ∀ y ∈ U, b x + d x = b y + d y) :
    ∃ U B' t, p ∈ U ∧ M.IsAdapted c a b U m B' t := by
  obtain ⟨s, hs, h⟩ := eventually_smallSets.1 <| ha₁.and <| ha₂.and <| hb.and <|
    (hB.near (half_pos M.eps_pos)).and <| (smallSets_forall hm).and <|
    (smallSets_forall hB.mem_unitary).and <| (smallSets_forall hB.mul_eq).and (smallSets_forall hd)
  obtain ⟨U, hUs, hU, hp⟩ := mem_nhds_iff.1 hs
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h U hUs
  have hτ : ∀ x, ∃ t, x ∈ U → ‖B p * a p x - sgn t • B x‖ < 1 / 16 := fun x ↦ by
    by_cases hx : x ∈ U
    · obtain ⟨t, ht⟩ := exists_sign (hc x) (h4 p hp x hx) (h1 p hp x hx) (add_halves _).le
      refine ⟨t, fun _ ↦ ?_⟩
      rwa [← CStarRing.norm_mem_unitary_mul _ (h6 p hp), mul_sub, mul_smul_comm, ← mul_assoc,
        Unitary.mul_star_self_of_mem (h6 p hp), one_mul] at ht
    · exact ⟨0, fun h ↦ absurd h hx⟩
  choose τ hτ using hτ
  refine ⟨U, fun x ↦ sgn (τ x) • B x, b p + d p, hp, hU, h5,
    fun x hx ↦ sgn_smul_mem_unitary _ (h6 x hx), fun x hx w ↦ ?_, fun x hx ↦ ?_,
    fun x hx y hy ↦ ?_⟩
  · rw [smul_mul_assoc, h7 x hx, mul_smul_comm]
  · have h9 : b x + (b p + d p) = d x := by
      rw [← h3 x hx p hp, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    rw [h9]
    exact (h8 x hx).sgn_smul _
  · have e1 : ‖sgn (τ x) • B x * a x y - B p * a p x * a x y‖ < 1 / 16 := by
      rw [← sub_mul, CStarRing.norm_mul_mem_unitary _ (ha x y), ← norm_neg, neg_sub]
      exact hτ x hx
    have e2 : ‖B p * a p x * a x y - B p * a p y‖ < 3 / 16 := by
      rw [mul_assoc, ← mul_sub, CStarRing.norm_mem_unitary_mul _ (h6 p hp)]
      exact h2 p hp x hx y hy
    have e3 := hτ y hy
    have e4 := norm_sub_le_norm_sub_add_norm_sub (sgn (τ x) • B x * a x y) (B p * a p x * a x y)
      (sgn (τ y) • B y)
    have e5 := norm_sub_le_norm_sub_add_norm_sub (B p * a p x * a x y) (B p * a p y)
      (sgn (τ y) • B y)
    linarith

variable {U U' : Set X} {B B' : X → A} {t t' : ZMod 2}

omit [ProperSpace A] [StarModule ℝ A] in
/-- The products of two adapted charts vary little. -/
theorem IsAdapted.norm_transition_sub (h : M.IsAdapted c a b U m B t)
    (h' : M.IsAdapted c a b U' m' B' t') (ha : ∀ x y, a x y ∈ unitary A) {x y : X} (hx : x ∈ U)
    (hx' : x ∈ U') (hy : y ∈ U) (hy' : y ∈ U') :
    ‖B y * star (B' y) - B x * star (B' x)‖ < 5 / 8 := by
  have h1 : B x * star (B' x) = B x * a x y * star (B' x * a x y) := by
    rw [star_mul, mul_assoc, ← mul_assoc (a x y), Unitary.mul_star_self_of_mem (ha x y), one_mul]
  rw [h1, norm_sub_rev]
  have h2 := norm_mul_sub_mul_le (B := B x * a x y) (B' := B y) (C := star (B' x * a x y))
    (C' := star (B' y)) (norm_unitary (h.mem_unitary y hy)).le
    (norm_unitary (Unitary.star_mem (mul_mem (h'.mem_unitary x hx') (ha x y)))).le
  rw [← star_sub, norm_star] at h2
  linarith [h.norm_sub_lt x hx y hy, h'.norm_sub_lt x hx' y hy']

/-- **The transition functions are continuous.** -/
theorem IsAdapted.continuousAt_transition (hc : ∀ x, M.Spans (c x))
    (h : M.IsAdapted c a b U m B t) (h' : M.IsAdapted c a b U' m' B' t')
    (ha : ∀ x y, a x y ∈ unitary A) {x : X} (hx : x ∈ U) (hx' : x ∈ U') :
    ContinuousAt (fun y ↦ B y * star (B' y)) x := by
  refine Metric.continuousAt_iff'.2 fun η hη ↦ ?_
  obtain ⟨ε, hε, hnear⟩ := M.exists_near_one (δ := min η (1 / 4)) (by positivity)
  have e1 : ∀ᶠ y in 𝓝 x, dist (m y) (m x) < ε / 2 :=
    (h.continuousAt x hx).eventually (Metric.ball_mem_nhds _ (half_pos hε))
  have e2 : ∀ᶠ y in 𝓝 x, dist (m' y) (m' x) < ε / 2 :=
    (h'.continuousAt x hx').eventually (Metric.ball_mem_nhds _ (half_pos hε))
  filter_upwards [e1, e2, h.isOpen.mem_nhds hx, h'.isOpen.mem_nhds hx'] with y h1 h2 hy hy'
  have hBx := h.mem_unitary x hx
  have hBx' := h'.mem_unitary x hx'
  have hBy := h.mem_unitary y hy
  have hBy' := h'.mem_unitary y hy'
  set D := B y * star (B' y) with hD
  have hDu : D ∈ unitary A := mul_mem hBy (Unitary.star_mem hBy')
  have h3 (w) : D * m' y w = m y w * D := by
    calc D * m' y w = B y * star (B' y) * (m' y w * B' y) * star (B' y) := by
          rw [mul_assoc _ (m' y w * B' y), mul_assoc (m' y w), Unitary.mul_star_self_of_mem hBy',
            mul_one]
      _ = m y w * D := by
          rw [← h'.mul_eq y hy', mul_assoc (B y), ← mul_assoc (star (B' y)),
            Unitary.star_mul_self_of_mem hBy', one_mul, h.mul_eq y hy, mul_assoc]
  have h4 (w) : c x w * star (B x) = star (B x) * m x w := by
    calc c x w * star (B x) = star (B x) * (B x * c x w) * star (B x) := by
          rw [← mul_assoc, Unitary.star_mul_self_of_mem hBx, one_mul]
      _ = star (B x) * m x w := by
          rw [h.mul_eq x hx, mul_assoc, mul_assoc, Unitary.mul_star_self_of_mem hBx, mul_one]
  have key (w) : star (B x) * D * B' x * c x w - c x w * (star (B x) * D * B' x) =
      star (B x) * (D * (m' x - m' y) w - (m x - m y) w * D) * B' x := by
    rw [mul_assoc _ (B' x), h'.mul_eq x hx', ← mul_assoc (c x w), ← mul_assoc (c x w), h4,
      _root_.sub_apply, _root_.sub_apply, mul_sub D, sub_mul _ _ D, h3]
    noncomm_ring
  obtain ⟨s, hs⟩ := hnear (star (B x) * D * B' x)
    (mul_mem (mul_mem (Unitary.star_mem hBx) hDu) hBx') fun v ↦ by
    obtain ⟨w, hw, hcw⟩ := hc x v
    rw [← hcw, ← hw, key, CStarRing.norm_mul_mem_unitary _ hBx',
      CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem hBx)]
    refine (norm_sub_le _ _).trans ?_
    rw [CStarRing.norm_mem_unitary_mul _ hDu, CStarRing.norm_mul_mem_unitary _ hDu]
    have h5 := (m' x - m' y).le_opNorm w
    have h6 := (m x - m y).le_opNorm w
    rw [← dist_eq_norm, dist_comm] at h5 h6
    nlinarith [norm_nonneg w]
  have h7 : star (B x) * D * B' x - 1 = star (B x) * (D - B x * star (B' x)) * B' x := by
    rw [mul_sub, sub_mul, ← mul_assoc (star (B x)) (B x), Unitary.star_mul_self_of_mem hBx,
      one_mul, Unitary.star_mul_self_of_mem hBx']
  have h8 : ‖star (B x) * D * B' x - 1‖ = ‖D - B x * star (B' x)‖ := by
    rw [h7, CStarRing.norm_mul_mem_unitary _ hBx',
      CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem hBx)]
  have h9 := h.norm_transition_sub h' ha hx hx' hy hy'
  rw [← hD, ← h8] at h9
  have h10 : s = 0 := by
    rcases eq_zero_or_eq_one s with rfl | rfl
    · rfl
    · have h11 := hs.trans_le (min_le_right _ _)
      rw [sgn_one, neg_one_smul, sub_neg_eq_add] at h11
      have h12 : (2 : ℝ) • (1 : A) =
          (star (B x) * D * B' x + 1) - (star (B x) * D * B' x - 1) := by
        rw [two_smul]
        abel
      have h13 := norm_sub_le (star (B x) * D * B' x + 1) (star (B x) * D * B' x - 1)
      rw [← h12, norm_smul, CStarRing.norm_one, Real.norm_two] at h13
      linarith
  rw [h10, sgn_zero, one_smul, h8] at hs
  rw [dist_eq_norm]
  exact hs.trans_le (min_le_left _ _)

end TopComb.CliffordRep
