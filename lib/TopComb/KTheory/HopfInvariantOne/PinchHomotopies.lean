module

public import TopComb.KTheory.HopfInvariant.HopfSpace

/-!
# Homotopies of one-point compactifications in homogeneous coordinates

Let `S^E` be the one-point compactification of a finite-dimensional real vector space `E`. A point
of `S^E` has homogeneous coordinates `(c, r)`, `r ≥ 0`, with the value `c / r`, and `∞` for `r = 0`.

* `TopComb.KTheory.exists_homotopy_of_homogeneous`: homotopies given by homogeneous functions of
  the coordinates.
* `TopComb.KTheory.exists_pinch_homotopies`: the identity of `S^E` is homotopic to two maps `p₁` and
  `p₂` such that for every point `u` one of the points `p₁(u)` and `p₂(u)` is `∞`.
* `TopComb.KTheory.exists_expansion`: the identity of `S^E` is homotopic to a map which is constant
  on the complement of the open unit ball.
* `TopComb.KTheory.exists_diagonal_homotopy`: the diagonal `S^E → S^E ∧ S^E = S^{E ⊕ E}` is
  homotopic to a constant map.
-/

@[expose] public section

noncomputable section

open Module Topology Filter Set
open scoped OnePoint unitInterval

namespace TopComb.KTheory

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']

/-- **Homotopies in homogeneous coordinates.** Let `C(s, c, r) ∈ E'` and `R(s, c, r) ∈ ℝ` be
continuous and homogeneous of degree one in `(c, r)`, with `R ≥ 0`, without common zeros for
`(c, r) ≠ 0`, `r ≥ 0`, and with `R(s, c, 0) = 0`. Then `(s, c / r) ↦ C(s, c, r) / R(s, c, r)` is a
continuous map `I × S^E → S^{E'}`. -/
theorem exists_homotopy_of_homogeneous [Nontrivial E] (C : I → E → ℝ → E') (R : I → E → ℝ → ℝ)
    (hC : Continuous fun p : I × E × ℝ ↦ C p.1 p.2.1 p.2.2)
    (hR : Continuous fun p : I × E × ℝ ↦ R p.1 p.2.1 p.2.2)
    (hC' : ∀ s c r t, 0 < t → C s (t • c) (t * r) = t • C s c r)
    (hR' : ∀ s c r t, 0 < t → R s (t • c) (t * r) = t * R s c r)
    (h0 : ∀ s c r, 0 ≤ r → 0 ≤ R s c r) (hR0 : ∀ s c, R s c 0 = 0)
    (h : ∀ s c r, 0 ≤ r → 0 < ‖c‖ ^ 2 + r ^ 2 → R s c r = 0 → C s c r ≠ 0) :
    ∃ H : C(I × OnePoint E, OnePoint E'), (∀ s, H (s, ∞) = ∞) ∧
      ∀ s (v : E), H (s, v) = homPoint (C s v 1) (R s v 1) := by
  let H : I × OnePoint E → OnePoint E' := fun p ↦ p.2.elim ∞ fun v ↦
    homPoint (C p.1 v 1) (R p.1 v 1)
  have key (s : I) (c : E) (r : ℝ) (hr : 0 ≤ r) :
      H (s, homPoint c r) = homPoint (C s c r) (R s c r) := by
    rcases hr.eq_or_lt with rfl | hr
    · rw [hR0, homPoint_zero, homPoint_zero]
      rfl
    · rw [homPoint_of_ne c hr.ne']
      change homPoint (C s (r⁻¹ • c) 1) (R s (r⁻¹ • c) 1) = _
      have h1 := hC' s c r r⁻¹ (inv_pos.2 hr)
      have h2 := hR' s c r r⁻¹ (inv_pos.2 hr)
      rw [inv_mul_cancel₀ hr.ne'] at h1 h2
      rw [h1, h2, homPoint_smul _ _ (inv_ne_zero hr.ne')]
  refine ⟨⟨H, continuous_of_homPoint ?_⟩, fun _ ↦ rfl, fun _ _ ↦ rfl⟩
  refine Continuous.congr ?_ fun p : I × HalfSphere E ↦ (key p.1 p.2.1.1 p.2.1.2 p.2.2.2).symm
  refine continuous_homPoint (hC.comp (by fun_prop : Continuous fun p : I × HalfSphere E ↦
    (p.1, p.2.1.1, p.2.1.2))) (hR.comp (by fun_prop : Continuous fun p : I × HalfSphere E ↦
    (p.1, p.2.1.1, p.2.1.2))) (fun p ↦ ?_) fun p ↦ h0 _ _ _ p.2.2.2
  by_cases h1 : R p.1 p.2.1.1 p.2.1.2 = 0
  · have h2 := h _ _ _ p.2.2.2 (zero_lt_one.trans_eq p.2.2.1.symm) h1
    have := norm_pos_iff.2 h2
    positivity
  · positivity

/-- A homotopy from the identity of `S^E` to a map which sends the half space `ℓ ≤ 0` to `∞`. -/
theorem exists_pinch_homotopy [Nontrivial E] (a : E) (l : E →L[ℝ] ℝ) (hl : l a = 1) :
    ∃ H : C(I × OnePoint E, OnePoint E), (∀ s, H (s, ∞) = ∞) ∧ (∀ u, H (0, u) = u) ∧
      ∀ v : E, l v ≤ 0 → H (1, v) = ∞ := by
  obtain ⟨H, h1, h2⟩ := exists_homotopy_of_homogeneous (E := E) (E' := E)
    (fun s c r ↦ c - ((s : ℝ) * r) • a)
    (fun s c r ↦ (1 - (s : ℝ)) * r + s * min r (max (l c) 0)) (by fun_prop) (by fun_prop)
    (fun s c r t _ ↦ by rw [smul_sub, smul_smul, mul_left_comm])
    (fun s c r t ht ↦ by
      have h3 : max (l (t • c)) 0 = t * max (l c) 0 := by
        rw [map_smul, smul_eq_mul, mul_max_of_nonneg _ _ ht.le, mul_zero]
      rw [h3, ← mul_min_of_nonneg _ _ ht.le]
      ring)
    (fun s c r hr ↦ add_nonneg (mul_nonneg (sub_nonneg.2 s.2.2) hr)
      (mul_nonneg s.2.1 (le_min hr (le_max_right _ _))))
    (fun s c ↦ by rw [min_eq_left (le_max_right _ _), mul_zero, mul_zero, add_zero])
    fun s c r hr hcr h h' ↦ by
      have hm : 0 ≤ min r (max (l c) 0) := le_min hr (le_max_right _ _)
      obtain ⟨h3, h4⟩ := (add_eq_zero_iff_of_nonneg (mul_nonneg (sub_nonneg.2 s.2.2) hr)
        (mul_nonneg s.2.1 hm)).1 h
      rw [sub_eq_zero] at h'
      rcases hr.eq_or_lt with rfl | hr
      · rw [mul_zero, zero_smul] at h'
        rw [h', norm_zero] at hcr
        norm_num at hcr
      · have h5 : (s : ℝ) = 1 := by
          rcases mul_eq_zero.1 h3 with h3 | h3
          · linarith
          · exact absurd h3 hr.ne'
        rw [h5, one_mul] at h4 h'
        have h6 : l c = r := by rw [h', map_smul, hl, smul_eq_mul, mul_one]
        rw [h6, max_eq_left hr.le, min_self] at h4
        exact hr.ne' h4
  refine ⟨H, h1, fun u ↦ ?_, fun v hv ↦ ?_⟩
  · induction u using OnePoint.rec with
    | infty => exact h1 0
    | coe v =>
      rw [h2]
      simp only [Icc.coe_zero, zero_mul, zero_smul, sub_zero, one_mul, add_zero, homPoint_one]
  · rw [h2, max_eq_right hv, min_eq_right zero_le_one, Icc.coe_one, sub_self, zero_mul, mul_zero,
      add_zero, homPoint_zero]

/-- **Two pinch maps.** The identity of `S^E`, `E ≠ 0`, is homotopic to two maps such that for every
point one of its two images is `∞`. -/
theorem exists_pinch_homotopies (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] :
    ∃ H₁ H₂ : C(I × OnePoint E, OnePoint E), (∀ u, H₁ (0, u) = u) ∧ (∀ u, H₂ (0, u) = u) ∧
      ∀ u, H₁ (1, u) = ∞ ∨ H₂ (1, u) = ∞ := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  obtain ⟨l, -, hl⟩ := exists_dual_vector ℝ x (norm_ne_zero_iff.2 hx)
  have h1 : l ((‖x‖⁻¹ : ℝ) • x) = 1 := by
    rw [map_smul, hl, smul_eq_mul]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)
  obtain ⟨H₁, h₁, h₁', h₁''⟩ := exists_pinch_homotopy _ l h1
  obtain ⟨H₂, h₂, h₂', h₂''⟩ := exists_pinch_homotopy (-((‖x‖⁻¹ : ℝ) • x)) (-l) (by
    rw [neg_apply, map_neg, h1, neg_neg])
  refine ⟨H₁, H₂, h₁', h₂', fun u ↦ ?_⟩
  induction u using OnePoint.rec with
  | infty => exact .inl (h₁ 1)
  | coe v =>
    rcases le_total (l v) 0 with h | h
    · exact .inl (h₁'' v h)
    · exact .inr (h₂'' v (by rw [neg_apply]; exact neg_nonpos.2 h))

/-- **Expansion of the unit ball.** The identity of `S^E`, `E ≠ 0`, is homotopic to a map which
sends the complement of the open unit ball to `∞`. -/
theorem exists_expansion (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] :
    ∃ H : C(I × OnePoint E, OnePoint E), (∀ u, H (0, u) = u) ∧ H (1, ∞) = ∞ ∧
      ∀ v : E, 1 ≤ ‖v‖ → H (1, v) = ∞ := by
  obtain ⟨H, h1, h2⟩ := exists_homotopy_of_homogeneous (E := E) (E' := E) (fun _ c _ ↦ c)
    (fun s c r ↦ (1 - (s : ℝ)) * r + s * max (r - ‖c‖) 0) (by fun_prop) (by fun_prop)
    (fun _ _ _ _ _ ↦ rfl)
    (fun s c r t ht ↦ by
      have h3 : max (t * r - ‖t • c‖) 0 = t * max (r - ‖c‖) 0 := by
        rw [norm_smul, Real.norm_of_nonneg ht.le, ← mul_sub, mul_max_of_nonneg _ _ ht.le, mul_zero]
      rw [h3]
      ring)
    (fun s c r hr ↦ add_nonneg (mul_nonneg (sub_nonneg.2 s.2.2) hr)
      (mul_nonneg s.2.1 (le_max_right _ _)))
    (fun s c ↦ by
      rw [max_eq_right (by linarith [norm_nonneg c]), mul_zero, mul_zero, add_zero])
    fun s c r hr hcr h h' ↦ by
      rw [h', norm_zero, sub_zero, max_eq_left hr] at h
      rw [h', norm_zero] at hcr
      have h3 : r = 0 := by linarith
      rw [h3] at hcr
      norm_num at hcr
  refine ⟨H, fun u ↦ ?_, h1 1, fun v hv ↦ ?_⟩
  · induction u using OnePoint.rec with
    | infty => exact h1 0
    | coe v =>
      rw [h2]
      simp only [Icc.coe_zero, zero_mul, sub_zero, one_mul, add_zero, homPoint_one]
  · rw [h2, max_eq_right (sub_nonpos.2 hv), Icc.coe_one, sub_self, zero_mul, mul_zero,
      add_zero, homPoint_zero]

/-- **The diagonal of a sphere in the smash product is null-homotopic**: for `E ≠ 0` and an
isomorphism `φ : E ⊕ E ≅ E'` the map `u ↦ φ(u, u)` from `S^E` to `S^{E'}` is homotopic to the
constant map with the value `∞`. -/
theorem exists_diagonal_homotopy [Nontrivial E] (φ : (E × E) ≃ₗ[ℝ] E') :
    ∃ G : C(I × OnePoint E, OnePoint E'), (∀ u, G (0, u) = sphereAdd φ (u, u)) ∧
      ∀ u, G (1, u) = ∞ := by
  obtain ⟨a, ha⟩ := exists_ne (0 : E)
  have hφ : Continuous φ := φ.toLinearMap.continuous_of_finiteDimensional
  obtain ⟨H, h1, h2⟩ := exists_homotopy_of_homogeneous (E := E) (E' := E')
    (fun s c r ↦ φ (c + ((s : ℝ) * r) • a, c - ((s : ℝ) * r) • a))
    (fun s _ r ↦ (1 - (s : ℝ)) * r) (by fun_prop) (by fun_prop)
    (fun s c r t _ ↦ by
      rw [← map_smul, Prod.smul_mk, smul_add, smul_sub, smul_smul, mul_left_comm t])
    (fun s c r t _ ↦ mul_left_comm _ _ _)
    (fun s c r hr ↦ mul_nonneg (sub_nonneg.2 s.2.2) hr) (fun s c ↦ mul_zero _)
    fun s c r hr hcr h h' ↦ by
      obtain ⟨h3, h4⟩ := Prod.mk.inj ((LinearEquiv.map_eq_zero_iff φ).1 h')
      have h5 : ((s : ℝ) * r) • a = 0 := by
        have h6 : (2 : ℝ) • ((s : ℝ) * r) • a = 0 := by
          rw [two_smul, ← sub_eq_zero.2 (h3.trans h4.symm)]
          abel
        exact (smul_eq_zero.1 h6).resolve_left two_ne_zero
      rw [h5, add_zero] at h3
      have h7 : (s : ℝ) * r = 0 := (smul_eq_zero.1 h5).resolve_right ha
      have h8 : r = 0 := by linarith
      rw [h3, h8, norm_zero] at hcr
      norm_num at hcr
  refine ⟨H, fun u ↦ ?_, fun u ↦ ?_⟩
  · induction u using OnePoint.rec with
    | infty => exact h1 0
    | coe v =>
      rw [h2]
      simp only [Icc.coe_zero, zero_mul, zero_smul, sub_zero, add_zero, one_mul, homPoint_one]
      rfl
  · induction u using OnePoint.rec with
    | infty => exact h1 1
    | coe v => rw [h2, Icc.coe_one, sub_self, zero_mul, homPoint_zero]

end TopComb.KTheory
