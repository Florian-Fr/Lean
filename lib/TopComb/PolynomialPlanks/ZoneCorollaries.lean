module

public import TopComb.PolynomialPlanks.ZoneEquality
public import Mathlib.Analysis.Convex.Cone.InnerDual

/-!
# Corollaries of the zone theorem

Four consequences of the theorem that zones covering the unit sphere have total width at least `π`,
from Z. Jiang, A. Polyanskii, *Proof of László Fejes Tóth's zone conjecture*, Geom. Funct. Anal. 27
(2017), 1367–1377, arXiv:1703.10550. The unit sphere is that of a Euclidean space of dimension at
least two. Caps are described by the angle to their centre.

## Main results

* `pi_div_two_le_sum_radius_of_forall_greatSphere`: if every great sphere meets one of finitely many
  caps, then the sum of the spherical radii is at least `π / 2`
* `exists_forall_mem_antipodal_cap`: `n` antipodal caps with radii of sum at least `(n - 1) π / 2`
  have a common point
* `exists_forall_pi_div_le_angle_greatSphere`: for `n` great spheres there is an open cap of radius
  `π / (2 n)` that does not meet any of them
* `exists_zone_of_centrallySymmetric`: if zones of total width `w` cover a centrally symmetric
  convex spherical domain, then one zone of width `w` covers it
* `two_mul_radius_le_sum_width_of_cap_subset_zones`: zones that cover a cap of spherical radius
  `r ≤ π / 2` have total width at least `2 r`
-/

@[expose] public section

open Module InnerProductGeometry
open scoped RealInnerProductSpace

namespace TopComb.PolynomialPlanks

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A unit vector `x` lies in the zone of half-width `δ` orthogonal to `v` if and only if its angle
to `v` differs from `π / 2` by at most `δ`. -/
theorem mem_zone_iff (hV : 2 ≤ finrank ℝ V) {v x : V} (hv : v ≠ 0) (hx : ‖x‖ = 1) {δ : ℝ} :
    (∃ y : V, ‖y‖ = 1 ∧ ⟪v, y⟫ = 0 ∧ angle x y ≤ δ) ↔ |angle v x - Real.pi / 2| ≤ δ := by
  rw [exists_angle_eq_iff_abs_angle_sub_le hV hv hx (by simp), zero_div, Real.arccos_zero]

/-- **The dual form of the zone theorem.** If every great sphere meets at least one of finitely many
caps, then the sum of the spherical radii is at least `π / 2` (Z. Jiang and A. Polyanskii,
*Proof of László Fejes Tóth's zone conjecture*, arXiv:1703.10550, the corollary on caps in
Section 1). -/
theorem pi_div_two_le_sum_radius_of_forall_greatSphere (hV : 2 ≤ finrank ℝ V) {κ : Type*}
    [Fintype κ] (u : κ → V) (r : κ → ℝ) (hu : ∀ k, u k ≠ 0) (hr : ∀ k, 0 ≤ r k)
    (h : ∀ x : V, x ≠ 0 → ∃ k, ∃ y, ‖y‖ = 1 ∧ ⟪x, y⟫ = 0 ∧ angle (u k) y ≤ r k) :
    Real.pi / 2 ≤ ∑ k, r k := by
  have h1 := pi_le_sum_width_of_forall_abs_angle_sub_le hV u hu (fun _ => Real.pi / 2) r hr (by
    intro x hx
    have hx0 : x ≠ 0 := norm_ne_zero_iff.1 (by rw [hx]; exact one_ne_zero)
    obtain ⟨k, y, -, hy, hk⟩ := h x hx0
    refine ⟨k, ?_⟩
    have h2 := abs_angle_sub_angle_le x (u k) y
    rw [(inner_eq_zero_iff_angle_eq_pi_div_two x y).1 hy, angle_comm] at h2
    exact h2.trans hk)
  rw [← Finset.mul_sum] at h1
  linarith

/-- **Antipodal caps with a common point.** Finitely many antipodal caps, that is, pairs of opposite
caps of radii `r k ≤ π / 2` around `u k` and `-u k`, have a common point if the sum of the `n`
spherical radii is at least `(n - 1) π / 2` (Z. Jiang and A. Polyanskii, *Proof of László Fejes
Tóth's zone conjecture*, arXiv:1703.10550, first corollary in Section 3). -/
theorem exists_forall_mem_antipodal_cap (hV : 2 ≤ finrank ℝ V) {κ : Type*} [Fintype κ]
    (u : κ → V) (r : κ → ℝ) (hu : ∀ k, u k ≠ 0) (hr : ∀ k, r k ≤ Real.pi / 2)
    (h : ((Fintype.card κ : ℝ) - 1) * (Real.pi / 2) ≤ ∑ k, r k) :
    ∃ x : V, ‖x‖ = 1 ∧ ∀ k, angle (u k) x ≤ r k ∨ angle (-u k) x ≤ r k := by
  classical
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  by_contra! hcon
  -- the complements are open zones, and they cover the sphere
  have hang : ∀ k (x : V), ‖x‖ = 1 → angle (u k) x = Real.arccos (⟪u k, x⟫ / ‖u k‖) := by
    intro k x hx
    rw [angle, hx, mul_one]
  have hopen : ∀ x : V, ‖x‖ = 1 → ∃ k, |angle (u k) x - Real.pi / 2| < Real.pi / 2 - r k := by
    intro x hx
    obtain ⟨k, h1, h2⟩ := hcon x hx
    rw [angle_neg_left] at h2
    exact ⟨k, abs_lt.2 ⟨by linarith, by linarith⟩⟩
  obtain ⟨x₀, hx₀, -⟩ := exists_norm_eq_one_inner_eq_zero hV 0
  obtain ⟨k₀, hk₀⟩ := hopen x₀ hx₀
  have hne : (Finset.univ : Finset κ).Nonempty := ⟨k₀, Finset.mem_univ _⟩
  -- by compactness the zones can be made smaller by a constant
  let f : V → ℝ := fun x => Finset.univ.sup' hne fun k =>
    Real.pi / 2 - r k - |Real.arccos (⟪u k, x⟫ / ‖u k‖) - Real.pi / 2|
  have hf : Continuous f := Continuous.finset_sup'_apply hne fun k _ => by fun_prop
  obtain ⟨z, hz, hzmin⟩ := (isCompact_sphere (0 : V) 1).exists_isMinOn
    ⟨x₀, mem_sphere_zero_iff_norm.2 hx₀⟩ hf.continuousOn
  have hz1 := mem_sphere_zero_iff_norm.1 hz
  have hc : 0 < f z := by
    obtain ⟨k, hk⟩ := hopen z hz1
    rw [hang k z hz1] at hk
    exact (sub_pos.2 hk).trans_le (Finset.le_sup' (fun k => Real.pi / 2 - r k -
      |Real.arccos (⟪u k, z⟫ / ‖u k‖) - Real.pi / 2|) (Finset.mem_univ k))
  have h1 := pi_le_sum_width_of_forall_abs_angle_sub_le hV u hu (fun _ => Real.pi / 2)
    (fun k => max 0 (Real.pi / 2 - r k - f z)) (fun k => le_max_left _ _) (by
      intro x hx
      obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup' hne fun k =>
        Real.pi / 2 - r k - |Real.arccos (⟪u k, x⟫ / ‖u k‖) - Real.pi / 2|
      have h2 : f z ≤ f x := hzmin (mem_sphere_zero_iff_norm.2 hx)
      change f x = _ at hk
      refine ⟨k, le_max_of_le_right ?_⟩
      rw [hang k x hx]
      linarith)
  have h2 : ∑ k, max 0 (Real.pi / 2 - r k - f z) < ∑ k, (Real.pi / 2 - r k) := by
    refine Finset.sum_lt_sum (fun k _ => max_le (by linarith [hr k]) (by linarith))
      ⟨k₀, Finset.mem_univ _, max_lt ((abs_nonneg _).trans_lt hk₀) (by linarith)⟩
  rw [← Finset.mul_sum] at h1
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
  linarith

/-- **An open cap that avoids great spheres.** For `n ≥ 1` great spheres there is an open cap of
spherical radius `π / (2 n)` that does not meet any of them: its centre `x` has angular distance at
least `π / (2 n)` from all their points (Z. Jiang and A. Polyanskii, *Proof of László Fejes Tóth's
zone conjecture*, arXiv:1703.10550, second corollary in Section 3). -/
theorem exists_forall_pi_div_le_angle_greatSphere (hV : 2 ≤ finrank ℝ V) {κ : Type*} [Fintype κ]
    [Nonempty κ] (v : κ → V) (hv : ∀ k, v k ≠ 0) :
    ∃ x : V, ‖x‖ = 1 ∧ ∀ k (y : V), ‖y‖ = 1 → ⟪v k, y⟫ = 0 →
      Real.pi / (2 * Fintype.card κ) ≤ angle x y := by
  have hn : (1 : ℝ) ≤ Fintype.card κ := by exact_mod_cast Fintype.card_pos (α := κ)
  have hπ := Real.pi_pos
  set c := Real.pi / (2 * Fintype.card κ) with hc
  have hc1 : c * Fintype.card κ = Real.pi / 2 := by rw [hc]; field_simp
  have hc0 : 0 < c := by positivity
  obtain ⟨x, hx, h⟩ := exists_forall_mem_antipodal_cap hV v (fun _ => Real.pi / 2 - c) hv
    (fun _ => by linarith)
    (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      linarith)
  refine ⟨x, hx, fun k y hy hky => ?_⟩
  have h1 := (inner_eq_zero_iff_angle_eq_pi_div_two _ _).1 hky
  rcases h k with h2 | h2
  · have h3 := angle_le_angle_add_angle (v k) x y
    linarith
  · have h3 := angle_le_angle_add_angle (-v k) x y
    rw [angle_neg_left (v k) y] at h3
    linarith

/-- **Zones that cover a cap.** Zones of half-widths `δ k` that cover a cap of spherical radius
`r ≤ π / 2` have total width at least `2 r` (Z. Jiang and A. Polyanskii, *Proof of László Fejes
Tóth's zone conjecture*, arXiv:1703.10550, last statement of the third corollary in Section 3). -/
theorem two_mul_radius_le_sum_width_of_cap_subset_zones (hV : 2 ≤ finrank ℝ V) {κ : Type*}
    [Fintype κ] (v : κ → V) (δ : κ → ℝ) (hv : ∀ k, v k ≠ 0) (hδ : ∀ k, 0 ≤ δ k) {c : V}
    (hc : c ≠ 0) {r : ℝ} (hr : r ≤ Real.pi / 2)
    (hcov : ∀ x : V, ‖x‖ = 1 → angle c x ≤ r →
      ∃ k, ∃ y, ‖y‖ = 1 ∧ ⟪v k, y⟫ = 0 ∧ angle x y ≤ δ k) :
    2 * r ≤ ∑ k, 2 * δ k := by
  have h1 := pi_le_sum_width_of_forall_abs_angle_sub_le hV (fun o : Option κ => o.elim c v)
    (by rintro (_ | k); exacts [hc, hv k]) (fun _ => Real.pi / 2)
    (fun o => o.elim (Real.pi / 2 - r) δ)
    (by rintro (_ | k); exacts [sub_nonneg.2 hr, hδ k])
    (by
      intro x hx
      by_cases h2 : angle c x ≤ r
      · obtain ⟨k, hk⟩ := hcov x hx h2
        exact ⟨some k, (mem_zone_iff hV (hv k) hx).1 hk⟩
      by_cases h3 : angle c (-x) ≤ r
      · obtain ⟨k, hk⟩ := hcov (-x) (by rw [norm_neg, hx]) h3
        have h4 := (mem_zone_iff hV (hv k) (by rw [norm_neg, hx])).1 hk
        refine ⟨some k, ?_⟩
        change |angle (v k) x - Real.pi / 2| ≤ δ k
        rw [angle_neg_right, abs_sub_comm] at h4
        convert h4 using 2
        ring
      · rw [angle_neg_right] at h3
        exact ⟨none, abs_le.2 ⟨by simp only [Option.elim]; linarith,
          by simp only [Option.elim]; linarith⟩⟩)
  rw [Fintype.sum_option] at h1
  simp only [Option.elim] at h1
  linarith

/-- The statement of `exists_zone_of_centrallySymmetric` if the centre lies in the domain. -/
theorem exists_zone_of_centrallySymmetric_of_mem (hV : 2 ≤ finrank ℝ V) {κ : Type*} [Fintype κ]
    (v : κ → V) (δ : κ → ℝ) (hv : ∀ k, v k ≠ 0) (hδ : ∀ k, 0 ≤ δ k) (K : ProperCone ℝ V) {c : V}
    (hc : ‖c‖ = 1) (hcK : c ∈ K) (hsymm : ∀ x ∈ K, (2 * ⟪x, c⟫) • c - x ∈ K)
    (hcov : ∀ x ∈ K, ‖x‖ = 1 → ∃ k, ∃ y, ‖y‖ = 1 ∧ ⟪v k, y⟫ = 0 ∧ angle x y ≤ δ k) :
    ∃ u : V, u ≠ 0 ∧ ∀ x ∈ K, ‖x‖ = 1 → ∃ y, ‖y‖ = 1 ∧ ⟪u, y⟫ = 0 ∧ angle x y ≤ ∑ k, δ k := by
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  have hc0 : c ≠ 0 := norm_ne_zero_iff.1 (by rw [hc]; exact one_ne_zero)
  -- if the total width is at least `π`, then every zone will do
  have htriv : Real.pi / 2 ≤ ∑ k, δ k → ∃ u : V, u ≠ 0 ∧ ∀ x ∈ K, ‖x‖ = 1 →
      ∃ y, ‖y‖ = 1 ∧ ⟪u, y⟫ = 0 ∧ angle x y ≤ ∑ k, δ k := by
    refine fun h => ⟨c, hc0, fun x _ hx => (mem_zone_iff hV hc0 hx).2 (le_trans ?_ h)⟩
    exact abs_le.2 ⟨by linarith [angle_nonneg c x], by linarith [angle_le_pi c x]⟩
  have hdual : ∀ x : V, (∀ u : V, ‖u‖ = 1 → u ∈ ProperCone.innerDual (K : Set V) →
      0 ≤ ⟪u, x⟫) → x ∈ K := by
    intro x h
    rw [← ProperCone.innerDual_innerDual K, ProperCone.mem_innerDual]
    intro u hu
    rcases eq_or_ne u 0 with rfl | hu0
    · simp
    · have h1 := h (‖u‖⁻¹ • u) (by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hu0)])
        ((ProperCone.innerDual (K : Set V)).smul_mem hu (inv_nonneg.2 (norm_nonneg u)))
      rw [real_inner_smul_left] at h1
      exact nonneg_of_mul_nonneg_right h1 (inv_pos.2 (norm_pos_iff.2 hu0))
  by_cases hne : ∃ u : V, ‖u‖ = 1 ∧ u ∈ ProperCone.innerDual (K : Set V)
  swap
  · -- the domain is the whole sphere
    refine htriv ?_
    have h1 := two_mul_radius_le_sum_width_of_cap_subset_zones hV v δ hv hδ hc0 le_rfl
      fun x hx _ => hcov x (hdual x fun u hu huK => absurd ⟨u, hu, huK⟩ hne) hx
    rw [← Finset.mul_sum] at h1
    linarith
  -- the supporting hyperplane with the smallest angular distance from the centre
  obtain ⟨u₀, hu₀, hu₀K⟩ := hne
  obtain ⟨u, ⟨hu, huK⟩, humin⟩ := ((isCompact_sphere (0 : V) 1).inter_right
    (ProperCone.innerDual (K : Set V)).isClosed).exists_isMinOn
    ⟨u₀, mem_sphere_zero_iff_norm.2 hu₀, hu₀K⟩
    (f := fun u : V => ⟪u, c⟫) (by fun_prop)
  rw [mem_sphere_zero_iff_norm] at hu
  have hdu : ∀ x ∈ K, 0 ≤ ⟪u, x⟫ := fun x hx => by
    rw [real_inner_comm]
    exact ProperCone.mem_innerDual.1 huK hx
  have hm0 : 0 ≤ ⟪u, c⟫ := hdu c hcK
  have hang : angle u c ≤ Real.pi / 2 := by
    rw [angle, hu, hc, mul_one, div_one]
    exact Real.arccos_le_pi_div_two.2 hm0
  have hmin : ∀ u' : V, ‖u'‖ = 1 → u' ∈ ProperCone.innerDual (K : Set V) →
      angle u' c ≤ angle u c := by
    intro u' hu' hu'K
    rw [angle, angle, hu, hu', hc, mul_one, div_one, div_one]
    exact Real.antitone_arccos (humin ⟨mem_sphere_zero_iff_norm.2 hu', hu'K⟩)
  -- the cap around `c` that touches this hyperplane lies in the domain
  have hr : Real.pi / 2 - angle u c ≤ ∑ k, δ k := by
    have h1 := two_mul_radius_le_sum_width_of_cap_subset_zones hV v δ hv hδ hc0
      (r := Real.pi / 2 - angle u c) (by linarith [angle_nonneg u c]) (by
        intro x hx hxr
        refine hcov x (hdual x fun u' hu' hu'K => ?_) hx
        have h2 := angle_le_angle_add_angle u' c x
        have h3 := hmin u' hu' hu'K
        rw [angle, hu', hx, mul_one, div_one] at h2
        exact Real.arccos_le_pi_div_two.1 (by linarith))
    rw [← Finset.mul_sum] at h1
    linarith
  set m := ⟪u, c⟫ with hm
  have hm1 : m ≤ 1 := by
    have := real_inner_le_norm u c
    rwa [hu, hc, mul_one] at this
  have hsin : Real.sin (Real.pi / 2 - angle u c) = m := by
    rw [Real.sin_pi_div_two_sub, cos_angle, hu, hc, mul_one, div_one]
  rcases hm1.eq_or_lt with hm1 | hm1
  · refine htriv (le_trans (le_of_eq ?_) hr)
    rw [angle, hu, hc, ← hm, hm1]
    simp
  -- the zone orthogonal to the projection of `u` to the orthogonal complement of `c`
  set q := √(1 - m ^ 2) with hq
  have hq2 : q ^ 2 = 1 - m ^ 2 := Real.sq_sqrt (by nlinarith)
  have hq0 : 0 < q := Real.sqrt_pos.2 (by nlinarith)
  set n := q⁻¹ • (u - m • c) with hn
  have hqn : u - m • c = q • n := by rw [hn, smul_smul, mul_inv_cancel₀ hq0.ne', one_smul]
  have hcn : ⟪c, n⟫ = 0 := by
    rw [hn, inner_smul_right, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hc,
      real_inner_comm, ← hm]
    ring
  have hnn : ‖n‖ = 1 := by
    have h1 : ⟪u - m • c, u - m • c⟫ = q ^ 2 := by
      simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        real_inner_self_eq_norm_sq, hu, hc, real_inner_comm u c, ← hm, RCLike.conj_to_real]
      rw [hq2]
      ring
    rw [real_inner_self_eq_norm_sq] at h1
    rw [hn, norm_smul, norm_inv, Real.norm_of_nonneg hq0.le,
      (sq_eq_sq₀ (norm_nonneg _) hq0.le).1 h1, inv_mul_cancel₀ hq0.ne']
  have hn0 : n ≠ 0 := norm_ne_zero_iff.1 (by rw [hnn]; exact one_ne_zero)
  refine ⟨n, hn0, fun x hxK hx => (mem_zone_iff hV hn0 hx).2 (le_trans ?_ hr)⟩
  rw [abs_angle_sub_pi_div_two_le_iff hnn hx (by linarith) (by linarith [angle_nonneg u c]), hsin]
  have h1 := hdu x hxK
  have h2 := hdu _ (hsymm x hxK)
  rw [inner_sub_right, inner_smul_right, ← hm] at h2
  have h3 : ⟪u, x⟫ = q * ⟪n, x⟫ + m * ⟪c, x⟫ := by
    rw [← real_inner_smul_left, ← real_inner_smul_left, ← inner_add_left, ← hqn, sub_add_cancel]
  have h4 : ⟪n, x⟫ ^ 2 + ⟪c, x⟫ ^ 2 ≤ 1 := by
    have h5 : 0 ≤ ‖x - (⟪n, x⟫ • n + ⟪c, x⟫ • c)‖ ^ 2 := sq_nonneg _
    rw [← real_inner_self_eq_norm_sq] at h5
    simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, real_inner_self_eq_norm_sq, hnn, hc, hx, hcn, real_inner_comm c n,
      real_inner_comm n x, real_inner_comm c x, RCLike.conj_to_real] at h5
    linarith
  rw [real_inner_comm] at h2
  generalize ⟪n, x⟫ = t at *
  generalize ⟪c, x⟫ = z at *
  rw [h3] at h1 h2
  have h5 : (q * t) ^ 2 ≤ (m * z) ^ 2 := sq_le_sq' (by linarith) (by linarith)
  have h6 : t ^ 2 ≤ m ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left h4 (sq_nonneg m)]
  exact abs_le_of_sq_le_sq h6 hm0

/-- **Zones that cover a centrally symmetric convex domain.** Let `W` be the set of unit vectors of
a closed convex cone `K`. Suppose that `W` is centrally symmetric with respect to the unit vector
`c`: with `x` it contains the vector `2⟪x, c⟫ • c - x`, for which `c` is the middle of the arc from
`x`. If finitely many zones of total width `w` cover `W`, then `W` lies in one zone of width `w`
(Z. Jiang and A. Polyanskii, *Proof of László Fejes Tóth's zone conjecture*, arXiv:1703.10550, third
corollary in Section 3). This is the case of centrally symmetric domains in a question of L. Fejes
Tóth. -/
theorem exists_zone_of_centrallySymmetric (hV : 2 ≤ finrank ℝ V) {κ : Type*} [Fintype κ]
    (v : κ → V) (δ : κ → ℝ) (hv : ∀ k, v k ≠ 0) (hδ : ∀ k, 0 ≤ δ k) (K : ProperCone ℝ V) {c : V}
    (hc : ‖c‖ = 1) (hsymm : ∀ x ∈ K, (2 * ⟪x, c⟫) • c - x ∈ K)
    (hcov : ∀ x ∈ K, ‖x‖ = 1 → ∃ k, ∃ y, ‖y‖ = 1 ∧ ⟪v k, y⟫ = 0 ∧ angle x y ≤ δ k) :
    ∃ u : V, u ≠ 0 ∧ ∀ x ∈ K, ‖x‖ = 1 → ∃ y, ‖y‖ = 1 ∧ ⟪u, y⟫ = 0 ∧ angle x y ≤ ∑ k, δ k := by
  have h1 : ∀ x ∈ K, (2 * ⟪x, c⟫) • c ∈ K := fun x hx => by
    have := K.add_mem (hsymm x hx) hx
    rwa [sub_add_cancel] at this
  by_cases h2 : ∃ x ∈ K, 0 < ⟪x, c⟫
  · obtain ⟨x, hx, h0⟩ := h2
    refine exists_zone_of_centrallySymmetric_of_mem hV v δ hv hδ K hc ?_ hsymm hcov
    have := K.smul_mem (h1 x hx) (inv_nonneg.2 (by positivity : 0 ≤ 2 * ⟪x, c⟫))
    rwa [smul_smul, inv_mul_cancel₀ (by positivity), one_smul] at this
  by_cases h3 : ∃ x ∈ K, ⟪x, c⟫ < 0
  · obtain ⟨x, hx, h0⟩ := h3
    refine exists_zone_of_centrallySymmetric_of_mem hV v δ hv hδ K (c := -c)
      (by rw [norm_neg, hc]) ?_ (fun y hy => ?_) hcov
    · have h4 : 0 < -(2 * ⟪x, c⟫) := by linarith
      have := K.smul_mem (h1 x hx) (inv_nonneg.2 h4.le)
      rwa [smul_smul, inv_neg, neg_mul, inv_mul_cancel₀ (by linarith), neg_one_smul] at this
    · have := hsymm y hy
      rwa [inner_neg_right, mul_neg, neg_smul_neg]
  · push Not at h2 h3
    have hc0 : c ≠ 0 := norm_ne_zero_iff.1 (by rw [hc]; exact one_ne_zero)
    refine ⟨c, hc0, fun x hx _ => ⟨x, ‹_›, ?_, ?_⟩⟩
    · rw [real_inner_comm]
      exact le_antisymm (h2 x hx) (h3 x hx)
    · rw [angle_self (norm_ne_zero_iff.1 (by rw [‹‖x‖ = 1›]; exact one_ne_zero))]
      exact Finset.sum_nonneg fun k _ => hδ k

end TopComb.PolynomialPlanks
