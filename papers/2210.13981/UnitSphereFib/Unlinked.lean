module

public import UnitSphereFib.SphereGeometry
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-!
# Unit spheres that are not interlaced are not linked

* `UnitSphere.exists_isParam`: every unit sphere has a parametrization by the unit sphere of
  `ℝ^{n+1}`.
* `UnitSphere.nullhomotopicIn_of_forall`: a family of spheres `c + r(t) W-sphere + s(t) u`
  starting at `S` and ending at a point, avoiding `A`, makes every parametrization of `S`
  null-homotopic in `ℝ^d ∖ A`.
* `UnitSphere.nullhomotopicIn_of_not_isInterlaced`: if `n + 2 ≤ d` and the disjoint unit spheres
  `S₁`, `S₂` are not interlaced, then every parametrization of `S₁` is null-homotopic in
  `ℝ^d ∖ S₂`. If `S₂` does not meet the plane `P₁` of `S₁` inside `S₁`, contract `S₁` radially
  to its center; if `S₂` does not meet `P₁` outside `S₁`, blow `S₁` up within `P₁` to a large
  radius, translate it orthogonally to `P₁` far away (this uses `d ≥ n + 2`), and contract it
  there.
-/

noncomputable section

open Set Module

namespace UnitSphereFib

variable {d n : ℕ}

namespace UnitSphere

/-- Every unit sphere has a parametrization by the unit sphere of `ℝ^{n+1}`. -/
theorem exists_isParam (S : UnitSphere d n) : ∃ e, S.IsParam e := by
  let b : OrthonormalBasis (Fin (n + 1)) ℝ S.plane :=
    (stdOrthonormalBasis ℝ S.plane).reindex (finCongr S.finrank_plane)
  refine ⟨S.plane.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry, ?_⟩
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact (b.repr.symm y).2
  · intro hx
    exact ⟨b.repr ⟨x, hx⟩, by simp⟩

theorem IsParam.mem_plane {S : UnitSphere d n} {e : Euc (n + 1) →ₗᵢ[ℝ] Euc d} (he : S.IsParam e)
    (y : Euc (n + 1)) : e y ∈ S.plane := by
  rw [← he]; exact ⟨y, rfl⟩

theorem param_mem_carrier {S : UnitSphere d n} {e : Euc (n + 1) →ₗᵢ[ℝ] Euc d} (he : S.IsParam e)
    (x : Metric.sphere (0 : Euc (n + 1)) 1) : S.param e x ∈ S.carrier := by
  refine ⟨?_, ?_⟩ <;> rw [param_apply, add_sub_cancel_left]
  · exact he.mem_plane _
  · rw [e.norm_map]; simp

/-- **Null-homotopy by a family of spheres.** Let `r, s` be continuous with `r 0 = 1`,
`s 0 = 0`, `r 1 = 0`, and suppose the spheres `c + r(t) w + s(t) u`, `w ∈ W`, `‖w‖ = 1`, avoid
`A` for `t ∈ [0, 1]`. Then every parametrization of `S` is null-homotopic in `ℝ^d ∖ A`. -/
theorem nullhomotopicIn_of_forall (S : UnitSphere d n) {e : Euc (n + 1) →ₗᵢ[ℝ] Euc d}
    (he : S.IsParam e) (A : Set (Euc d)) (u : Euc d) {r s : ℝ → ℝ} (hr : Continuous r)
    (hs : Continuous s) (hr0 : r 0 = 1) (hs0 : s 0 = 0) (hr1 : r 1 = 0)
    (havoid : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w ∈ S.plane, ‖w‖ = 1 → S.center + r t • w + s t • u ∉ A) :
    NullhomotopicIn (S.param e) A := by
  refine ⟨⟨fun p => S.center + r p.1 • e p.2 + s p.1 • u, by fun_prop⟩, ?_, ?_, ?_⟩
  · intro x; simp [hr0, hs0, param_apply]
  · exact ⟨S.center + s 1 • u, fun x => by simp [hr1]⟩
  · intro t x
    refine havoid t t.2 _ (he.mem_plane _) ?_
    rw [e.norm_map]; simp

variable {S₁ S₂ : UnitSphere d n}

/-- If no point of `S₂` in the plane of `S₁` lies inside `S₁`, every parametrization of `S₁`
is null-homotopic in `ℝ^d ∖ S₂` (radial contraction to the center). -/
theorem nullhomotopicIn_of_forall_one_le (hdisj : Disjoint S₁.carrier S₂.carrier)
    (h : ∀ x ∈ S₂.carrier, x ∈ S₁.affinePlane → 1 ≤ ‖x - S₁.center‖)
    {e : Euc (n + 1) →ₗᵢ[ℝ] Euc d} (he : S₁.IsParam e) :
    NullhomotopicIn (S₁.param e) S₂.carrier := by
  refine S₁.nullhomotopicIn_of_forall he _ 0 (r := fun t => 1 - t) (s := fun _ => 0)
    (by fun_prop) continuous_const (by simp) rfl (by simp) ?_
  intro t ht w hw hw1 hy
  simp only [smul_zero, add_zero] at hy
  have hP : S₁.center + (1 - t) • w ∈ S₁.affinePlane := by
    rw [mem_affinePlane, add_sub_cancel_left]; exact S₁.plane.smul_mem _ hw
  have h1 := h _ hy hP
  rw [add_sub_cancel_left, norm_smul, hw1, mul_one, Real.norm_of_nonneg (by linarith [ht.2])]
    at h1
  have ht0 : t = 0 := by linarith [ht.1]
  subst ht0
  refine Set.disjoint_left.1 hdisj ⟨?_, ?_⟩ hy <;> simp [hw, hw1]

/-- The clamp `max 0 (min 1 x)` of `x` to `[0, 1]`. -/
private def clamp01 (x : ℝ) : ℝ := max 0 (min 1 x)

private theorem continuous_clamp01 : Continuous clamp01 := by
  unfold clamp01; fun_prop

private theorem clamp01_of_nonpos {x : ℝ} (hx : x ≤ 0) : clamp01 x = 0 := by
  unfold clamp01; rw [min_eq_right (by linarith), max_eq_left hx]

private theorem clamp01_of_one_le {x : ℝ} (hx : 1 ≤ x) : clamp01 x = 1 := by
  unfold clamp01; rw [min_eq_left hx, max_eq_right zero_le_one]

private theorem clamp01_nonneg (x : ℝ) : 0 ≤ clamp01 x := le_max_left _ _

/-- A unit vector orthogonal to the subspace of `S`, for `n + 2 ≤ d`. -/
theorem exists_unit_mem_orthogonal (S : UnitSphere d n) (hd : n + 2 ≤ d) :
    ∃ u ∈ S.planeᗮ, ‖u‖ = 1 := by
  have hfin := S.plane.finrank_add_finrank_orthogonal
  rw [S.finrank_plane, finrank_euclideanSpace_fin] at hfin
  have hpos : 0 < finrank ℝ S.planeᗮ := by omega
  have : Nontrivial S.planeᗮ := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨v, hv⟩ := exists_ne (0 : S.planeᗮ)
  refine ⟨‖(v : Euc d)‖⁻¹ • (v : Euc d), S.planeᗮ.smul_mem _ v.2, ?_⟩
  have hv' : (v : Euc d) ≠ 0 := by simpa using hv
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv')]

/-- If no point of `S₂` in the plane of `S₁` lies outside `S₁` and `n + 2 ≤ d`, every
parametrization of `S₁` is null-homotopic in `ℝ^d ∖ S₂`: blow `S₁` up within its plane to the
radius `R = ‖c₁ − c₂‖ + 2`, translate it by `R u`, `u` a unit vector orthogonal to the plane, and
contract it about `c₁ + R u`. All spheres after the blow-up stay at distance at least `R`
from `c₁`, hence miss `S₂`. -/
theorem nullhomotopicIn_of_forall_le_one (hd : n + 2 ≤ d)
    (hdisj : Disjoint S₁.carrier S₂.carrier)
    (h : ∀ x ∈ S₂.carrier, x ∈ S₁.affinePlane → ‖x - S₁.center‖ ≤ 1)
    {e : Euc (n + 1) →ₗᵢ[ℝ] Euc d} (he : S₁.IsParam e) :
    NullhomotopicIn (S₁.param e) S₂.carrier := by
  obtain ⟨u, hu, hu1⟩ := S₁.exists_unit_mem_orthogonal hd
  set R := ‖S₁.center - S₂.center‖ + 2 with hR
  have hR2 : 2 ≤ R := by rw [hR]; linarith [norm_nonneg (S₁.center - S₂.center)]
  refine S₁.nullhomotopicIn_of_forall he _ u
    (r := fun t => (1 + (R - 1) * clamp01 (3 * t)) * (1 - clamp01 (3 * t - 2)))
    (s := fun t => R * clamp01 (3 * t - 1))
    (by have := continuous_clamp01; fun_prop) (by have := continuous_clamp01; fun_prop)
    (by simp [clamp01_of_nonpos])
    (by show R * clamp01 (3 * 0 - 1) = 0; rw [clamp01_of_nonpos (by norm_num), mul_zero])
    (by
      show (1 + (R - 1) * clamp01 (3 * 1)) * (1 - clamp01 (3 * 1 - 2)) = 0
      rw [clamp01_of_one_le (x := 3 * 1 - 2) (by norm_num)]; ring) ?_
  intro t ht w hw hw1 hy
  set r := (1 + (R - 1) * clamp01 (3 * t)) * (1 - clamp01 (3 * t - 2))
  set s := R * clamp01 (3 * t - 1)
  set y := S₁.center + r • w + s • u
  have hwu : inner ℝ w u = 0 := S₁.plane.inner_right_of_mem_orthogonal hw hu
  have hnorm : ‖y - S₁.center‖ ^ 2 = r ^ 2 + s ^ 2 := by
    have : y - S₁.center = r • w + s • u := by simp only [y]; abel
    rw [this, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, hwu, norm_smul,
      norm_smul, hw1, hu1, Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one, sq_abs,
      sq_abs]
    ring
  -- far from `c₁` means off `S₂`
  have hfar : R ≤ ‖y - S₁.center‖ → False := by
    intro hRy
    have h1 : ‖y - S₂.center‖ = 1 := hy.2
    have := norm_sub_le_norm_sub_add_norm_sub y S₂.center S₁.center
    rw [norm_sub_rev S₂.center S₁.center] at this
    linarith
  rcases le_or_gt t (1 / 3) with ht1 | ht1
  · -- blow-up: a sphere of radius `r ≥ 1` in the plane of `S₁`
    have hs : s = 0 := by
      simp only [s]; rw [clamp01_of_nonpos (x := 3 * t - 1) (by linarith), mul_zero]
    have hr : r = 1 + (R - 1) * clamp01 (3 * t) := by
      simp only [r]; rw [clamp01_of_nonpos (x := 3 * t - 2) (by linarith), sub_zero, mul_one]
    have hr1 : 1 ≤ r := by
      rw [hr]; nlinarith [clamp01_nonneg (3 * t)]
    have hyc : y - S₁.center = r • w := by simp only [y, hs]; simp
    have hP : y ∈ S₁.affinePlane := by
      rw [mem_affinePlane, hyc]; exact S₁.plane.smul_mem _ hw
    have hyn : ‖y - S₁.center‖ = r := by
      rw [hyc, norm_smul, hw1, mul_one, Real.norm_of_nonneg (by linarith)]
    have := h y hy hP
    have hr1' : r = 1 := by linarith
    refine Set.disjoint_left.1 hdisj ⟨?_, ?_⟩ hy
    · rw [hyc]; exact S₁.plane.smul_mem _ hw
    · rw [hyn, hr1']
  · have hc1 : clamp01 (3 * t) = 1 := clamp01_of_one_le (by linarith)
    apply hfar
    have hRsq : R ^ 2 ≤ ‖y - S₁.center‖ ^ 2 := by
      rw [hnorm]
      rcases le_or_gt t (2 / 3) with ht2 | ht2
      · have : r = R := by
          simp only [r]; rw [hc1, clamp01_of_nonpos (x := 3 * t - 2) (by linarith)]; ring
        rw [this]; nlinarith
      · have : s = R := by
          simp only [s]; rw [clamp01_of_one_le (x := 3 * t - 1) (by linarith), mul_one]
        rw [this]; nlinarith
    nlinarith [norm_nonneg (y - S₁.center)]

/-- **Lemma 2.1, unlinked direction.** If `n + 2 ≤ d` and the disjoint unit spheres `S₁`, `S₂`
are not interlaced, then every parametrization of `S₁` is null-homotopic in `ℝ^d ∖ S₂`. -/
theorem nullhomotopicIn_of_not_isInterlaced (hd : n + 2 ≤ d)
    (hdisj : Disjoint S₁.carrier S₂.carrier) (h : ¬ IsInterlaced S₁ S₂)
    {e : Euc (n + 1) →ₗᵢ[ℝ] Euc d} (he : S₁.IsParam e) :
    NullhomotopicIn (S₁.param e) S₂.carrier := by
  rcases not_isInterlaced hdisj h with h' | h'
  · exact nullhomotopicIn_of_forall_one_le hdisj h' he
  · exact nullhomotopicIn_of_forall_le_one hd hdisj h' he

/-- Linked unit spheres are interlaced, for `n + 2 ≤ d`. -/
theorem isInterlaced_of_linked (hd : n + 2 ≤ d) (h : Linked S₁ S₂) : IsInterlaced S₁ S₂ := by
  by_contra hI
  obtain ⟨hdisj, e, he, hne⟩ := h
  exact hne (nullhomotopicIn_of_not_isInterlaced hd hdisj hI he)

end UnitSphere

end UnitSphereFib
