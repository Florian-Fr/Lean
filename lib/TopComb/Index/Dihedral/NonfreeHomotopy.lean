module

public import TopComb.Index.Hyperoctahedral.Avoid
public import TopComb.Index.Products.SphereStrata
public import Mathlib.Algebra.GroupWithZero.Units.Fintype

@[expose] public section

/-!
# Homotopies of antipodal maps into a punctured representation

Two equivariant maps from `Sⁿ` to a punctured real representation are equivariantly homotopic
when the representation has dimension greater than `n + 1`
(`TopComb.AntipodalHomotopy.exists_nonzero_homotopy`). The maps and the resulting homotopy are
defined on the Euclidean ambient space; nonvanishing is required only on the unit sphere.

The proof applies finite-group avoidance to the linear homotopy. The dimension estimate is the
one-factor instance of the estimate for coordinate strata in products of spheres.
Short straight paths restore the two endpoints exactly. The homotopy on the diagonal is used by
the dihedral zero theorem without a sign condition (`exists_zero_unshielded`).
-/

noncomputable section

open Set Metric Module

namespace TopComb.AntipodalHomotopy

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The antipodal source action and an arbitrary linear involution on the target. -/
private def action {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (T : Y →L[ℝ] Y) (hT : Function.Involutive T) : Hyperoctahedral.GrpAct ℤˣ X Y where
  A u := if u = 1 then ContinuousLinearMap.id ℝ X else -ContinuousLinearMap.id ℝ X
  T u := if u = 1 then ContinuousLinearMap.id ℝ Y else T
  A_one := by intro x; simp
  A_mul := by
    intro u v x
    rcases Int.units_eq_one_or u with rfl | rfl <;>
      rcases Int.units_eq_one_or v with rfl | rfl <;> simp
  T_one := by intro y; simp
  T_mul := by
    intro u v y
    rcases Int.units_eq_one_or u with rfl | rfl <;>
      rcases Int.units_eq_one_or v with rfl | rfl <;> simp
    exact (hT y).symm

private theorem action_equivariant_iff {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (T : Y →L[ℝ] Y) (hT : Function.Involutive T)
    {H : ℝ × X → Y} :
    (action (X := X) T hT).Equivariant H ↔ ∀ t x, H (t, -x) = T (H (t, x)) := by
  constructor
  · intro h t x
    simpa [action] using h (-1) t x
  · intro h u t x
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp [action, h]

/-- A time interval times an `n`-sphere has differentiable images of Hausdorff dimension at
most `n + 1`. This is the one-factor case of the coordinate-stratum estimate. -/
theorem dimH_image_Icc_prod_sphere_le {n : ℕ}
    {g : ℝ × EuclideanSpace ℝ (Fin (n + 1)) → Y} (hg : Differentiable ℝ g) :
    dimH (g '' (Icc (0 : ℝ) 1 ×ˢ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) ≤
      (n + 1 : ℕ) := by
  let dims : Fin 1 → ℕ := fun _ => n
  let s : ∀ i, Finset (Fin (dims i + 1)) := fun _ => ∅
  let g' : ℝ × Products.SphereAmbient dims → Y := fun p => g (p.1, p.2 0)
  have hg' : Differentiable ℝ g' := by fun_prop
  have hsub : g '' (Icc (0 : ℝ) 1 ×ˢ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ⊆
      g' '' (Icc (0 : ℝ) 1 ×ˢ Products.sphereStratum dims s) := by
    rintro _ ⟨⟨t, x⟩, ⟨ht, hx⟩, rfl⟩
    refine ⟨(t, fun _ => x), ⟨ht, ?_⟩, rfl⟩
    simpa [Products.sphereStratum, dims, s] using mem_sphere_zero_iff_norm.1 hx
  refine (dimH_mono hsub).trans ?_
  simpa [dims, s, Nat.add_comm] using
    Products.SphereStratum.dimH_image_Icc_prod_le s hg'

omit [NormedSpace ℝ Y] in
private theorem exists_margin {X : Type*} [TopologicalSpace X] {S : Set X}
    (hS : IsCompact S) {f : X → Y} (hf : Continuous f) (hnz : ∀ x ∈ S, f x ≠ 0) :
    ∃ μ > 0, ∀ x ∈ S, μ ≤ ‖f x‖ := by
  rcases S.eq_empty_or_nonempty with hS0 | hSne
  · exact ⟨1, one_pos, by simp [hS0]⟩
  · obtain ⟨x, hx, hxmin⟩ := hS.exists_isMinOn hSne
      (continuous_norm.comp hf).continuousOn
    exact ⟨‖f x‖, norm_pos_iff.2 (hnz x hx), fun y hy => hxmin hy⟩

private theorem segment_ne_zero {u v : Y} (huv : ‖v - u‖ < ‖u‖) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : (1 - t) • u + t • v ≠ 0 := by
  have hdist : ‖((1 - t) • u + t • v) - u‖ < ‖u‖ := by
    rw [show ((1 - t) • u + t • v) - u = t • (v - u) by module,
      norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt huv
  intro hzero
  simp [hzero] at hdist

/-- **Equivariant homotopy into a punctured representation.** Let `T` be a linear involution
on a finite-dimensional real space whose dimension exceeds `n + 1`. Two continuous maps on
the ambient space of `Sⁿ`, antipodal with respect to `T` and nonzero on the unit sphere, are
joined by a continuous equivariant homotopy with the exact endpoints and no zero on the sphere.
This supplies the antipodal homotopy step of Proposition 5.3 of arXiv:2210.15423.
-/
theorem exists_nonzero_homotopy [FiniteDimensional ℝ Y] {n : ℕ}
    (T : Y →L[ℝ] Y) (hT : Function.Involutive T)
    (hdim : n + 1 < finrank ℝ Y)
    {f g : EuclideanSpace ℝ (Fin (n + 1)) → Y} (hf : Continuous f) (hg : Continuous g)
    (hfe : ∀ x, f (-x) = T (f x)) (hge : ∀ x, g (-x) = T (g x))
    (hfn : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, f x ≠ 0)
    (hgn : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, g x ≠ 0) :
    ∃ H : ℝ × EuclideanSpace ℝ (Fin (n + 1)) → Y,
      Continuous H ∧ (∀ t x, H (t, -x) = T (H (t, x))) ∧
      (∀ x, H (0, x) = f x) ∧ (∀ x, H (1, x) = g x) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        H (t, x) ≠ 0 := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let D := action (X := E) T hT
  let S : Set E := sphere 0 1
  have hS : IsCompact S := isCompact_sphere 0 1
  obtain ⟨μ, hμ, hμf⟩ := exists_margin hS hf hfn
  obtain ⟨ν, hν, hνg⟩ := exists_margin hS hg hgn
  let η := min μ ν / 2
  have hη : 0 < η := by positivity
  let L : ℝ × E → Y := fun p => (1 - p.1) • f p.2 + p.1 • g p.2
  have hLc : Continuous L := by fun_prop
  have hLe : D.Equivariant L := (action_equivariant_iff T hT).2 fun t x => by
    simp only [L, hfe, hge, map_add, map_smul]
  have hfree : ∀ x ∈ S, D.Free x := by
    intro x hx u hu hfix
    have hu' : u = -1 := (Int.units_eq_one_or u).resolve_left hu
    have hneg : -x = x := by simpa [D, action, hu'] using hfix
    have hx0 : x = 0 := by
      ext i
      exact neg_eq_self.mp (congrArg (fun v : E => v i) hneg)
    simp [S, hx0] at hx
  have hdense (q : ℝ × E → Y) (hq : Differentiable ℝ q) :
      Dense (q '' (Icc (0 : ℝ) 1 ×ˢ S))ᶜ := by
    apply dense_compl_of_dimH_lt_finrank
    exact (dimH_image_Icc_prod_sphere_le hq).trans_lt (Nat.cast_lt.2 hdim)
  obtain ⟨K, hKc, hKe, hKL, hKn⟩ := D.exists_avoid hLc hLe hS hfree hdense hη
  have hKe' := (action_equivariant_iff T hT).1 hKe
  have hK0 (x : E) (hx : x ∈ S) : ‖K (0, x) - f x‖ < ‖f x‖ := by
    have h := hKL (0, x)
    simp only [L, sub_zero, one_smul, zero_smul, add_zero] at h
    exact h.trans_le ((by dsimp [η]; linarith [min_le_left μ ν] : η ≤ μ).trans (hμf x hx))
  have hK1 (x : E) (hx : x ∈ S) : ‖K (1, x) - g x‖ < ‖g x‖ := by
    have h := hKL (1, x)
    simp only [L, sub_self, zero_smul, one_smul, zero_add] at h
    exact h.trans_le ((by dsimp [η]; linarith [min_le_right μ ν] : η ≤ ν).trans (hνg x hx))
  let A : ℝ × E → Y := fun p => (1 - 3 * p.1) • f p.2 + (3 * p.1) • K (0, p.2)
  let B : ℝ × E → Y := fun p => K (3 * p.1 - 1, p.2)
  let C : ℝ × E → Y := fun p => (1 - (3 * p.1 - 2)) • K (1, p.2) +
    (3 * p.1 - 2) • g p.2
  let H : ℝ × E → Y := fun p => if p.1 ≤ 1 / 3 then A p
    else if p.1 ≤ 2 / 3 then B p else C p
  have hAc : Continuous A := by fun_prop
  have hBc : Continuous B := by fun_prop
  have hCc : Continuous C := by fun_prop
  have hBC : Continuous fun p : ℝ × E => if p.1 ≤ 2 / 3 then B p else C p :=
    hBc.if_le hCc continuous_fst continuous_const fun p hp => by
      norm_num [B, C, hp]
  have hHc : Continuous H := hAc.if_le hBC continuous_fst continuous_const fun p hp => by
    norm_num [A, B, C, hp]
  refine ⟨H, hHc, ?_, ?_, ?_, ?_⟩
  · intro t x
    dsimp [H, A, B, C]
    split_ifs <;> simp only [hfe, hge, hKe', map_add, map_smul]
  · intro x
    norm_num [H, A]
  · intro x
    norm_num [H, C]
  · intro t ht x hx
    by_cases hta : t ≤ 1 / 3
    · simp only [H, hta, ite_true, A]
      exact segment_ne_zero (hK0 x hx) ⟨by linarith [ht.1], by linarith⟩
    · by_cases htb : t ≤ 2 / 3
      · simp only [H, hta, ite_false, htb, ite_true, B]
        exact hKn _ ⟨by linarith, by linarith⟩ x hx
      · simp only [H, hta, ite_false, htb, C]
        have hpath := segment_ne_zero (hK1 x hx)
          (t := 1 - (3 * t - 2)) ⟨by linarith [ht.2], by linarith⟩
        convert hpath using 1; module

/-- The antipodal homotopy step of Proposition 5.3 of arXiv:2210.15423 may fix the origin when
both endpoints vanish there. The correction is supported inside the unit ball, so nonvanishing
on its boundary is preserved. -/
theorem exists_nonzero_homotopy_zero [FiniteDimensional ℝ Y] {n : ℕ}
    (T : Y →L[ℝ] Y) (hT : Function.Involutive T)
    (hdim : n + 1 < finrank ℝ Y)
    {f g : EuclideanSpace ℝ (Fin (n + 1)) → Y} (hf : Continuous f) (hg : Continuous g)
    (hfe : ∀ x, f (-x) = T (f x)) (hge : ∀ x, g (-x) = T (g x))
    (hf0 : f 0 = 0) (hg0 : g 0 = 0)
    (hfn : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, f x ≠ 0)
    (hgn : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, g x ≠ 0) :
    ∃ H : ℝ × EuclideanSpace ℝ (Fin (n + 1)) → Y,
      Continuous H ∧ (∀ t x, H (t, -x) = T (H (t, x))) ∧
      (∀ x, H (0, x) = f x) ∧ (∀ x, H (1, x) = g x) ∧ (∀ t, H (t, 0) = 0) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        H (t, x) ≠ 0 := by
  obtain ⟨H, hHc, hHe, hH0, hH1, hHn⟩ :=
    exists_nonzero_homotopy T hT hdim hf hg hfe hge hfn hgn
  let K : ℝ × EuclideanSpace ℝ (Fin (n + 1)) → Y :=
    fun p => H p - max 0 (1 - ‖p.2‖) • H (p.1, 0)
  have he0 (t : ℝ) : T (H (t, 0)) = H (t, 0) := by simpa using (hHe t 0).symm
  refine ⟨K, by fun_prop, ?_, ?_, ?_, ?_, ?_⟩
  · intro t x
    simp only [K, norm_neg, hHe, map_sub, map_smul, he0]
  · intro x
    simp [K, hH0, hf0]
  · intro x
    simp [K, hH1, hg0]
  · intro t
    simp [K]
  · intro t ht x hx
    simpa [K, mem_sphere_zero_iff_norm.1 hx] using hHn t ht x hx

end TopComb.AntipodalHomotopy
