module

public import TopComb.PLTop.Whitney.MidCols
public import TopComb.PLTop.Whitney.TubeAvoid

@[expose] public section

/-!
# Bad parameters for the avoidance by the core

The segment rail `A₁ t = c' + (t - t₃) e'` of the core of the injective Whitney move
(`PLTop/Whitney/MidIndep.lean`, `π = (c', e')`) is chosen generic. Two further conditions on `π`:

* `exists_bad_band`: the open bands `0 < σ < 2` of the middle core miss a Lipschitz image `f(P)`
  (the points of `F` or of `G`) for `π` outside a set of dimension `≤ 2 + dim P + dim V`
  (`dimH_bad_point_le`, `PLTop/Whitney/TubeAvoid.lean`, once on each band);
* `exists_bad_lift`: near the ends the `c`-rail leaves the plane of the slab in the direction
  `c' - m`; for `π` outside a set of dimension `≤ dim V + dim Z + 1` this direction is independent
  of a given `n` and a given sheet `range A` (`n ∉ range A`), so that the lifted core meets the sheet
  of `G` only where the lift vanishes (`planeLift_eq_gsheet`, `PLTop/Whitney/PlanarAvoid.lean`).
-/

noncomputable section

open Set Metric Module

namespace TopComb

namespace InjMove

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Generic lift directions.** -/
theorem exists_bad_lift {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ Z] (n m : V) (A : Z →L[ℝ] V)
    (hA : ∀ (b : ℝ) (z : Z), b • n + A z = 0 → b = 0) :
    ∃ B : Set (V × V), dimH B ≤ (finrank ℝ V + finrank ℝ Z + 1 : ℕ) ∧
      ∀ π ∉ B, ∀ (b r : ℝ) (z : Z), b • n + r • (π.1 - m) + A z = 0 → b = 0 ∧ r = 0 := by
  set K : ℝ × Z →L[ℝ] V := (ContinuousLinearMap.fst ℝ ℝ Z).smulRight n +
    A.comp (ContinuousLinearMap.snd ℝ ℝ Z) with hK
  have hKa : ∀ y : ℝ × Z, K y = y.1 • n + A y.2 := fun y => by simp [hK]
  set Aop : V → (ℝ × Z) →ₗ[ℝ] V × V := fun _ => (LinearMap.inl ℝ V V).comp
    (K : ℝ × Z →ₗ[ℝ] V) with hAop
  have hAopa : ∀ x y, Aop x y = (K y, (0 : V)) := fun _ _ => rfl
  set B : Set (V × V) := {e | ∃ x ∈ (univ : Set V), ∃ y, e = Aop x y + (m, x)} with hB
  refine ⟨B, ?_, fun π hπ b r z h0 => ?_⟩
  · refine (dimH_image_lin_le (LA := 0) (MA := ‖K‖) (Lb := 1) le_rfl (norm_nonneg _) zero_le_one
      (fun x _ x' _ y => by simp [hAopa x y, hAopa x' y])
      (fun x _ y => ?_) (fun x _ x' _ => ?_)).trans (le_of_eq ?_)
    · rw [hAopa x y, Prod.norm_def, norm_zero]
      exact max_le (K.le_opNorm y) (by positivity)
    · rw [Prod.mk_sub_mk, sub_self, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _),
        one_mul, dist_eq_norm]
    · rw [Module.finrank_prod, Module.finrank_self]
      congr 1; ring
  by_cases hr : r = 0
  · subst hr
    rw [zero_smul, add_zero] at h0
    exact ⟨hA b z h0, rfl⟩
  exfalso
  refine hπ ⟨π.2, mem_univ _, (-b / r, -(1 / r) • z), ?_⟩
  have e1 : r • (π.1 - m) = -(b • n + A z) := by
    rw [← sub_eq_zero, sub_neg_eq_add, ← h0]; abel
  have e2 : π.1 - m = r⁻¹ • (r • (π.1 - m)) := by
    rw [smul_smul, inv_mul_cancel₀ hr, one_smul]
  rw [hAopa π.2, Prod.mk_add_mk, zero_add, hKa]
  refine Prod.ext ?_ rfl
  simp only
  rw [← sub_eq_iff_eq_add, e2, e1, map_smul]
  module

/-- **The open bands of the middle core avoid a Lipschitz image** for generic `π`. -/
theorem exists_bad_band [FiniteDimensional ℝ V] {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] {P : Set X} {f : X → V} {α A₂ A₃ : ℝ → V}
    {t₀ t₁ t₃ L C : ℝ} (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hf : ∀ u ∈ P, ∀ u' ∈ P, ‖f u - f u'‖ ≤ L * dist u u') (hfb : ∀ u ∈ P, ‖f u‖ ≤ C)
    (hα : ∀ t ∈ Icc t₀ t₁, ∀ t' ∈ Icc t₀ t₁,
      ‖α t - α t'‖ ≤ L * |t - t'| ∧ ‖A₂ t - A₂ t'‖ ≤ L * |t - t'|)
    (hαb : ∀ t ∈ Icc t₀ t₁, ‖α t‖ ≤ C ∧ ‖A₂ t‖ ≤ C ∧ |t - t₃| ≤ C) :
    ∃ B : Set (V × V), dimH B ≤ (2 + finrank ℝ X + finrank ℝ V : ℕ) ∧
      ∀ π ∉ B, ∀ t ∈ Icc t₀ t₁, ∀ σ ∈ Ioo (0 : ℝ) 2, ∀ u ∈ P,
        railW 3 (midRail α A₂ A₃ t₃ π) (t, σ) ≠ f u := by
  have hd : ∀ x x' : ℝ × ℝ × X, |x.1 - x'.1| ≤ dist x x' ∧ |x.2.1 - x'.2.1| ≤ dist x x' ∧
      dist x.2.2 x'.2.2 ≤ dist x x' := fun x x' =>
    ⟨(Real.dist_eq _ _).symm.trans_le (dist_fst_le' x x'),
      (Real.dist_eq _ _).symm.trans_le ((dist_fst_le' x.2 x'.2).trans (dist_snd_le' x x')),
      (dist_snd_le' x.2 x'.2).trans (dist_snd_le' x x')⟩
  have hfin : finrank ℝ (ℝ × ℝ × X) = 2 + finrank ℝ X := by
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self]; ring
  -- the common constants
  set L' := 2 * L + C + 1 with hL'
  set C' := 2 * C + 2 with hC'
  have hL'0 : 0 ≤ L' := by positivity
  have hC'0 : 0 ≤ C' := by positivity
  -- one band: `κ • A₁ = f u - λ • R` with `κ, λ` affine in `σ`
  have band : ∀ (R : ℝ → V) (lo : ℝ) (κ lam : ℝ → ℝ),
      (∀ t ∈ Icc t₀ t₁, ∀ t' ∈ Icc t₀ t₁, ‖R t - R t'‖ ≤ L * |t - t'|) →
      (∀ t ∈ Icc t₀ t₁, ‖R t‖ ≤ C) →
      (∀ σ σ', |κ σ - κ σ'| ≤ |σ - σ'|) → (∀ σ σ', |lam σ - lam σ'| ≤ |σ - σ'|) →
      (∀ σ ∈ Icc lo (lo + 1), |κ σ| ≤ 2 ∧ |lam σ| ≤ 1) →
      dimH {π : V × V | ∃ x : ℝ × ℝ × X, x ∈ Icc t₀ t₁ ×ˢ (Icc lo (lo + 1) ×ˢ P) ∧
        κ x.2.1 ≠ 0 ∧
        κ x.2.1 • (π.1 + (x.1 - t₃) • π.2) = f x.2.2 - lam x.2.1 • R x.1} ≤
        (2 + finrank ℝ X + finrank ℝ V : ℕ) := by
    intro R lo κ lam hR hRb hκ hlam hb
    rw [← hfin]
    refine dimH_bad_point_le (κ := fun x : ℝ × ℝ × X => κ x.2.1)
      (s := fun x : ℝ × ℝ × X => x.1 - t₃)
      (b := fun x : ℝ × ℝ × X => f x.2.2 - lam x.2.1 • R x.1) hL'0 hC'0 (fun x _ x' _ => ?_) (fun x hx => ?_)
      (fun x _ x' _ => ?_) (fun x hx => ?_) (fun x hx x' hx' => ?_) (fun x hx => ?_)
    · have := hd x x'
      exact (hκ _ _).trans (this.2.1.trans (le_mul_of_one_le_left dist_nonneg (by linarith)))
    · exact (hb _ hx.2.1).1.trans (by linarith)
    · have := hd x x'
      rw [sub_sub_sub_cancel_right]
      exact this.1.trans (le_mul_of_one_le_left dist_nonneg (by linarith))
    · exact (hαb _ hx.1).2.2.trans (by linarith)
    · obtain ⟨h1, h2, h3⟩ := hd x x'
      have e : f x.2.2 - lam x.2.1 • R x.1 - (f x'.2.2 - lam x'.2.1 • R x'.1) =
          (f x.2.2 - f x'.2.2) - ((lam x.2.1 - lam x'.2.1) • R x.1 +
            lam x'.2.1 • (R x.1 - R x'.1)) := by module
      rw [e]
      refine (norm_sub_le _ _).trans ?_
      have n1 := hf _ hx.2.2 _ hx'.2.2
      have n2 : ‖(lam x.2.1 - lam x'.2.1) • R x.1‖ ≤ dist x x' * C := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul ((hlam _ _).trans h2) (hRb _ hx.1) (norm_nonneg _) dist_nonneg
      have n3 : ‖lam x'.2.1 • (R x.1 - R x'.1)‖ ≤ 1 * (L * dist x x') := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hb _ hx'.2.1).2 ((hR _ hx.1 _ hx'.1).trans
          (mul_le_mul_of_nonneg_left h1 hL)) (norm_nonneg _) zero_le_one
      have n4 := norm_add_le ((lam x.2.1 - lam x'.2.1) • R x.1) (lam x'.2.1 • (R x.1 - R x'.1))
      have n5 : L * dist x.2.2 x'.2.2 ≤ L * dist x x' := mul_le_mul_of_nonneg_left h3 hL
      nlinarith [dist_nonneg (x := x) (y := x')]
    · refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs]
      have := mul_le_mul (hb _ hx.2.1).2 (hRb _ hx.1) (norm_nonneg _) zero_le_one
      have := hfb _ hx.2.2
      linarith
  have h1 := band α 0 (fun σ => σ) (fun σ => 1 - σ) (fun t ht t' ht' => (hα t ht t' ht').1)
    (fun t ht => (hαb t ht).1) (fun _ _ => le_rfl)
    (fun σ σ' => by rw [show 1 - σ - (1 - σ') = -(σ - σ') by ring, abs_neg])
    (fun σ hσ => ⟨by rw [abs_le]; constructor <;> linarith [hσ.1, hσ.2],
      by rw [abs_le]; constructor <;> linarith [hσ.1, hσ.2]⟩)
  have h2 := band A₂ 1 (fun σ => 2 - σ) (fun σ => σ - 1) (fun t ht t' ht' => (hα t ht t' ht').2)
    (fun t ht => (hαb t ht).2.1)
    (fun σ σ' => by rw [show 2 - σ - (2 - σ') = -(σ - σ') by ring, abs_neg])
    (fun σ σ' => by rw [show σ - 1 - (σ' - 1) = σ - σ' by ring])
    (fun σ hσ => ⟨by rw [abs_le]; constructor <;> linarith [hσ.1, hσ.2],
      by rw [abs_le]; constructor <;> linarith [hσ.1, hσ.2]⟩)
  refine ⟨_, (dimH_union _ _).trans_le (max_le h1 h2), fun π hπ t ht σ hσ u hu he => hπ ?_⟩
  rcases le_total σ 1 with hσ1 | hσ1
  · left
    refine ⟨(t, σ, u), ⟨ht, ⟨hσ.1.le, by norm_num; exact hσ1⟩, hu⟩, hσ.1.ne', ?_⟩
    rw [railW_band (j := 0) (by norm_num) _ t (by norm_num; exact ⟨hσ.1.le, hσ1⟩), railU] at he
    simp only [midRail, Nat.cast_zero, sub_zero] at he
    rw [← he]; module
  · right
    refine ⟨(t, σ, u), ⟨ht, ⟨hσ1, by norm_num; exact hσ.2.le⟩, hu⟩,
      by simp only; linarith [hσ.2], ?_⟩
    rw [railW_band (j := 1) (by norm_num) _ t (by norm_num; exact ⟨hσ1, hσ.2.le⟩), railU] at he
    simp only [midRail, Nat.cast_one] at he
    rw [← he]; module

end InjMove

end TopComb
