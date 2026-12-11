module

public import TopComb.Unknot.Lemma20

@[expose] public section

/-!
# Non-vertical simplices and sunniness from double points

* `TopComb.affineIndependent_fst_of_finite_fibres`: a geometric simplex inside a set `X` that
  meets every vertical line in finitely many points (Lemma 22 (ii)) is non-vertical. Its vertex
  projections are affinely independent.
* `TopComb.doublePts`, `TopComb.sunny_of_not_mem_doublePts`: a removed point that shares its
  vertical line with no other point of `X` is never overshadowed by a subset of `X`.
-/

noncomputable section

open Set Finset

namespace TopComb

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Non-verticality.** A simplex inside a set with finite vertical fibres is non-vertical. -/
theorem affineIndependent_fst_of_finite_fibres {k : ℕ} {c : Fin (k + 1) → F × ℝ}
    (hc : AffineIndependent ℝ c) {X : Set (F × ℝ)} (hX : convexHull ℝ (range c) ⊆ X)
    (hfin : ∀ y : F, {q ∈ X | q.1 = y}.Finite) : AffineIndependent ℝ fun i => (c i).1 := by
  by_contra hdep
  rw [affineIndependent_iff_eq_of_fintype_affineCombination_eq] at hdep
  push Not at hdep
  obtain ⟨w₁, w₂, h₁, h₂, heq, hne⟩ := hdep
  set p : Fin (k + 1) → F := fun i => (c i).1
  set d : Fin (k + 1) → ℝ := w₁ - w₂
  set β : Fin (k + 1) → ℝ := fun _ => 1 / (k + 1)
  have hk : (0 : ℝ) < k + 1 := by positivity
  have hβsum : ∑ i, β i = 1 := by
    simp only [β, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
  have hdsum : ∑ i, d i = 0 := by
    simp only [d, Pi.sub_apply, Finset.sum_sub_distrib, h₁, h₂, sub_self]
  have hdne : d ≠ 0 := fun h => hne (sub_eq_zero.1 h)
  -- a bound on `d`
  set M : ℝ := 1 + ∑ i, |d i|
  have hM : 0 < M := by
    have := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => abs_nonneg (d i))
    simp only [M]
    linarith
  have hdM : ∀ i, |d i| ≤ M := fun i => by
    have := Finset.single_le_sum (fun j _ => abs_nonneg (d j)) (Finset.mem_univ i)
    simp only [M]
    linarith
  set ε : ℝ := 1 / ((k + 1) * M)
  have hε : 0 < ε := by positivity
  -- the family of weights `β + t d`, `t ∈ (-ε, ε)`
  have hwt : ∀ t ∈ Ioo (-ε) ε, β + t • d ∈ modelSimplex k := by
    intro t ht
    refine ⟨fun i => ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, β]
      have h1 : |t * d i| < 1 / (k + 1) := by
        rw [abs_mul]
        calc |t| * |d i| ≤ |t| * M := mul_le_mul_of_nonneg_left (hdM i) (abs_nonneg t)
          _ < ε * M := mul_lt_mul_of_pos_right (abs_lt.2 ht) hM
          _ = 1 / (k + 1) := by simp only [ε]; field_simp
      have := neg_abs_le (t * d i)
      linarith
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hdsum, mul_zero, add_zero, hβsum]
  have hsum1 : ∀ t : ℝ, ∑ i, (β + t • d) i = 1 := fun t => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hdsum, mul_zero, add_zero, hβsum]
  -- the projection of `baryMap c (β + t d)` does not depend on `t`
  have hproj : ∀ t : ℝ, (simplexBaryMap c (β + t • d)).1 = (simplexBaryMap c β).1 := by
    intro t
    have hd0 : ∑ i, d i • p i = 0 := by
      have e1 := (Finset.affineCombination_eq_linear_combination Finset.univ p w₁ h₁)
      have e2 := (Finset.affineCombination_eq_linear_combination Finset.univ p w₂ h₂)
      simp only [d, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, ← e1, ← e2, heq, sub_self]
    rw [fst_simplexBaryMap, fst_simplexBaryMap, simplexBaryMap_add, simplexBaryMap_smul]
    have : simplexBaryMap p d = 0 := by rw [simplexBaryMap_apply]; exact hd0
    rw [this, smul_zero, add_zero]
  -- distinct parameters give distinct points
  have hinj : InjOn (fun t : ℝ => simplexBaryMap c (β + t • d)) (Ioo (-ε) ε) := by
    intro t ht s hs hts
    simp only at hts
    rw [simplexBaryMap_eq_affineCombination c (hsum1 t),
      simplexBaryMap_eq_affineCombination c (hsum1 s)] at hts
    have := (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ c).1 hc _ _
      (hsum1 t) (hsum1 s) hts
    obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
      by_contra h
      push Not at h
      exact hdne (funext h)
    have hi' := congrFun this i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_right_inj] at hi'
    exact mul_right_cancel₀ hi hi'
  -- infinitely many points of `X` on one vertical line
  have hsub : (fun t : ℝ => simplexBaryMap c (β + t • d)) '' Ioo (-ε) ε ⊆
      {q ∈ X | q.1 = (simplexBaryMap c β).1} := by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨hX ?_, hproj t⟩
    rw [← simplexBaryMap_image_modelSimplex]
    exact ⟨_, hwt t ht, rfl⟩
  have hinf : ((fun t : ℝ => simplexBaryMap c (β + t • d)) '' Ioo (-ε) ε).Infinite :=
    (Set.Ioo_infinite (by linarith)).image hinj
  exact hinf ((hfin _).subset hsub)

/-- The **double points** of `X`: points sharing their vertical line with another point of `X`. -/
def doublePts (X : Set (F × ℝ)) : Set (F × ℝ) :=
  {x ∈ X | ∃ y ∈ X, y ≠ x ∧ y.1 = x.1}

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
/-- **Sunniness off the double points.** A point of `X` that is not a double point is overshadowed
by no other point of any subset of `X`. -/
theorem sunny_of_not_mem_doublePts {X Y : Set (F × ℝ)} (hYX : Y ⊆ X) {q : F × ℝ} (hqX : q ∈ X)
    (hq : q ∉ doublePts X) {p : F × ℝ} (hp : p ∈ Y) (hpq : p.1 = q.1) : p = q := by
  by_contra hne
  exact hq ⟨hqX, p, hYX hp, hne, hpq⟩

end TopComb
