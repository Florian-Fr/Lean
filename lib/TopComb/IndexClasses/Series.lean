module

public import TopComb.IndexClasses.ComplexClasses
public import TopComb.ClassifyingSpaces.Circle.CohomologyRing
public import Mathlib.RingTheory.PowerSeries.Inverse

@[expose] public section

/-!
# Classes that are power series in a class of degree two

Let `x ∈ H²(K; ℝ)`. A sequence of classes `a_d ∈ H^d(K; ℝ)` is the power series `f` in `x` if
`a_{2k}` is the product of the coefficient `f_k` and `xᵏ` (`TopComb.IndexClasses.HasSeries`). The
stable classes of sums and complements of orthogonal complex projections correspond to products and
inverses of power series (`TopComb.IndexClasses.hasSeries_ccls_sum`,
`TopComb.IndexClasses.hasSeries_ccls_inv`).
-/

noncomputable section

open Set Function Topology Module Filter PowerSeries
open TopComb.FramedManifolds TopComb.BaseBordism

namespace TopComb.IndexClasses

variable {K K' : Type} [TopologicalSpace K] [TopologicalSpace K']

theorem cupPow_congr {m n : ℕ} (x : AbsH ℝ K 2) (h : m = n) : h ▸ cupPow x m = cupPow x n := by
  subst h
  rfl

/-- The product of two powers. -/
theorem cohomologyCup_cupPow (x : AbsH ℝ K 2) (a b n : ℕ) (hn : a + b = n)
    (h : a * 2 + b * 2 = n * 2) :
    cohomologyCup h (cupPow x a) (cupPow x b) = cupPow x n := by
  subst hn
  induction b with
  | zero => exact cohomologyCup_one_right _ _
  | succ b ih =>
    refine (cohomologyCup_assoc (add_mul a b 2).symm (Nat.succ_mul (a + b) 2).symm
      (Nat.succ_mul b 2).symm h (cupPow x a) (cupPow x b) x).symm.trans ?_
    rw [ih]
    rfl

theorem absPull_cupPow (f : C(K', K)) (x : AbsH ℝ K 2) (n : ℕ) :
    absPull f _ (cupPow x n) = cupPow (absPull f 2 x) n := by
  induction n with
  | zero => exact cohomologyMap_one (TopCat.ofHom f)
  | succ n ih => exact (cohomologyCup_absPull f _ _ _).trans (by rw [ih]; rfl)

theorem cupPow_smul (r : ℝ) (x : AbsH ℝ K 2) (n : ℕ) :
    cupPow (r • x) n = r ^ n • cupPow x n := by
  induction n with
  | zero => rw [pow_zero, one_smul]; rfl
  | succ n ih =>
    change cohomologyCup _ (cupPow (r • x) n) (r • x) = _ • cohomologyCup _ (cupPow x n) x
    rw [ih, map_smul, map_smul, LinearMap.smul_apply, smul_smul, pow_succ']

/-- **The sequence `a` is the power series `f` in `x`.** -/
def HasSeries (a : ∀ d, AbsH ℝ K d) (x : AbsH ℝ K 2) (f : PowerSeries ℝ) : Prop :=
  ∀ k, a (k * 2) = coeff k f • cupPow x k

namespace HasSeries

variable {a b : ∀ d, AbsH ℝ K d} {x : AbsH ℝ K 2} {f g : PowerSeries ℝ}

theorem absPull (h : HasSeries a x f) {φ : C(K', K)} {y : AbsH ℝ K' 2} {r : ℝ}
    (hφ : absPull φ 2 x = r • y) :
    HasSeries (fun d ↦ FramedManifolds.absPull φ d (a d)) y (rescale r f) := fun k ↦ by
  change FramedManifolds.absPull φ _ (a (k * 2)) = _
  rw [h k, map_smul, absPull_cupPow, hφ, cupPow_smul, coeff_rescale, smul_smul, mul_comm (r ^ k)]

/-- The product with a power series. -/
theorem cup_eq (a : ∀ d, AbsH ℝ K d) (hb : HasSeries b x g) (hb' : ∀ d, ¬Even d → b d = 0)
    (k : ℕ) : ∑ p : {p : ℕ × ℕ // p.1 + p.2 = k * 2},
      cohomologyCup ((add_comm _ _).trans p.2) (a p.1.2) (b p.1.1) =
      ∑ p ∈ (Finset.antidiagonal k).attach, coeff p.1.2 g •
        cohomologyCup ((add_mul _ _ 2).symm.trans (congrArg (· * 2)
          (Finset.mem_antidiagonal.1 p.2))) (a (p.1.1 * 2)) (cupPow x p.1.2) := by
  symm
  refine Finset.sum_of_injOn (fun p ↦ ⟨(p.1.2 * 2, p.1.1 * 2), ?_⟩) ?_
    (fun _ _ ↦ Finset.mem_coe.2 (Finset.mem_univ _)) ?_ ?_
  · have := Finset.mem_antidiagonal.1 p.2
    dsimp only
    omega
  · rintro ⟨⟨i, j⟩, hp⟩ - ⟨⟨i', j'⟩, hq⟩ - h
    have h₁ : j * 2 = j' * 2 := congrArg (fun z ↦ z.1.1) h
    have h₂ : i * 2 = i' * 2 := congrArg (fun z ↦ z.1.2) h
    obtain rfl : i = i' := by omega
    obtain rfl : j = j' := by omega
    rfl
  · rintro ⟨⟨m, n⟩, hp⟩ - hn
    have hp' : m + n = k * 2 := hp
    rw [show b m = 0 from hb' m fun ⟨j, hj⟩ ↦ hn ⟨⟨(k - j, j),
      Finset.mem_antidiagonal.2 (by omega)⟩,
      Finset.mem_coe.2 (Finset.mem_attach _ _), Subtype.ext (Prod.ext ?_ ?_)⟩, map_zero]
    · change j * 2 = m
      omega
    · change (k - j) * 2 = n
      omega
  · rintro ⟨⟨i, j⟩, hp⟩ -
    change _ = cohomologyCup _ (a (i * 2)) (b (j * 2))
    rw [hb j, map_smul]

/-- The product of two power series. -/
theorem cup (ha : HasSeries a x f) (hb : HasSeries b x g) (hb' : ∀ d, ¬Even d → b d = 0) :
    HasSeries (fun D ↦ ∑ p : {p : ℕ × ℕ // p.1 + p.2 = D},
      cohomologyCup ((add_comm _ _).trans p.2) (a p.1.2) (b p.1.1)) x (f * g) := fun k ↦ by
  refine (cup_eq a hb hb' k).trans ?_
  rw [coeff_mul, Finset.sum_smul,
    ← Finset.sum_attach (Finset.antidiagonal k) fun i ↦ (coeff i.1 f * coeff i.2 g) • cupPow x k]
  refine Finset.sum_congr (M := AbsH ℝ K (k * 2)) rfl fun p _ ↦ ?_
  rw [ha, map_smul, LinearMap.smul_apply, smul_smul, mul_comm (coeff p.1.2 g),
    cohomologyCup_cupPow x _ _ k (Finset.mem_antidiagonal.1 p.2)]

/-- **Division of power series.** -/
theorem of_cup (hb : HasSeries b x g) (hb' : ∀ d, ¬Even d → b d = 0)
    (h : HasSeries (fun D ↦ ∑ p : {p : ℕ × ℕ // p.1 + p.2 = D},
      cohomologyCup ((add_comm _ _).trans p.2) (a p.1.2) (b p.1.1)) x 1)
    (hg : constantCoeff g = 1) : HasSeries a x g⁻¹ := by
  have hg' : g⁻¹ * g = 1 := PowerSeries.inv_mul_cancel g (by rw [hg]; exact one_ne_zero)
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  have h₁ := (cup_eq a hb hb' k).symm.trans (h k)
  rw [← hg', coeff_mul, Finset.sum_smul,
    ← Finset.sum_attach (Finset.antidiagonal k) fun i ↦ (coeff i.1 g⁻¹ * coeff i.2 g) • cupPow x k,
    ← sub_eq_zero, ← Finset.sum_sub_distrib, Finset.sum_eq_single ⟨(k, 0), by simp⟩] at h₁
  · have h₂ : coeff 0 g = 1 := (coeff_zero_eq_constantCoeff_apply g).trans hg
    dsimp only at h₁
    rw [h₂, one_smul, mul_one, sub_eq_zero] at h₁
    exact (cohomologyCup_one_right _ _).symm.trans h₁
  · rintro ⟨⟨i, j⟩, hp⟩ - hne
    have hp' := Finset.mem_antidiagonal.1 hp
    dsimp only at hp' ⊢
    have hj : j ≠ 0 := by
      rintro rfl
      obtain rfl : i = k := hp'
      exact hne rfl
    rw [ih i (by omega), map_smul, LinearMap.smul_apply, smul_smul, mul_comm (coeff j g),
      cohomologyCup_cupPow x _ _ k hp', sub_self]
  · exact fun h ↦ absurd (Finset.mem_attach _ _) h

end HasSeries

variable [CompactSpace K] [PathConnectedSpace K] {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E]

theorem ccls_odd {P : C(K, E →L[ℂ] E)} (hP : ∀ x, IsIdempotentElem (P x)) (d : ℕ) (hd : ¬Even d) :
    ccls P hP d = 0 :=
  ccls_eq_zero hP fun h ↦ hd (even_iff_two_dvd.2 ((by norm_num : 2 ∣ 4).trans h))

omit [CompactSpace K] [PathConnectedSpace K] in
/-- The class of a constant bundle. -/
theorem hasSeries_of_eq_zero {a : ∀ d, AbsH ℝ K d} (h₀ : a 0 = cohomologyOne)
    (h : ∀ d, d ≠ 0 → a d = 0) (x : AbsH ℝ K 2) : HasSeries a x 1 := fun k ↦ by
  rcases k with - | k
  · rw [coeff_zero_eq_constantCoeff, map_one, one_smul]
    exact h₀
  · rw [h _ (by omega), coeff_one, ite_eq_right k.succ_ne_zero, zero_smul]

variable [∀ q, FiniteDimensional ℝ (AbsH ℝ K q)]

/-- **Classes of complements.** -/
theorem hasSeries_ccls_inv {P Q : C(K, E →L[ℂ] E)} (hP : ∀ x, IsIdempotentElem (P x))
    (hQ : ∀ x, IsIdempotentElem (Q x)) (h : ∀ x v, P x v + Q x v = v) {x : AbsH ℝ K 2}
    {g : PowerSeries ℝ} (hg : constantCoeff g = 1) (hs : HasSeries (ccls Q hQ) x g) :
    HasSeries (ccls P hP) x g⁻¹ := by
  have hQP (y v) : Q y (P y v) = 0 := by
    have := h y (P y v)
    rwa [show P y (P y v) = P y v from congrArg (fun φ : E →L[ℂ] E ↦ φ v) (hP y),
      add_eq_left] at this
  have hPQ (y v) : P y (Q y v) = 0 := by
    have := h y (Q y v)
    rwa [show Q y (Q y v) = Q y v from congrArg (fun φ : E →L[ℂ] E ↦ φ v) (hQ y),
      add_eq_right] at this
  have h₁ (y : K) : IsIdempotentElem ((.const K (1 : E →L[ℂ] E) : C(K, E →L[ℂ] E)) y) :=
    ContinuousLinearMap.ext fun _ ↦ rfl
  refine .of_cup hs (ccls_odd hQ) ?_ hg
  have := hasSeries_of_eq_zero (ccls_zero h₁) (fun d hd ↦ ccls_one h₁ (fun _ _ ↦ rfl) hd) x
  exact fun k ↦ (ccls_add hP hQ h₁ (fun y v ↦ (h y v).symm) hPQ hQP _).symm.trans (this k)

/-- **Classes of sums of orthogonal projections.** -/
theorem hasSeries_ccls_sum {ι : Type} (s : Finset ι) {P : ι → C(K, E →L[ℂ] E)}
    (hP : ∀ i x, IsIdempotentElem (P i x)) (h : ∀ i j, i ≠ j → ∀ x v, P i x (P j x v) = 0)
    {x : AbsH ℝ K 2} {f : ι → PowerSeries ℝ} (hs : ∀ i, HasSeries (ccls (P i) (hP i)) x (f i)) :
    ∃ hR : ∀ y, IsIdempotentElem ((∑ i ∈ s, P i) y),
      HasSeries (ccls (∑ i ∈ s, P i) hR) x (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h₀ (y : K) : IsIdempotentElem ((0 : C(K, E →L[ℂ] E)) y) :=
      ContinuousLinearMap.ext fun _ ↦ rfl
    have h₁ (y : K) : IsIdempotentElem ((.const K (1 : E →L[ℂ] E) : C(K, E →L[ℂ] E)) y) :=
      ContinuousLinearMap.ext fun _ ↦ rfl
    refine ⟨h₀, ?_⟩
    have := hasSeries_ccls_inv h₀ h₁ (fun y v ↦ zero_add v) (map_one _) (hasSeries_of_eq_zero
      (ccls_zero h₁) (fun d hd ↦ ccls_one h₁ (fun _ _ ↦ rfl) hd) x)
    rwa [show (1 : PowerSeries ℝ)⁻¹ = 1 from
      ((PowerSeries.eq_inv_iff_mul_eq_one (by simp)).2 (one_mul 1)).symm] at this
  | insert i s hi ih =>
    obtain ⟨hR, h₂⟩ := ih
    have hsum (y : K) (v : E) : (∑ j ∈ s, P j) y v = ∑ j ∈ s, P j y v := by
      rw [ContinuousMap.sum_apply, sum_apply]
    have hne {j} (hj : j ∈ s) : i ≠ j := fun h ↦ hi (h ▸ hj)
    have h₃ (y : K) (v : E) : P i y ((∑ j ∈ s, P j) y v) = 0 := by
      rw [hsum, map_sum]
      exact Finset.sum_eq_zero fun j hj ↦ h i j (hne hj) y v
    have h₄ (y : K) (v : E) : (∑ j ∈ s, P j) y (P i y v) = 0 := by
      rw [hsum]
      exact Finset.sum_eq_zero fun j hj ↦ h j i (hne hj).symm y v
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    have h₅ (y : K) : IsIdempotentElem ((P i + ∑ j ∈ s, P j) y) := by
      have e₁ : P i y * (∑ j ∈ s, P j) y = 0 := ContinuousLinearMap.ext (h₃ y)
      have e₂ : (∑ j ∈ s, P j) y * P i y = 0 := ContinuousLinearMap.ext (h₄ y)
      change (P i y + (∑ j ∈ s, P j) y) * (P i y + (∑ j ∈ s, P j) y) = _
      rw [mul_add, add_mul, add_mul, e₁, e₂, (hP i y).eq, (hR y).eq, add_zero, zero_add]
      rfl
    exact ⟨h₅, fun k ↦ (ccls_add (hP i) hR h₅ (fun _ _ ↦ rfl) h₃ h₄ _).trans
      ((hs i).cup h₂ (ccls_odd hR) k)⟩

end TopComb.IndexClasses
