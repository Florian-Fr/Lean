module

public import TopComb.ChernCharacter.TensorPowerSums
public import TopComb.ChernCharacter.EulerComparison
public import TopComb.ChernCharacter.LogSeries
public import TopComb.IndexClasses.TensorLines

/-!
# The stable class as a multiplicative class

The stable classes `ccls_d(E) ∈ Hᵈ(K; ℝ)` of a complex vector bundle, normalized by the index of the
complex projective spaces, are the values of a multiplicative class of Chern classes. Its
characteristic series is `(x / tanh x)⁻¹` in the variable `± σ⁻¹ x`, up to a given degree.

* `IndexClasses.cclsSeries`: the classes `ccls_{2k}` as a power series over the even cohomology,
  with `cclsSeries_add` (multiplicativity) and `cclsSeries_comp` (naturality);
* `IndexClasses.exists_characteristicSeries`: the characteristic series;
* `IndexClasses.evenClass_ccls_of_powerSum_eq_zero`: if the power sums `s_i(E)`, `0 < i < 2k`,
  vanish, then `ccls_{4k}(E)` is the multiple `- σ^{-2k} 2^{2k+1} (2^{2k-1} - 1) λ_k` of
  `s_{2k}(E)`, and the classes of lower positive degree vanish.
-/

@[expose] public section

noncomputable section

open Set Function Topology Module PowerSeries CategoryTheory TauCeti
open TopComb.FramedManifolds TopComb.BaseBordism TopComb.Geometry TopComb.ChernCharacter
open TopComb.ComplexProjectionBundle (thomScale thomScale_ne_zero linesBundle hasRank_linesBundle
  exists_chernClass_linesBundle)

namespace TopComb.IndexClasses

section Series

variable {K K' : Type} [TopologicalSpace K] [CompactSpace K] [PathConnectedSpace K]
  [TopologicalSpace K'] [CompactSpace K'] [PathConnectedSpace K'] {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/-- The stable classes of a family of projections as a power series over the even cohomology. -/
def cclsSeries (P : C(K, E →L[ℂ] E)) (hP : ∀ x, IsIdempotentElem (P x)) :
    (EvenCohomology ℝ (TopCat.of K))⟦X⟧ :=
  .mk fun k ↦ evenClass (Nat.even_mul.2 (.inr even_two)) (ccls P hP (k * 2))

/-- Naturality of the series. -/
theorem cclsSeries_comp {P : C(K, E →L[ℂ] E)} (hP : ∀ x, IsIdempotentElem (P x)) (f : C(K', K)) :
    cclsSeries (P.comp f) (fun x ↦ hP (f x)) =
      PowerSeries.map (evenMap (TopCat.ofHom f)).toRingHom (cclsSeries P hP) := by
  ext k : 1
  rw [cclsSeries, cclsSeries, coeff_map, coeff_mk, coeff_mk, ccls_comp]
  exact (evenMap_evenClass _ _ _).symm

/-- The series of a constant family. -/
theorem cclsSeries_one {P : C(K, E →L[ℂ] E)} (hP : ∀ x, IsIdempotentElem (P x))
    (h : ∀ x v, P x v = v) : cclsSeries P hP = 1 := by
  ext k : 1
  rw [cclsSeries, coeff_mk, coeff_one]
  split_ifs with hk
  · subst hk
    exact (congrArg _ (ccls_zero hP)).trans evenClass_one
  · rw [ccls_one hP h (by omega), map_zero]

variable [∀ q, FiniteDimensional ℝ (AbsH ℝ K q)]

/-- **Multiplicativity** of the series for sums of orthogonal projections. -/
theorem cclsSeries_add {P Q R : C(K, E →L[ℂ] E)} (hP : ∀ x, IsIdempotentElem (P x))
    (hQ : ∀ x, IsIdempotentElem (Q x)) (hR : ∀ x, IsIdempotentElem (R x))
    (h : ∀ x v, R x v = P x v + Q x v) (hPQ : ∀ x v, P x (Q x v) = 0)
    (hQP : ∀ x v, Q x (P x v) = 0) :
    cclsSeries R hR = cclsSeries P hP * cclsSeries Q hQ := by
  ext k : 1
  rw [coeff_mul]
  simp only [cclsSeries, coeff_mk]
  rw [ccls_add hP hQ hR h hPQ hQP, map_sum]
  rw [← Finset.sum_attach (Finset.HasAntidiagonal.antidiagonal k) fun i : ℕ × ℕ ↦
    evenClass (Nat.even_mul.2 (.inr even_two)) (ccls P hP (i.1 * 2)) *
      evenClass (Nat.even_mul.2 (.inr even_two)) (ccls Q hQ (i.2 * 2))]
  symm
  refine Finset.sum_of_injOn (fun p ↦ ⟨(p.1.2 * 2, p.1.1 * 2), ?_⟩) ?_
    (fun _ _ ↦ Finset.mem_coe.2 (Finset.mem_univ _)) ?_ ?_
  · have := Finset.HasAntidiagonal.mem_antidiagonal.1 p.2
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
    rw [show ccls Q hQ m = 0 from ccls_odd hQ m fun ⟨j, hj⟩ ↦ hn ⟨⟨(k - j, j),
      Finset.HasAntidiagonal.mem_antidiagonal.2 (by omega)⟩,
      Finset.mem_coe.2 (Finset.mem_attach _ _), Subtype.ext (Prod.ext ?_ ?_)⟩, map_zero, map_zero]
    · change j * 2 = m
      omega
    · change (k - j) * 2 = n
      omega
  · rintro ⟨⟨i, j⟩, hp⟩ -
    exact evenClass_mul _ _ _ _ _ _

/-- The series of the sum of orthogonal projections. -/
theorem exists_cclsSeries_sum {ι : Type} (s : Finset ι) {P : ι → C(K, E →L[ℂ] E)}
    (hP : ∀ i x, IsIdempotentElem (P i x)) (h : ∀ i j, i ≠ j → ∀ x v, P i x (P j x v) = 0) :
    ∃ hR : ∀ y, IsIdempotentElem ((∑ i ∈ s, P i) y),
      cclsSeries (∑ i ∈ s, P i) hR = ∏ i ∈ s, cclsSeries (P i) (hP i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h₀ (y : K) : IsIdempotentElem ((0 : C(K, E →L[ℂ] E)) y) :=
      ContinuousLinearMap.ext fun _ ↦ rfl
    have h₁ (y : K) : IsIdempotentElem ((.const K (1 : E →L[ℂ] E) : C(K, E →L[ℂ] E)) y) :=
      ContinuousLinearMap.ext fun _ ↦ rfl
    refine ⟨h₀, ?_⟩
    have h₂ := cclsSeries_add h₀ h₁ h₁ (fun y v ↦ (zero_add v).symm) (fun _ _ ↦ rfl)
      fun _ _ ↦ rfl
    rwa [cclsSeries_one h₁ fun _ _ ↦ rfl, mul_one, eq_comm] at h₂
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
      rw [mul_add, add_mul, add_mul, e₁, e₂, add_zero, zero_add, hP i y, hR y]
      rfl
    exact ⟨h₅, (cclsSeries_add (hP i) hR h₅ (fun _ _ ↦ rfl) h₃ h₄).trans (congrArg _ h₂)⟩

end Series

/-! ### Line bundles -/

theorem ext_pr {K V : Type} [TopologicalSpace K] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {E F : ComplexProjectionBundle K V} (h : E.pr = F.pr) : E = F := by
  cases E
  cases F
  cases h
  rfl

/-- **The map of a line bundle** in `ℂᵐ` to the projective space. -/
theorem exists_lineMap {K : Type} [TopologicalSpace K] {m : ℕ}
    {L : ComplexProjectionBundle K (ComplexEuclidean m)} (hL : L.HasRank 1) :
    ∃ f : C(K, ComplexLines m), L = (linesBundle m).pullback f := by
  have h (x : K) : ∃ l : ComplexLines m, lineProj m l = L.pr x := by
    refine ⟨.mk'' (L.fiber x) (hL x), ContinuousLinearMap.ext fun v ↦ ?_⟩
    change (Projectivization.mk'' (L.fiber x) (hL x)).submodule.starProjection v = _
    simp only [Projectivization.submodule_mk'']
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (L.pr_mem x v) fun w hw ↦ ?_
    rw [inner_sub_left, L.symm, L.mem_fiber.1 hw, sub_self]
  choose f hf using h
  have h₁ : IsClosedEmbedding (lineProj m) :=
    (lineProj m).continuous.isClosedEmbedding injective_lineProj
  refine ⟨⟨f, h₁.isInducing.continuous_iff.2 (by
    convert L.pr.continuous using 1
    exact funext hf)⟩, ?_⟩
  exact ext_pr (ContinuousMap.ext fun x ↦ (hf x).symm)

theorem evenClass_cupPow {K : Type} [TopologicalSpace K] (x : AbsH ℝ K 2) (k : ℕ) :
    evenClass (K := ℝ) (X := TopCat.of K) (Nat.even_mul.2 (.inr even_two)) (cupPow x k) =
      evenClass even_two x ^ k := by
  induction k with
  | zero => exact evenClass_one
  | succ k ih =>
    rw [pow_succ, ← ih]
    exact (evenClass_mul _ _ _ _ _ _).symm

theorem smul_pow_eq {A : Type} [CommRing A] [Algebra ℝ A] (x : A) {s : ℝ} (hs : s ≠ 0) (c : ℝ)
    (k : ℕ) : c • x ^ k = (s • x) ^ k * algebraMap ℝ A (s⁻¹ ^ k * c) := by
  rw [mul_comm, ← Algebra.smul_def, smul_pow, smul_smul, inv_pow, mul_right_comm,
    inv_mul_cancel₀ (pow_ne_zero k hs), one_mul]

/-- The series of a line bundle in `ℂᴹ⁺¹`. -/
theorem cclsSeries_line {M : ℕ} {s : ℝ} (hs₀ : s ≠ 0) {f : ℝ⟦X⟧}
    (hc : (hasRank_linesBundle (M + 1)).chernClass ℝ 1 = s • tautClass M)
    (hs : HasSeries (ccls (lineProj (M + 1)) isIdempotentElem_lineProj) (tautClass M) f)
    {K : Type} [TopologicalSpace K] [CompactSpace K] [PathConnectedSpace K]
    {L : ComplexProjectionBundle K (ComplexEuclidean (M + 1))} (hL : L.HasRank 1) :
    cclsSeries L.pr L.isIdempotentElem_pr = rescale (hL.evenChern ℝ 1)
      (PowerSeries.map (algebraMap ℝ _) (rescale s⁻¹ f)) := by
  obtain ⟨φ, rfl⟩ := exists_lineMap hL
  have hl := hasRank_linesBundle (M + 1)
  ext k : 1
  rw [coeff_rescale, coeff_map, coeff_rescale]
  let t : EvenCohomology ℝ (TopCat.of (ComplexLines (M + 1))) := evenClass even_two (tautClass M)
  have h₀ : (hasRank_linesBundle (M + 1)).evenChern ℝ 1 = s • t := by
    rw [ComplexProjectionBundle.HasRank.evenChern, hc]
    exact map_smul (evenClass even_two) s (tautClass M)
  have h₁ : hL.evenChern ℝ 1 = evenMap (TopCat.ofHom φ) (s • t) := by
    rw [← h₀, ComplexProjectionBundle.HasRank.evenChern,
      ComplexProjectionBundle.HasRank.evenChern, hl.chernClass_pullback ℝ φ 1, evenMap_evenClass]
  have h₂ := congrArg (coeff k) (cclsSeries_comp isIdempotentElem_lineProj φ)
  refine h₂.trans ?_
  rw [coeff_map, cclsSeries, coeff_mk, hs k, map_smul, evenClass_cupPow]
  change evenMap (TopCat.ofHom φ) (coeff k f • t ^ k) = _
  rw [h₁, smul_pow_eq t hs₀, map_mul, map_pow, AlgHom.commutes]

/-- **The series of the stable classes**: for each `M` there is a power series `h` with constant
term `1` such that the stable classes of all bundles in `ℂᴹ⁺¹` are given by the multiplicative class
with the characteristic series `h`, and `1 / h` agrees up to degree `M` with `x / tanh x` in the
variable `s⁻¹ x`, `s = ± σ`. -/
theorem exists_characteristicSeries (M : ℕ) : ∃ (s : ℝ) (h : ℝ⟦X⟧),
    (s = thomScale ∨ s = -thomScale) ∧ constantCoeff h = 1 ∧
      (∀ k ≤ M, coeff k h⁻¹ = coeff k (rescale s⁻¹ (hirzebruchLSeries ℝ))) ∧
      ∀ {K : Type} [TopologicalSpace K] [CompactSpace K] [PathConnectedSpace K]
        [∀ q, FiniteDimensional ℝ (AbsH ℝ K q)]
        {E : ComplexProjectionBundle K (ComplexEuclidean (M + 1))} {r : ℕ} (hr : E.HasRank r),
        cclsSeries E.pr E.isIdempotentElem_pr = hr.classSeries ℝ h := by
  obtain ⟨f, hf, hf₁, hs⟩ := exists_series M
  obtain ⟨ε, hε, hc⟩ := exists_chernClass_linesBundle M
  have hne : ε * thomScale ≠ 0 :=
    mul_ne_zero (by rcases hε with rfl | rfl <;> norm_num) thomScale_ne_zero
  have hinv (g : ℝ⟦X⟧) (hg : constantCoeff g = 1) : g⁻¹ * g = 1 :=
    PowerSeries.inv_mul_cancel g (by rw [hg]; exact one_ne_zero)
  have hh : constantCoeff (rescale (ε * thomScale)⁻¹ f) = 1 := by
    rw [CircleSigns.constCoeff_rescale, hf]
  refine ⟨ε * thomScale, rescale (ε * thomScale)⁻¹ f, ?_, hh, fun k hk ↦ ?_, ?_⟩
  · rcases hε with rfl | rfl
    · exact .inl (one_mul _)
    · exact .inr (neg_one_mul _)
  · have h₁ : (rescale (ε * thomScale)⁻¹ f)⁻¹ = rescale (ε * thomScale)⁻¹ f⁻¹ := by
      refine ((PowerSeries.eq_inv_iff_mul_eq_one (by rw [hh]; exact one_ne_zero)).2 ?_).symm
      rw [← map_mul, hinv f hf, map_one]
    have hg : constantCoeff f⁻¹ = 1 := by rw [constantCoeff_inv, hf, inv_one]
    have h₃ (m : ℕ) (hm : m ≤ M) : coeff m (f⁻¹ ^ (m + 1)) = if Even m then 1 else 0 := by
      have h₂ : f⁻¹ ^ (m + 1) = (f ^ (m + 1))⁻¹ := by
        refine (PowerSeries.eq_inv_iff_mul_eq_one (by rw [map_pow, hf]; simp)).2 ?_
        rw [← mul_pow, hinv f hf, one_pow]
      rw [h₂]
      rcases eq_or_ne m 0 with rfl | hm₀
      · rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_inv, map_pow, hf]
        simp
      · exact coeff_inv_pow_eq hm₀ hf (hasSeries_of_le hm hf₁ hs)
    rw [h₁, coeff_rescale, coeff_rescale, coeff_eq_hirzebruchLSeries hg (coeff_ode hg h₃) k hk]
  · intro K _ _ _ _ E r hr
    obtain ⟨Y, _, g, L, hg, hL⟩ := hr.exists_isLineSum
    have := hg.compactSpace inferInstance
    have := hg.pathConnectedSpace inferInstance
    have : ∀ q, FiniteDimensional ℝ (AbsH ℝ Y q) := hg.finiteDimensional ℝ inferInstance
    have h₁ : cclsSeries (E.pullback g).pr (E.pullback g).isIdempotentElem_pr =
        (hr.pullback g).classSeries ℝ (rescale (ε * thomScale)⁻¹ f) := by
      rw [hL.classSeries_eq ℝ _ (by rw [hh]; exact isUnit_one)]
      have h₂ : (E.pullback g).pr = ∑ i, (L i).pr := ContinuousMap.ext fun y ↦
        ContinuousLinearMap.ext fun v ↦ by
          rw [hL.pr_eq, ContinuousMap.sum_apply, sum_apply]
      obtain ⟨hR, h₃⟩ := exists_cclsSeries_sum Finset.univ (P := fun i ↦ (L i).pr)
        (fun i ↦ (L i).isIdempotentElem_pr) hL.orth
      have h₄ {P Q : C(Y, ComplexEuclidean (M + 1) →L[ℂ] ComplexEuclidean (M + 1))}
          (h : P = Q) (hP : ∀ x, IsIdempotentElem (P x)) (hQ : ∀ x, IsIdempotentElem (Q x)) :
          cclsSeries P hP = cclsSeries Q hQ := by
        subst h
        rfl
      rw [h₄ h₂ _ hR, h₃]
      exact Finset.prod_congr rfl fun i _ ↦ cclsSeries_line hne hc hs (hL.hasRank_one i)
    have h₂ : Function.Injective (PowerSeries.map (evenMap (K := ℝ) (TopCat.ofHom g)).toRingHom) :=
      PowerSeries.map_injective _ (hg.evenMap_injective ℝ)
    apply h₂
    rw [← cclsSeries_comp]
    exact h₁.trans
      ((ComplexProjectionBundle.FiberMap.ofPullback E g).classSeries_eq ℝ (hr.pullback g)
      (by rw [hh]; exact isUnit_one) hr)

/-! ### The first class -/

/-- The coefficients of the logarithm of the characteristic series. -/
theorem logCoeff_of_inv {s : ℝ} (hs : s = thomScale ∨ s = -thomScale) {h : ℝ⟦X⟧}
    (h₀ : constantCoeff h = 1) {M k : ℕ} (hk : k ≠ 0) (hM : 2 * k ≤ M)
    (h₁ : ∀ i ≤ M, coeff i h⁻¹ = coeff i (rescale s⁻¹ (hirzebruchLSeries ℝ))) :
    CircleSigns.logCoeff h (2 * k) = -((thomScale ^ (2 * k))⁻¹ *
      (2 ^ (2 * k + 1) * (2 ^ (2 * k - 1) - 1) * logSinhCoeff ℝ k)) := by
  have hT := constantCoeff_hirzebruchLSeries ℝ
  have h₂ : constantCoeff h⁻¹ = 1 := by rw [constantCoeff_inv, h₀, inv_one]
  have h₃ : CircleSigns.normalized h = h := by
    rw [CircleSigns.normalized, h₀]
    simp
  have h₄ := congrArg (coeff (2 * k)) (logOf_mul h₀ h₂)
  rw [PowerSeries.mul_inv_cancel h (by rw [h₀]; exact one_ne_zero), logOf_one, map_zero, map_add,
    coeff_logOf_congr ℝ (by rw [CircleSigns.constCoeff_rescale, hT]) h₁ _ hM,
    CircleSigns.logOf_rescale _ hT, coeff_rescale, coeff_logOf_hirzebruchLSeries ℝ hk] at h₄
  have h₅ : s⁻¹ ^ (2 * k) = (thomScale ^ (2 * k))⁻¹ := by
    rcases hs with rfl | rfl
    · rw [inv_pow]
    · rw [inv_pow, (even_two_mul k).neg_pow]
  rw [CircleSigns.logCoeff, h₃, ← h₅]
  linear_combination -h₄

variable {K V W : Type} [TopologicalSpace K] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]

/-- The image of a bundle under an isometry of the vector spaces. -/
def mapBundle (E : ComplexProjectionBundle K V) (j : V →ₗᵢ[ℂ] W) : ComplexProjectionBundle K W where
  pr := ⟨fun x ↦ j.toContinuousLinearMap.comp ((E.pr x).comp
    (ContinuousLinearMap.adjoint j.toContinuousLinearMap)), by fun_prop⟩
  idem x v := by
    have h (w : V) : ContinuousLinearMap.adjoint j.toContinuousLinearMap (j w) = w :=
      ext_inner_left ℂ fun u ↦
        (ContinuousLinearMap.adjoint_inner_right _ _ _).trans (j.inner_map_map u w)
    exact congrArg j ((congrArg (E.pr x) (h _)).trans (E.idem x _))
  symm x v w := by
    let A := j.toContinuousLinearMap
    exact (ContinuousLinearMap.adjoint_inner_right A _ _).symm.trans ((E.symm x _ _).trans
      (ContinuousLinearMap.adjoint_inner_left A _ _))

theorem adjoint_isometry (j : V →ₗᵢ[ℂ] W) (v : V) :
    ContinuousLinearMap.adjoint j.toContinuousLinearMap (j v) = v :=
  ext_inner_left ℂ fun u ↦
    (ContinuousLinearMap.adjoint_inner_right _ _ _).trans (j.inner_map_map u v)

/-- The isometry as a map of bundles. -/
def toMapBundle (E : ComplexProjectionBundle K V) (j : V →ₗᵢ[ℂ] W) :
    ComplexProjectionBundle.FiberMap (.id K) E (mapBundle E j) where
  op := .const K j.toContinuousLinearMap
  mem x _ hv := (mapBundle E j).mem_fiber.2 (congrArg j ((congrArg (E.pr x)
    (adjoint_isometry j _)).trans (E.mem_fiber.1 hv)))
  inj _ _ _ h := (map_eq_zero_iff j j.injective).1 h

theorem hasRank_mapBundle {E : ComplexProjectionBundle K V} {r : ℕ} (hr : E.HasRank r)
    (j : V →ₗᵢ[ℂ] W) : (mapBundle E j).HasRank r := fun x ↦ by
  have h : (mapBundle E j).fiber x = (E.fiber x).map j.toLinearMap := by
    ext w
    constructor
    · intro hw
      exact ⟨_, E.pr_mem x _, (mapBundle E j).mem_fiber.1 hw⟩
    · rintro ⟨v, hv, rfl⟩
      exact (toMapBundle E j).mem x v hv
  rw [h, ← hr x]
  exact (Submodule.equivMapOfInjective _ j.injective _).finrank_eq.symm

theorem ccls_mapBundle [CompactSpace K] [PathConnectedSpace K] (E : ComplexProjectionBundle K V)
    (j : V →ₗᵢ[ℂ] W) (d : ℕ) : ccls E.pr E.isIdempotentElem_pr d =
      ccls (mapBundle E j).pr (mapBundle E j).isIdempotentElem_pr d :=
  ccls_eq_of_iso E.isIdempotentElem_pr (mapBundle E j).isIdempotentElem_pr
    { T := .const _ (j.toContinuousLinearMap.restrictScalars ℝ)
      T' := .const _ ((ContinuousLinearMap.adjoint j.toContinuousLinearMap).restrictScalars ℝ)
      proj_apply := fun _ _ ↦ rfl
      inv_apply := fun _ v _ ↦ adjoint_isometry j v
      bounded := exists_bound_of_compact _ } d

/-- **The first class.** Let `E` be a complex vector bundle over `K` such that the power sums
`s_i(E)` in real cohomology vanish for `0 < i < 2k`. Then the stable classes of degree `2 j`,
`0 < j < 2k`, vanish, and the stable class of degree `4k` is a multiple of `s_{2k}(E)`. -/
theorem evenClass_ccls_of_powerSum_eq_zero [CompactSpace K] [PathConnectedSpace K]
    [∀ q, FiniteDimensional ℝ (AbsH ℝ K q)] {E : ComplexProjectionBundle K V} {r : ℕ}
    (hr : E.HasRank r) {k : ℕ} (hk : k ≠ 0)
    (h : ∀ i, 0 < i → i < 2 * k → hr.powerSum ℝ i = 0) :
    (∀ j, 0 < j → j < 2 * k → ccls E.pr E.isIdempotentElem_pr (j * 2) = 0) ∧
      evenClass (Nat.even_mul.2 (.inr even_two)) (ccls E.pr E.isIdempotentElem_pr (2 * k * 2)) =
        -((thomScale ^ (2 * k))⁻¹ * (2 ^ (2 * k + 1) * (2 ^ (2 * k - 1) - 1) *
          logSinhCoeff ℝ k)) • hr.evenPowerSum ℝ (2 * k) := by
  let M := finrank ℂ V + 2 * k
  obtain ⟨s, g, hs, hg, hgM, H⟩ := exists_characteristicSeries M
  obtain ⟨j⟩ : Nonempty (V →ₗᵢ[ℂ] ComplexEuclidean (M + 1)) :=
    EuclideanSpace.nonempty_linearIsometry_iff_finrank_le.2 (by simp [M]; omega)
  have hr' := hasRank_mapBundle hr j
  have h₁ (i : ℕ) : hr'.evenPowerSum ℝ i = hr.evenPowerSum ℝ i :=
    ((toMapBundle E j).evenPowerSum_eq_of_id ℝ hr hr' i).symm
  have h₂ (i : ℕ) (hi : i ≤ 2 * k) := hr'.coeff_classSeries_of_powerSum_eq_zero ℝ (f := g)
    (by rw [hg]; exact isUnit_one) (n := 2 * k) (by omega) (fun i h₀ hi ↦ by
      rw [h₁, ← hr.evenClass_powerSum ℝ, h i h₀ hi, map_zero]) hi
  rw [← H hr', hg, one_pow] at h₂
  simp only [cclsSeries, coeff_mk, one_smul, ← ccls_mapBundle] at h₂
  refine ⟨fun i h₀ hi ↦ evenClass_injective _ ((h₂ i hi.le).trans ?_), (h₂ _ le_rfl).trans ?_⟩
  · rw [ite_eq_right h₀.ne', ite_eq_right hi.ne, map_zero]
  · rw [ite_eq_right (by omega), ite_eq_left rfl, h₁, logCoeff_of_inv hs hg hk (by omega) hgM]

end TopComb.IndexClasses
