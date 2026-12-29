module

public import TopComb.MetricThickening.Vietoris.ScaleSelection

@[expose] public section

/-!
# Existence of locally finite families of good scales

Let `P` be a sequence of partitions of unity on a metric space `X` at the scales `2⁻ⁿ`
(`TopComb.ScalePartition`), and let `K` be a simplicial complex with vertex set `X`.

* `TopComb.ScalePartition.isOpen_setOf_isGood`: for every pair `(n, A)` the finitely supported
  probability measures for which `(n, A)` is good form an open set.
* `TopComb.ScaleSelection.nonempty`: let `F` be a continuous map from a topological space `T` to the
  finitely supported probability measures and `θ` a continuous function on `T`. If every `F t` has a
  good pair `(n, A)` with `2⁻ⁿ < θ t`, then there is a selection of scales for `F` and `θ`.

The indices of the selection are triples `(n, A, q)`, where `(n, A)` is admissible and `q` is a cell
of a grid in the cube `[0, 1]^A`. The function with index `(n, A, q)` is positive only at points `t`
for which `(n, A)` is good for `F t`, for which `2⁻ⁿ < θ t`, and for which the masses
`(∫ λ_a dF(t))_{a ∈ A}` lie close to the cell `q`. These functions are divided by their maximum.

* Local finiteness: near a given measure the masses of all indices `a` outside a finite set are
  uniformly small (`eventually_forall_mass_lt`), and they bound the functions of all `A` that
  contain such an index.
* Joint losses: two sets `A` and `B` of the same scale with positive `gap` for one measure are
  nested (`subset_or_subset_of_gap_pos`). So only one set for every scale matters, and the losses
  add up to less than a geometric series (`linearExt_one_sub_inf'_bump_lt`).
* Distances: up to `2⁻ⁿ + 2⁻ⁿ⁻¹` the integral of a 1-Lipschitz function is determined by the masses
  of the indices in `A` (`abs_linearExt_sub_sum_le`).

Source: new; see `new-results/metric-thickenings`.
-/

noncomputable section

open Set Metric Filter Topology Function

universe u

namespace TopComb

open FiniteProbability

/-! ### General facts on families of functions -/

/-- **Division by the maximum.** Let `ψ_i` be nonnegative continuous functions such that at every
point some `ψ_i` is positive and, near every point, all but finitely many `ψ_i` are less than any
given `ε > 0`. Then there is a locally finite family of continuous functions to `[0, 1]` with
maximum one at every point, whose supports lie in those of the `ψ_i`. -/
theorem exists_locallyFinite_forall_exists_eq_one {J T : Type*} [TopologicalSpace T]
    {ψ : J → T → ℝ} (hψ : ∀ i, Continuous (ψ i)) (hψ0 : ∀ i t, 0 ≤ ψ i t)
    (hsmall : ∀ t₀, ∀ ε > 0, ∃ S : Finset J, ∀ᶠ t in 𝓝 t₀, ∀ i ∉ S, ψ i t < ε)
    (hpos : ∀ t, ∃ i, 0 < ψ i t) :
    ∃ φ : J → T → ℝ, (∀ i, Continuous (φ i)) ∧ (∀ i t, 0 ≤ φ i t) ∧ (∀ i t, φ i t ≤ 1) ∧
      (LocallyFinite fun i => support (φ i)) ∧ (∀ t, ∃ i, φ i t = 1) ∧
      ∀ i t, 0 < φ i t → 0 < ψ i t := by
  classical
  -- near every point the supremum is a maximum over a fixed finite set
  have key (t₀ : T) : ∃ (S : Finset J) (hS : S.Nonempty), ∀ᶠ t in 𝓝 t₀,
      (⨆ i, ψ i t) = S.sup' hS (fun i => ψ i t) ∧ 0 < ⨆ i, ψ i t ∧
        ∀ i, (⨆ i, ψ i t) < 2 * ψ i t → i ∈ S := by
    obtain ⟨i₀, hi₀⟩ := hpos t₀
    obtain ⟨S, hS⟩ := hsmall t₀ (ψ i₀ t₀ / 4) (by positivity)
    have hne : (insert i₀ S).Nonempty := Finset.insert_nonempty _ _
    refine ⟨insert i₀ S, hne, ?_⟩
    have h1 : ∀ᶠ t in 𝓝 t₀, ψ i₀ t₀ / 2 < ψ i₀ t :=
      (hψ i₀).continuousAt.eventually_const_lt (by linarith)
    filter_upwards [hS, h1] with t ht h1
    have h2 : ψ i₀ t ≤ (insert i₀ S).sup' hne fun i => ψ i t :=
      Finset.le_sup' (fun i => ψ i t) (Finset.mem_insert_self _ _)
    have hle (i : J) : ψ i t ≤ (insert i₀ S).sup' hne fun i => ψ i t := by
      by_cases hi : i ∈ insert i₀ S
      · exact Finset.le_sup' (fun i => ψ i t) hi
      · linarith [ht i fun h => hi (Finset.mem_insert_of_mem h)]
    have : Nonempty J := ⟨i₀⟩
    have heq : (⨆ i, ψ i t) = (insert i₀ S).sup' hne fun i => ψ i t :=
      le_antisymm (ciSup_le hle)
        (Finset.sup'_le _ _ fun i _ => le_ciSup ⟨_, forall_mem_range.2 hle⟩ i)
    refine ⟨heq, by rw [heq]; linarith, fun i hi => ?_⟩
    by_contra h
    linarith [ht i fun h' => h (Finset.mem_insert_of_mem h')]
  have hMpos (t : T) : 0 < ⨆ i, ψ i t := by
    obtain ⟨S, hS, h⟩ := key t
    exact h.self_of_nhds.2.1
  have hMc : Continuous fun t => ⨆ i, ψ i t := by
    refine continuous_iff_continuousAt.2 fun t₀ => ?_
    obtain ⟨S, hS, h⟩ := key t₀
    refine ContinuousAt.congr ?_ (h.mono fun t ht => ht.1.symm)
    exact (Continuous.finset_sup'_apply hS fun i _ => hψ i).continuousAt
  have hle (i : J) (t : T) : ψ i t ≤ ⨆ i, ψ i t := by
    obtain ⟨S, hS, h⟩ := key t
    by_contra hi
    have hi' := h.self_of_nhds.2.2 i (by linarith [hψ0 i t, hMpos t])
    rw [h.self_of_nhds.1] at hi
    exact hi (Finset.le_sup' (fun i => ψ i t) hi')
  have hφ {i : J} {t : T} (h : 0 < max 0 (2 * (ψ i t / ⨆ i, ψ i t) - 1)) :
      (⨆ i, ψ i t) < 2 * ψ i t := by
    have h1 := (lt_max_iff.1 h).resolve_left (lt_irrefl _)
    have h2 : 1 / 2 < ψ i t / ⨆ i, ψ i t := by linarith
    rw [lt_div_iff₀ (hMpos t)] at h2
    linarith
  refine ⟨fun i t => max 0 (2 * (ψ i t / ⨆ i, ψ i t) - 1), fun i => ?_, fun i t => le_max_left _ _,
    fun i t => max_le zero_le_one ?_, fun t₀ => ?_, fun t => ?_, fun i t h => ?_⟩
  · exact continuous_const.max ((continuous_const.mul
      ((hψ i).div hMc fun t => (hMpos t).ne')).sub continuous_const)
  · have := (div_le_one (hMpos t)).2 (hle i t)
    linarith
  · obtain ⟨S, hS, h⟩ := key t₀
    refine ⟨_, h, S.finite_toSet.subset ?_⟩
    rintro i ⟨t, hit, ht⟩
    exact ht.2.2 i (hφ (lt_of_le_of_ne (le_max_left _ _) (Ne.symm hit)))
  · obtain ⟨S, hS, h⟩ := key t
    obtain ⟨i, -, hi⟩ := S.exists_mem_eq_sup' hS fun i => ψ i t
    refine ⟨i, ?_⟩
    simp only
    rw [← hi, ← h.self_of_nhds.1, div_self (hMpos t).ne']
    norm_num
  · linarith [hφ h, hMpos t]

/-- **Cells of a grid.** For finitely many continuous functions `c_a : T → [0, 1]` and `δ > 0` there
are finitely many continuous functions `T → [0, 1]` with maximum one at every point such that every
`c_a` varies by at most `δ` on the support of each of them. -/
theorem exists_finite_forall_abs_sub_le {ι : Type u} {T : Type*} [TopologicalSpace T]
    (s : Finset ι) {c : ι → T → ℝ} (hc : ∀ a, Continuous (c a)) (h0 : ∀ a t, 0 ≤ c a t)
    (h1 : ∀ a t, c a t ≤ 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (Q : Type u) (_ : Finite Q) (κ : Q → T → ℝ), (∀ q, Continuous (κ q)) ∧
      (∀ q t, 0 ≤ κ q t) ∧ (∀ q t, κ q t ≤ 1) ∧ (∀ t, ∃ q, κ q t = 1) ∧
      ∀ q t t', 0 < κ q t → 0 < κ q t' → ∀ a ∈ s, |c a t - c a t'| ≤ δ := by
  classical
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / δ)
  have hm0 : (0 : ℝ) < m := (by positivity : (0 : ℝ) < 2 / δ).trans hm
  let χ (y : ℝ) : ℝ := min 1 (max 0 (2 - 2 * |y|))
  have hχ : Continuous χ := by fun_prop
  have hχ0 (y : ℝ) : 0 ≤ χ y := le_min zero_le_one (le_max_left _ _)
  have hχ1 {y : ℝ} (hy : χ y ≠ 0) : |y| < 1 := by
    by_contra h
    refine hy ?_
    simp only [χ]
    rw [max_eq_left (by linarith [not_lt.1 h]), min_eq_right zero_le_one]
  refine ⟨{a // a ∈ s} → Fin (m + 1), inferInstance,
    fun q t => ∏ a : {a // a ∈ s}, χ (m * c a t - (q a : ℕ)), fun q => ?_, fun q t => ?_,
    fun q t => ?_, fun t => ?_, fun q t t' ht ht' a ha => ?_⟩
  · exact continuous_finsetProd _ fun a _ =>
      hχ.comp ((continuous_const.mul (hc a)).sub continuous_const)
  · exact Finset.prod_nonneg fun a _ => hχ0 _
  · exact Finset.prod_le_one₀ (fun a _ => hχ0 _) fun a _ => min_le_left _ _
  · have hlt (a : ι) : ⌊m * c a t + 1 / 2⌋₊ < m + 1 := by
      rw [Nat.floor_lt (by have := h0 a t; positivity)]
      push_cast
      linarith [mul_le_mul_of_nonneg_left (h1 a t) hm0.le]
    refine ⟨fun a => ⟨_, hlt a⟩, Finset.prod_eq_one fun a _ => ?_⟩
    have h2 := Nat.floor_le (a := m * c a t + 1 / 2) (by have := h0 a t; positivity)
    have h3 := Nat.lt_floor_add_one (m * c a t + 1 / 2)
    have h4 : |m * c a t - (⌊m * c a t + 1 / 2⌋₊ : ℝ)| ≤ 1 / 2 :=
      abs_le.2 ⟨by linarith, by linarith⟩
    exact min_eq_left (le_max_of_le_right (by linarith))
  · have h2 := abs_lt.1 (hχ1 (Finset.prod_ne_zero_iff.1 ht.ne' ⟨a, ha⟩ (Finset.mem_univ _)))
    have h3 := abs_lt.1 (hχ1 (Finset.prod_ne_zero_iff.1 ht'.ne' ⟨a, ha⟩ (Finset.mem_univ _)))
    have h4 : m * |c a t - c a t'| ≤ 2 := by
      rw [show m * |c a t - c a t'| = |m * c a t - m * c a t'| by
        rw [← mul_sub, abs_mul, Nat.abs_cast]]
      exact abs_le.2 ⟨by linarith [h2.1, h3.2], by linarith [h2.2, h3.1]⟩
    rw [div_lt_iff₀ hδ] at hm
    exact le_of_mul_le_mul_left (h4.trans hm.le) hm0

/-- A finite part of a geometric series. -/
theorem sum_one_half_pow_succ_le {s : Finset ℕ} {k : ℕ} (h : ∀ n ∈ s, k ≤ n) :
    ∑ n ∈ s, (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2) ^ k := by
  obtain ⟨N, hN⟩ := s.exists_nat_subset_range
  have h1 (m : ℕ) : ∑ n ∈ Finset.Ico k (k + m), (1 / 2 : ℝ) ^ (n + 1) =
      (1 / 2) ^ k - (1 / 2) ^ (k + m) := by
    induction m with
    | zero => simp
    | succ m ih => rw [← add_assoc, Finset.sum_Ico_succ_top (by lia), ih]; ring
  calc ∑ n ∈ s, (1 / 2 : ℝ) ^ (n + 1)
      ≤ ∑ n ∈ Finset.Ico k (k + N), (1 / 2 : ℝ) ^ (n + 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => Finset.mem_Ico.2
          ⟨h n hn, by have := Finset.mem_range.1 (hN hn); lia⟩) fun _ _ _ => by positivity
    _ ≤ (1 / 2) ^ k := by rw [h1]; exact sub_le_self _ (by positivity)

namespace ScalePartition

variable {X : Type u} [MetricSpace X] (P : ScalePartition X)

/-! ### Continuity of `mass`, `gap` and `loss` -/

theorem continuous_linearExt_bump (n : ℕ) (A : Finset (P.Index n)) :
    Continuous fun ν : FiniteProbability X => linearExt (P.bump n A) ν := by
  refine continuous_iff_continuousAt.2 fun ν => ?_
  obtain ⟨x₀, -⟩ := ν.support_nonempty
  refine (continuous_linearExt_of_abs_le (x₀ := x₀) continuous_id
    ((P.continuous_bump n A).comp continuous_snd) fun _ x => ?_).continuousAt
  rw [abs_of_nonneg (P.bump_nonneg n A x)]
  exact (P.bump_le_one n A x).trans (one_le_radialWeight x₀ x)

theorem linearExt_bump (n : ℕ) (A : Finset (P.Index n)) (ν : FiniteProbability X) :
    linearExt (P.bump n A) ν = ∑ a ∈ A, P.mass n a ν :=
  linearExt_finsetSum A (P.fn n) ν

theorem continuous_mass (n : ℕ) (a : P.Index n) : Continuous (P.mass n a) :=
  (P.continuous_linearExt_bump n {a}).congr fun ν => by simp [linearExt_bump]

theorem continuous_loss (x₀ : X) (n : ℕ) (A : Finset (P.Index n)) :
    Continuous (P.loss x₀ n A) := by
  refine continuous_linearExt_of_abs_le (x₀ := x₀) continuous_id
    (((continuous_const.sub (P.continuous_bump n A)).mul (continuous_radialWeight x₀)).comp
      continuous_snd) fun _ x => ?_
  rw [abs_of_nonneg (mul_nonneg (sub_nonneg.2 (P.bump_le_one n A x)) (radialWeight_nonneg x₀ x))]
  exact mul_le_of_le_one_left (radialWeight_nonneg x₀ x) (sub_le_self _ (P.bump_nonneg n A x))

/-- **Small masses.** Near a measure `ν₀` the masses of all indices outside a finite set are less
than `ε`, and the masses for `ν₀` vanish there. -/
theorem eventually_forall_mass_lt (n : ℕ) (ν₀ : FiniteProbability X) :
    ∃ S : Finset (P.Index n), (∀ a ∉ S, P.mass n a ν₀ = 0) ∧
      ∀ ε > 0, ∀ᶠ ν in 𝓝 ν₀, ∀ a ∉ S, P.mass n a ν < ε := by
  classical
  let S : Finset (P.Index n) := ν₀.weights.support.biUnion fun x =>
    ((P.locallyFinite_fn n).point_finite x).toFinset
  have h1 : linearExt (P.bump n S) ν₀ = 1 := by
    rw [linearExt_congr (g := fun _ => 1) ν₀ fun x hx => P.bump_eq_one fun a ha =>
      Finset.mem_biUnion.2 ⟨x, hx, by simpa using ha.ne'⟩, linearExt_const]
  -- the mass of an index outside `S` is at most one minus the mass of `S`
  have h2 (ν : FiniteProbability X) {a : P.Index n} (ha : a ∉ S) :
      P.mass n a ν ≤ 1 - linearExt (P.bump n S) ν := by
    have h3 : linearExt (P.bump n (insert a S)) ν ≤ 1 :=
      (linearExt_mono ν fun x _ => P.bump_le_one n _ x).trans_eq (linearExt_const 1 ν)
    rw [linearExt_bump, Finset.sum_insert ha, ← linearExt_bump] at h3
    linarith
  refine ⟨S, fun a ha => le_antisymm (by simpa [h1] using h2 ν₀ ha) (P.mass_nonneg n a ν₀),
    fun ε hε => ?_⟩
  have h4 : ∀ᶠ ν in 𝓝 ν₀, 1 - ε < linearExt (P.bump n S) ν :=
    (P.continuous_linearExt_bump n S).continuousAt.eventually_const_lt (by simp only [h1]; linarith)
  filter_upwards [h4] with ν hν a ha
  linarith [h2 ν ha]

/-- The masses are continuous uniformly in the index. -/
theorem eventually_forall_abs_mass_sub_lt (n : ℕ) (ν₀ : FiniteProbability X) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ν in 𝓝 ν₀, ∀ a, |P.mass n a ν - P.mass n a ν₀| < ε := by
  obtain ⟨S, h0, hS⟩ := P.eventually_forall_mass_lt n ν₀
  have h1 : ∀ᶠ ν in 𝓝 ν₀, ∀ a ∈ S, |P.mass n a ν - P.mass n a ν₀| < ε :=
    (Filter.eventually_all_finset S).2 fun a _ =>
      Metric.tendsto_nhds.1 ((P.continuous_mass n a).tendsto ν₀) ε hε
  filter_upwards [hS ε hε, h1] with ν h2 h3 a
  by_cases ha : a ∈ S
  · exact h3 a ha
  · rw [h0 a ha, sub_zero, abs_of_nonneg (P.mass_nonneg n a ν)]
    exact h2 a ha

theorem bddAbove_mass (n : ℕ) (ν : FiniteProbability X) (p : P.Index n → Prop) :
    BddAbove (range fun a : {a // p a} => P.mass n a ν) :=
  ⟨1, forall_mem_range.2 fun a => P.mass_le_one n a ν⟩

theorem bddBelow_mass (n : ℕ) (ν : FiniteProbability X) (p : P.Index n → Prop) :
    BddBelow (range fun a : {a // p a} => P.mass n a ν) :=
  ⟨0, forall_mem_range.2 fun a => P.mass_nonneg n a ν⟩

theorem gap_le_gap_add {n : ℕ} (A : Finset (P.Index n)) {ν ν' : FiniteProbability X} {ε : ℝ}
    (hε : 0 ≤ ε) (h : ∀ a, |P.mass n a ν - P.mass n a ν'| ≤ ε) :
    P.gap n A ν ≤ P.gap n A ν' + 2 * ε := by
  have h1 : (⨅ a : {a // a ∈ A}, P.mass n a ν) ≤ (⨅ a : {a // a ∈ A}, P.mass n a ν') + ε := by
    rcases isEmpty_or_nonempty {a // a ∈ A} with hA | hA
    · simpa [Real.iInf_of_isEmpty] using hε
    · rw [← sub_le_iff_le_add]
      refine le_ciInf fun a => ?_
      linarith [ciInf_le (P.bddBelow_mass n ν (· ∈ A)) a, (abs_le.1 (h a)).2]
  have h2 : (⨆ a : {a // a ∉ A}, P.mass n a ν') ≤ (⨆ a : {a // a ∉ A}, P.mass n a ν) + ε := by
    rcases isEmpty_or_nonempty {a // a ∉ A} with hA | hA
    · simpa [Real.iSup_of_isEmpty] using hε
    · refine ciSup_le fun a => ?_
      linarith [le_ciSup (P.bddAbove_mass n ν (· ∉ A)) a, (abs_le.1 (h a)).1]
  unfold gap
  linarith

theorem continuous_gap (n : ℕ) (A : Finset (P.Index n)) : Continuous (P.gap n A) := by
  refine continuous_iff_continuousAt.2 fun ν₀ => Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [P.eventually_forall_abs_mass_sub_lt n ν₀ (ε := ε / 3) (by positivity)] with ν hν
  have h1 := P.gap_le_gap_add A (ε := ε / 3) (by positivity) fun a => (hν a).le
  have h2 := P.gap_le_gap_add A (ν := ν₀) (ν' := ν) (ε := ε / 3) (by positivity) fun a => by
    rw [abs_sub_comm]; exact (hν a).le
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **Good pairs are stable.** The measures for which a given pair `(n, A)` is good form an open
set. -/
theorem isOpen_setOf_isGood (P : ScalePartition X) (K : AbstractSimplicialComplex X)
    (x₀ : X) (n : ℕ) (A : Finset (P.Index n)) :
    IsOpen {ν : FiniteProbability X | P.IsGood K x₀ n A ν} := by
  have h : {ν : FiniteProbability X | P.IsGood K x₀ n A ν} =
      {_ν | P.IsAdmissible K n A} ∩
        ({ν | 0 < P.gap n A ν} ∩ {ν | P.loss x₀ n A ν < (1 / 2) ^ (n + 1)}) :=
    Set.ext fun ν => ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩
  rw [h]
  exact isOpen_const.inter ((isOpen_lt continuous_const (P.continuous_gap n A)).inter
    (isOpen_lt (P.continuous_loss x₀ n A) continuous_const))

/-! ### Sets of indices with positive `gap` -/

theorem gap_le_mass {n : ℕ} {A : Finset (P.Index n)} {a : P.Index n} (ha : a ∈ A)
    (ν : FiniteProbability X) : P.gap n A ν ≤ P.mass n a ν :=
  (sub_le_self _ (Real.iSup_nonneg fun a : {a // a ∉ A} => P.mass_nonneg n a ν)).trans
    (ciInf_le (P.bddBelow_mass n ν (· ∈ A)) ⟨a, ha⟩)

theorem mass_lt_mass_of_gap_pos {n : ℕ} {A : Finset (P.Index n)} {ν : FiniteProbability X}
    (h : 0 < P.gap n A ν) {a b : P.Index n} (ha : a ∈ A) (hb : b ∉ A) :
    P.mass n b ν < P.mass n a ν :=
  (le_ciSup (P.bddAbove_mass n ν (· ∉ A)) ⟨b, hb⟩).trans_lt
    ((sub_pos.1 h).trans_le (ciInf_le (P.bddBelow_mass n ν (· ∈ A)) ⟨a, ha⟩))

/-- Two sets of indices of the same scale with positive `gap` for one measure are nested. -/
theorem subset_or_subset_of_gap_pos {n : ℕ} {A B : Finset (P.Index n)} {ν : FiniteProbability X}
    (hA : 0 < P.gap n A ν) (hB : 0 < P.gap n B ν) : A ⊆ B ∨ B ⊆ A := by
  by_contra! h
  obtain ⟨⟨a, ha, haB⟩, b, hb, hbA⟩ := h.imp Finset.not_subset.1 Finset.not_subset.1
  exact lt_asymm (P.mass_lt_mass_of_gap_pos hA ha hbA) (P.mass_lt_mass_of_gap_pos hB hb haB)

theorem bump_le_bump_of_card_le {n m : ℕ} (hnm : n = m) {A : Finset (P.Index n)}
    {B : Finset (P.Index m)} {ν : FiniteProbability X} (hA : 0 < P.gap n A ν)
    (hB : 0 < P.gap m B ν) (h : A.card ≤ B.card) (x : X) : P.bump n A x ≤ P.bump m B x := by
  subst hnm
  rcases P.subset_or_subset_of_gap_pos hA hB with h' | h'
  · exact P.bump_mono n h' x
  · rw [Finset.eq_of_subset_of_card_le h' h]

/-- **Joint losses.** For finitely many pairs `(n_i, A_i)` with positive `gap` and with weighted
loss less than `2^(-n_i - 1)` for the measure `ν`, the weighted loss of the minimum of the functions
`h_i` is less than `2^(-n)` for the least scale `n`. -/
theorem linearExt_one_sub_inf'_bump_lt {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (scale : ι → ℕ)
    (A : ∀ i, Finset (P.Index (scale i))) (x₀ : X) {ν : FiniteProbability X}
    (hgap : ∀ i ∈ s, 0 < P.gap (scale i) (A i) ν)
    (hloss : ∀ i ∈ s, P.loss x₀ (scale i) (A i) ν < (1 / 2) ^ (scale i + 1)) :
    linearExt (fun x => (1 - s.inf' hs fun i => P.bump (scale i) (A i) x) * radialWeight x₀ x) ν <
      (1 / 2) ^ s.inf' hs scale := by
  classical
  -- a pair with the least set for every scale
  have h (n : ℕ) (hn : n ∈ s.image scale) : ∃ i ∈ s, scale i = n ∧ ∀ j ∈ s, scale j = n →
      ∀ x, P.bump (scale i) (A i) x ≤ P.bump (scale j) (A j) x := by
    obtain ⟨i₀, hi₀, hn⟩ := Finset.mem_image.1 hn
    obtain ⟨i, hi, hmin⟩ := (s.filter (scale · = n)).exists_min_image (fun i => (A i).card)
      ⟨i₀, Finset.mem_filter.2 ⟨hi₀, hn⟩⟩
    rw [Finset.mem_filter] at hi
    exact ⟨i, hi.1, hi.2, fun j hj hjn => P.bump_le_bump_of_card_le (hi.2.trans hjn.symm)
      (hgap i hi.1) (hgap j hj) (hmin j (Finset.mem_filter.2 ⟨hj, hjn⟩))⟩
  have : Nonempty ι := ⟨hs.choose⟩
  choose! r hrs hrn hr using h
  have hb (i : ι) (x : X) : 0 ≤ (1 - P.bump (scale i) (A i) x) * radialWeight x₀ x :=
    mul_nonneg (sub_nonneg.2 (P.bump_le_one _ _ x)) (radialWeight_nonneg x₀ x)
  calc _ ≤ linearExt (fun x => ∑ n ∈ s.image scale,
        (1 - P.bump (scale (r n)) (A (r n)) x) * radialWeight x₀ x) ν := by
        refine linearExt_mono ν fun x _ => ?_
        obtain ⟨i, hi, hix⟩ := s.exists_mem_eq_inf' hs fun i => P.bump (scale i) (A i) x
        have hin := Finset.mem_image_of_mem scale hi
        rw [hix]
        refine le_trans (mul_le_mul_of_nonneg_right (sub_le_sub_left (hr _ hin i hi rfl x) 1)
          (radialWeight_nonneg x₀ x)) ?_
        exact Finset.single_le_sum (f := fun n =>
          (1 - P.bump (scale (r n)) (A (r n)) x) * radialWeight x₀ x) (fun n _ => hb (r n) x) hin
    _ = ∑ n ∈ s.image scale, P.loss x₀ (scale (r n)) (A (r n)) ν := linearExt_finsetSum _ _ ν
    _ < ∑ n ∈ s.image scale, (1 / 2 : ℝ) ^ (n + 1) := by
        refine Finset.sum_lt_sum_of_nonempty (hs.image _) fun n hn => ?_
        have h1 := hloss _ (hrs n hn)
        rwa [congrArg (fun k => (1 / 2 : ℝ) ^ (k + 1)) (hrn n hn)] at h1
    _ ≤ (1 / 2) ^ s.inf' hs scale := sum_one_half_pow_succ_le fun n hn => by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hn
        exact Finset.inf'_le _ hi

/-! ### Masses and distances -/

/-- The integral of a 1-Lipschitz function `f` with `f x₀ = 0` is close to the sum of the numbers
`c_a(ν) f(x_a)` with `a ∈ A`, if the weighted loss of `A` is small. -/
theorem abs_linearExt_sub_sum_le {x₀ : X} {f : X → ℝ} (hf : LipschitzWith 1 f) (h0 : f x₀ = 0)
    (n : ℕ) (A : Finset (P.Index n)) (ν : FiniteProbability X) :
    |linearExt f ν - ∑ a ∈ A, P.mass n a ν * f (P.point n a)| ≤
      (1 / 2) ^ n + P.loss x₀ n A ν := by
  have h1 : ∑ a ∈ A, P.mass n a ν * f (P.point n a) =
      linearExt (fun x => ∑ a ∈ A, P.fn n a x * f (P.point n a)) ν := by
    rw [linearExt_finsetSum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [mul_comm _ (f (P.point n a)), linearExt_const_mul]
    rfl
  have h2 (x : X) : |f x - ∑ a ∈ A, P.fn n a x * f (P.point n a)| ≤
      (1 / 2) ^ n + (1 - P.bump n A x) * radialWeight x₀ x := by
    have h3 : f x - ∑ a ∈ A, P.fn n a x * f (P.point n a) =
        ∑ a ∈ A, P.fn n a x * (f x - f (P.point n a)) + (1 - P.bump n A x) * f x := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, bump]
      ring
    have h4 : |∑ a ∈ A, P.fn n a x * (f x - f (P.point n a))| ≤ P.bump n A x * (1 / 2) ^ n := by
      rw [bump, Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      rw [abs_mul, abs_of_nonneg (P.fn_nonneg n a x)]
      rcases (P.fn_nonneg n a x).eq_or_lt with ha | ha
      · simp [← ha]
      · refine mul_le_mul_of_nonneg_left ?_ ha.le
        have h5 := hf.dist_le_mul x (P.point n a)
        rw [Real.dist_eq, NNReal.coe_one, one_mul] at h5
        exact h5.trans (P.dist_le n a _ _ ha (P.fn_point_pos n a))
    have h6 : P.bump n A x * (1 / 2) ^ n ≤ (1 / 2 : ℝ) ^ n :=
      mul_le_of_le_one_left (by positivity) (P.bump_le_one n A x)
    rw [h3]
    refine (abs_add_le _ _).trans (add_le_add (h4.trans h6) ?_)
    rw [abs_mul, abs_of_nonneg (sub_nonneg.2 (P.bump_le_one n A x))]
    exact mul_le_mul_of_nonneg_left (hf.abs_le_radialWeight h0 x)
      (sub_nonneg.2 (P.bump_le_one n A x))
  rw [h1, ← linearExt_sub]
  refine (abs_linearExt_le ν h2).trans_eq ?_
  rw [linearExt_add, linearExt_const]
  rfl

/-- Two measures with small weighted losses and with close masses of the indices in `A` are
close. -/
theorem dist_le_of_abs_mass_sub_le {x₀ : X} {n : ℕ} {A : Finset (P.Index n)}
    {ν ν' : FiniteProbability X} (hν : P.loss x₀ n A ν < (1 / 2) ^ (n + 1))
    (hν' : P.loss x₀ n A ν' < (1 / 2) ^ (n + 1))
    (h : ∑ a ∈ A, |P.mass n a ν - P.mass n a ν'| * radialWeight x₀ (P.point n a) ≤ (1 / 2) ^ n) :
    dist ν ν' ≤ 4 * (1 / 2) ^ n := by
  refine dist_le_of_forall_linearExt_sub_le x₀ fun f hf h0 => ?_
  have h1 := (abs_le.1 (P.abs_linearExt_sub_sum_le hf h0 n A ν)).2
  have h2 := (abs_le.1 (P.abs_linearExt_sub_sum_le hf h0 n A ν')).1
  have h3 : ∑ a ∈ A, P.mass n a ν * f (P.point n a) - ∑ a ∈ A, P.mass n a ν' * f (P.point n a) ≤
      (1 / 2) ^ n := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.sum_le_sum fun a _ => ?_).trans h
    rw [← sub_mul]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hf.abs_le_radialWeight h0 _) (abs_nonneg _)
  rw [pow_succ] at hν hν'
  linarith

end ScalePartition

/-! ### The selection -/

variable {X : Type u} [MetricSpace X] {T : Type*} [TopologicalSpace T]

/-- **Existence of a selection of scales.** Let `F` be a continuous map from a topological space `T`
to the finitely supported probability measures on `X`, and let `θ` be a continuous function on `T`.
If for every `t` there is a pair `(n, A)` that is good for `F t` with `2⁻ⁿ < θ t`, then a selection
of scales for `F` and `θ` exists. -/
theorem ScaleSelection.nonempty (P : ScalePartition X) (K : AbstractSimplicialComplex X) (x₀ : X)
    {F : T → FiniteProbability X} (hF : Continuous F) {θ : T → ℝ} (hθ : Continuous θ)
    (h : ∀ t, ∃ n A, P.IsGood K x₀ n A (F t) ∧ (1 / 2) ^ n < θ t) :
    Nonempty (ScaleSelection P K x₀ F θ) := by
  classical
  -- the cells of the grid for a pair `(n, A)`
  have hcell (n : ℕ) (A : Finset (P.Index n)) : ∃ (Q : Type u) (_ : Finite Q) (κ : Q → T → ℝ),
      (∀ q, Continuous (κ q)) ∧ (∀ q t, 0 ≤ κ q t) ∧ (∀ q t, κ q t ≤ 1) ∧ (∀ t, ∃ q, κ q t = 1) ∧
      ∀ q t t', 0 < κ q t → 0 < κ q t' →
        ∑ a ∈ A, |P.mass n a (F t) - P.mass n a (F t')| * radialWeight x₀ (P.point n a) ≤
          (1 / 2) ^ n := by
    have hB : 0 ≤ ∑ a ∈ A, radialWeight x₀ (P.point n a) :=
      Finset.sum_nonneg fun a _ => radialWeight_nonneg x₀ _
    set B := ∑ a ∈ A, radialWeight x₀ (P.point n a)
    obtain ⟨Q, hQ, κ, h1, h2, h3, h4, h5⟩ := exists_finite_forall_abs_sub_le A
      (c := fun a t => P.mass n a (F t)) (fun a => (P.continuous_mass n a).comp hF)
      (fun a t => P.mass_nonneg n a _) (fun a t => P.mass_le_one n a _)
      (δ := (1 / 2) ^ n / (B + 1)) (by positivity)
    refine ⟨Q, hQ, κ, h1, h2, h3, h4, fun q t t' ht ht' => ?_⟩
    calc _ ≤ ∑ a ∈ A, (1 / 2) ^ n / (B + 1) * radialWeight x₀ (P.point n a) :=
          Finset.sum_le_sum fun a ha =>
            mul_le_mul_of_nonneg_right (h5 q t t' ht ht' a ha) (radialWeight_nonneg x₀ _)
      _ = (1 / 2) ^ n * (B / (B + 1)) := by rw [← Finset.mul_sum]; ring
      _ ≤ (1 / 2) ^ n := mul_le_of_le_one_right (by positivity)
          ((div_le_one (by positivity)).2 (by linarith))
  choose Q hQ κ hκc hκ0 hκ1 hκex hκd using hcell
  -- the functions before the division by the maximum
  let β (n : ℕ) (A : Finset (P.Index n)) (t : T) : ℝ :=
    max 0 (min (min ((1 / 2) ^ n) (P.gap n A (F t)))
      (min ((1 / 2) ^ (n + 1) - P.loss x₀ n A (F t)) (θ t - (1 / 2) ^ n)))
  have hβc (n : ℕ) (A : Finset (P.Index n)) : Continuous (β n A) :=
    continuous_const.max ((continuous_const.min ((P.continuous_gap n A).comp hF)).min
      ((continuous_const.sub ((P.continuous_loss x₀ n A).comp hF)).min (hθ.sub continuous_const)))
  have hβ0 (n : ℕ) (A : Finset (P.Index n)) (t : T) : 0 ≤ β n A t := le_max_left _ _
  have hβpos {n : ℕ} {A : Finset (P.Index n)} {t : T} : 0 < β n A t ↔ 0 < P.gap n A (F t) ∧
      P.loss x₀ n A (F t) < (1 / 2) ^ (n + 1) ∧ (1 / 2) ^ n < θ t := by
    simp only [β, lt_max_iff, lt_irrefl, false_or, lt_min_iff, sub_pos]
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨by positivity, h.1⟩, h.2⟩⟩
  let J := Σ n : ℕ, Σ A : {A : Finset (P.Index n) // P.IsAdmissible K n A}, Q n A.1
  let ψ (i : J) (t : T) : ℝ := β i.1 i.2.1.1 t * κ i.1 i.2.1.1 i.2.2 t
  have hψβ (i : J) (t : T) : ψ i t ≤ β i.1 i.2.1.1 t :=
    mul_le_of_le_one_right (hβ0 _ _ t) (hκ1 _ _ _ t)
  have hψ {i : J} {t : T} (hi : 0 < ψ i t) : 0 < β i.1 i.2.1.1 t ∧ 0 < κ i.1 i.2.1.1 i.2.2 t :=
    ⟨hi.trans_le (hψβ i t), pos_of_mul_pos_right hi (hβ0 _ _ t)⟩
  have hsmall (t₀ : T) (ε : ℝ) (hε : 0 < ε) : ∃ S : Finset J, ∀ᶠ t in 𝓝 t₀, ∀ i ∉ S, ψ i t < ε := by
    -- near `t₀` only finitely many functions exceed `ε`
    choose S _ hS using fun n => P.eventually_forall_mass_lt n (F t₀)
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    have hfin : {i : J | i.1 < N ∧ i.2.1.1 ⊆ S i.1}.Finite := by
      have h1 (n : ℕ) : {A : {A : Finset (P.Index n) // P.IsAdmissible K n A} |
          A.1 ⊆ S n}.Finite :=
        ((S n).powerset.finite_toSet.preimage Subtype.val_injective.injOn).subset fun A hA =>
          Finset.mem_coe.2 (Finset.mem_powerset.2 hA)
      refine ((finite_Iio N).biUnion fun n _ => (h1 n).biUnion fun A _ =>
        finite_range fun q : Q n A.1 => (⟨n, A, q⟩ : J)).subset ?_
      rintro ⟨n, A, q⟩ ⟨hn, hA⟩
      exact mem_iUnion₂.2 ⟨n, hn, mem_iUnion₂.2 ⟨A, hA, q, rfl⟩⟩
    refine ⟨hfin.toFinset, ?_⟩
    have h2 : ∀ᶠ t in 𝓝 t₀, ∀ n ∈ Finset.range N, ∀ a ∉ S n, P.mass n a (F t) < ε :=
      (Filter.eventually_all_finset _).2 fun n _ => hF.continuousAt.eventually (hS n ε hε)
    filter_upwards [h2] with t ht i hi
    refine (hψβ i t).trans_lt (max_lt hε ((min_le_left _ _).trans_lt ?_))
    by_cases hn : i.1 < N
    · have hA : ¬ i.2.1.1 ⊆ S i.1 := fun hA => hi (hfin.mem_toFinset.2 ⟨hn, hA⟩)
      obtain ⟨a, ha, haS⟩ := Finset.not_subset.1 hA
      exact (min_le_right _ _).trans_lt ((P.gap_le_mass ha (F t)).trans_lt
        (ht i.1 (Finset.mem_range.2 hn) a haS))
    · exact (min_le_left _ _).trans_lt
        ((pow_le_pow_of_le_one (by norm_num) (by norm_num) (not_lt.1 hn)).trans_lt hN)
  have hpos (t : T) : ∃ i, 0 < ψ i t := by
    obtain ⟨n, A, hA, hn⟩ := h t
    obtain ⟨q, hq⟩ := hκex n A t
    refine ⟨⟨n, ⟨A, hA.1⟩, q⟩, ?_⟩
    simp only [ψ]
    rw [hq, mul_one]
    exact hβpos.2 ⟨hA.gap_pos, hA.loss_lt, hn⟩
  obtain ⟨φ, hφc, hφ0, hφ1, hφlf, hφex, hφψ⟩ := exists_locallyFinite_forall_exists_eq_one (ψ := ψ)
    (fun i => (hβc _ _).mul (hκc _ _ _)) (fun i t => mul_nonneg (hβ0 _ _ t) (hκ0 _ _ _ t))
    hsmall hpos
  refine ⟨{
    Index := J
    scale := fun i => i.1
    set := fun i => i.2.1.1
    isAdmissible := fun i => i.2.1.2
    weight := φ
    continuous_weight := hφc
    weight_nonneg := hφ0
    weight_le_one := hφ1
    locallyFinite_weight := hφlf
    exists_weight_eq_one := hφex
    loss_lt := fun t s hs hpos => ?_
    scale_lt := fun i t hi => (hβpos.1 (hψ (hφψ i t hi)).1).2.2
    dist_le := fun i t t' hi hi' => ?_ }⟩
  · exact P.linearExt_one_sub_inf'_bump_lt hs (fun i : J => i.1) (fun i => i.2.1.1) x₀
      (fun i hi => (hβpos.1 (hψ (hφψ i t (hpos i hi))).1).1)
      fun i hi => (hβpos.1 (hψ (hφψ i t (hpos i hi))).1).2.1
  · have h1 := hψ (hφψ i t hi)
    have h2 := hψ (hφψ i t' hi')
    exact P.dist_le_of_abs_mass_sub_le (hβpos.1 h1.1).2.1 (hβpos.1 h2.1).2.1
      (hκd _ _ _ t t' h1.2 h2.2)

end TopComb
