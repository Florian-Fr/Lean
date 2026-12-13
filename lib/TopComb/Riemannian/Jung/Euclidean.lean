module

public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import TopComb.Riemannian.Jung.Circumradius

/-!
# Jung's lemma and Jung's theorem in Euclidean space

Section 7 of arXiv:2309.16648 (H. Adams, F. Frick, S. Majhi, N. McBride) uses Jung's theorem and
its extension to Riemannian manifolds by Dekster (Theorem 7.1). Both rest on the following
lemma, whose Euclidean case this file proves together with its classical consequences.

**Jung's lemma.** If unit vectors (more generally vectors of a common norm `R`) in an inner
product space of dimension `n` have `0` in their convex hull, then two of them, `u` and `v`, satisfy
`n ⟪u, v⟫ ≤ -R²`. By Carathéodory's theorem `0 = ∑ wᵢ zᵢ` with at most `n + 1` points `zᵢ` and
positive weights. For an index `i` of largest weight, `wᵢ ≥ 1 / (n + 1)`, and
`∑ⱼ wⱼ (n ⟪zᵢ, zⱼ⟫ + R²) = R²`, while the term `j = i` is `wᵢ (n + 1) R² ≥ R²`; so some other
term is `≤ 0`.

At a circumcenter `c` of a compact set `A ⊆ E` the vectors `a - c` towards the farthest points
`a` have `0` in their convex hull (otherwise moving `c` slightly decreases all the farthest
distances). With Jung's lemma this gives **Jung's theorem** `2 (n + 1) R(A)² ≤ n diam(A)²`, that
is `R(A) ≤ √(n / (2 (n + 1))) diam A` (arXiv:2309.16648, Section 7, citing
Danzer–Grünbaum–Klee, Theorem 2.6), and the circumcenter is unique.

## Main results

* `TopComb.Jung.exists_finrank_mul_inner_le_of_zero_mem_convexHull`: Jung's lemma.
* `TopComb.Jung.exists_forall_inner_pos_of_zero_notMem_convexHull`: separation of `0` from the
  convex hull of a compact set by a vector.
* `TopComb.Jung.two_mul_finrank_succ_mul_sq_le_of_inner_le`: the resulting bound
  `2 (n + 1) R² ≤ n ‖u - v‖²`.
* `TopComb.Jung.zero_mem_convexHull_sub_of_isCircumcenter`: the circumcenter condition in a
  Euclidean space.
* `TopComb.Jung.euclidean_jung`: Jung's theorem `2 (n + 1) R(A)² ≤ n diam(A)²`.
* `TopComb.Jung.isCircumcenter_unique`: uniqueness of Euclidean circumcenters.
-/

@[expose] public section

open Bornology Metric Set Finset
open scoped InnerProductSpace RealInnerProductSpace

namespace TopComb.Jung

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Jung's lemma.** If the vectors of `s` all have norm `R` and `0` lies in the convex hull of
`s`, then two vectors `u, v ∈ s` satisfy `n ⟪u, v⟫ ≤ -R²`, where `n = dim E`; for unit vectors,
`⟪u, v⟫ ≤ -1/n`. -/
theorem exists_finrank_mul_inner_le_of_zero_mem_convexHull {s : Set E} {R : ℝ}
    (hs : ∀ v ∈ s, ‖v‖ = R) (h0 : (0 : E) ∈ convexHull ℝ s) :
    ∃ u ∈ s, ∃ v ∈ s, (Module.finrank ℝ E : ℝ) * ⟪u, v⟫ ≤ -R ^ 2 := by
  classical
  obtain ⟨ι, _, z, w, hzs, hai, hwpos, hw1, hsum⟩ := eq_pos_convex_span_of_mem_convexHull h0
  have hz (i : ι) : z i ∈ s := hzs (mem_range_self i)
  by_contra hcon
  push Not at hcon
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  have hX (i j : ι) : 0 < n * ⟪z i, z j⟫ + R ^ 2 := by linarith [hcon _ (hz i) _ (hz j)]
  -- the number of points is at most `n + 1`
  have hm : (Fintype.card ι : ℝ) ≤ n + 1 := by
    have h1 := hai.card_le_finrank_succ
    have h2 : Module.finrank ℝ (vectorSpan ℝ (range z)) ≤ Module.finrank ℝ E :=
      Submodule.finrank_le _
    show (Fintype.card ι : ℝ) ≤ (Module.finrank ℝ E : ℝ) + 1
    exact_mod_cast (h1.trans (Nat.succ_le_succ h2))
  have hne : (univ : Finset ι).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [h] at hw1
  have hcard : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hne.card_pos
  -- an index of largest weight has weight at least `1 / m`
  obtain ⟨i, -, hi⟩ := Finset.exists_le_of_sum_le hne
    (f := fun _ ↦ 1 / (Fintype.card ι : ℝ)) (g := w) (by
      rw [hw1, sum_const, card_univ, nsmul_eq_mul, mul_one_div_cancel hcard.ne'])
  have hwi : 1 ≤ (n + 1) * w i := by
    have : 1 ≤ (Fintype.card ι : ℝ) * w i := by
      rw [div_le_iff₀ hcard] at hi; linarith
    nlinarith [hwpos i]
  have hR : ‖z i‖ = R := hs _ (hz i)
  -- `∑ⱼ wⱼ (n ⟪zᵢ, zⱼ⟫ + R²) = R²`
  have hident : ∑ j, w j * (n * ⟪z i, z j⟫ + R ^ 2) = R ^ 2 := by
    have h1 : ∑ j, w j * ⟪z i, z j⟫ = 0 := by
      have := congrArg (fun x ↦ ⟪z i, x⟫) hsum
      simpa [inner_sum, inner_smul_right] using this
    have h2 : ∑ j, w j * (n * ⟪z i, z j⟫ + R ^ 2) =
        n * ∑ j, w j * ⟪z i, z j⟫ + R ^ 2 * ∑ j, w j := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun j _ ↦ by ring
    rw [h2, h1, hw1]; ring
  rw [← add_sum_erase _ _ (mem_univ i)] at hident
  have hii : w i * (n * ⟪z i, z i⟫ + R ^ 2) = (n + 1) * w i * R ^ 2 := by
    rw [real_inner_self_eq_norm_sq, hR]; ring
  rw [hii] at hident
  have hR2 : 0 < R ^ 2 := by
    have := hX i i
    rw [real_inner_self_eq_norm_sq, hR] at this
    nlinarith [sq_nonneg R, (show (0 : ℝ) ≤ n by positivity)]
  rcases (univ.erase i).eq_empty_or_nonempty with he | he
  · -- a single point: it is `0`, so `R = 0`
    have hsing : ∀ j, j = i := fun j ↦ by
      by_contra hj
      have : j ∈ univ.erase i := mem_erase.2 ⟨hj, mem_univ j⟩
      rw [he] at this; exact absurd this (Finset.notMem_empty j)
    have hwi1 : w i = 1 := by
      rw [← hw1, ← add_sum_erase _ _ (mem_univ i), he, sum_empty, add_zero]
    have hzi : z i = 0 := by
      rw [← hsum, ← add_sum_erase _ _ (mem_univ i), he, sum_empty, add_zero, hwi1, one_smul]
    rw [hzi, norm_zero] at hR
    rw [← hR] at hR2; simp at hR2
  · have hpos : 0 < ∑ j ∈ univ.erase i, w j * (n * ⟪z i, z j⟫ + R ^ 2) :=
      sum_pos (fun j _ ↦ mul_pos (hwpos j) (hX i j)) he
    nlinarith

omit [FiniteDimensional ℝ E] in
/-- From Jung's lemma to distances: if `‖u‖ = ‖v‖ = R` and `n ⟪u, v⟫ ≤ -R²`, then
`2 (n + 1) R² ≤ n ‖u - v‖²`. -/
theorem two_mul_finrank_succ_mul_sq_le_of_inner_le {u v : E} {R n : ℝ} (hu : ‖u‖ = R)
    (hv : ‖v‖ = R) (huv : n * ⟪u, v⟫ ≤ -R ^ 2) :
    2 * (n + 1) * R ^ 2 ≤ n * ‖u - v‖ ^ 2 := by
  rw [norm_sub_sq_real, hu, hv]
  nlinarith

/-- In a finite-dimensional space the convex hull of a compact set is compact: by Carathéodory's
theorem it is the image of `Δⁿ × sⁿ⁺¹` under `(w, z) ↦ ∑ wᵢ zᵢ`. -/
theorem isCompact_convexHull_of_isCompact {s : Set E} (hs : IsCompact s) :
    IsCompact (convexHull ℝ s) := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨s₀, hs₀⟩
  · simp
  set N := Module.finrank ℝ E + 1
  set Δ : Set (Fin N → ℝ) := {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}
  have hΔ : IsCompact Δ := by
    refine (isCompact_univ_pi fun _ ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
      ?_ fun w hw i _ ↦ ⟨hw.1 i, ?_⟩
    · have : Δ = (⋂ i, {w : Fin N → ℝ | 0 ≤ w i}) ∩ {w | ∑ i, w i = 1} := by
        ext w; simp [Δ]
      rw [this]
      exact (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_eq (by fun_prop : Continuous fun w : Fin N → ℝ ↦ ∑ i, w i) continuous_const)
    · rw [← hw.2]
      exact Finset.single_le_sum (fun j _ ↦ hw.1 j) (mem_univ i)
  set K : Set ((Fin N → ℝ) × (Fin N → E)) := Δ ×ˢ Set.pi univ fun _ ↦ s
  have hK : IsCompact K := hΔ.prod (isCompact_univ_pi fun _ ↦ hs)
  have hf : Continuous fun p : (Fin N → ℝ) × (Fin N → E) ↦ ∑ i, p.1 i • p.2 i := by fun_prop
  suffices h : convexHull ℝ s = (fun p : (Fin N → ℝ) × (Fin N → E) ↦ ∑ i, p.1 i • p.2 i) '' K by
    rw [h]; exact hK.image hf
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨ι, _, z, w, hzs, hai, hwpos, hw1, hsum⟩ := eq_pos_convex_span_of_mem_convexHull hx
    have hcard : Fintype.card ι ≤ N := by
      have h1 := hai.card_le_finrank_succ
      have h2 : Module.finrank ℝ (vectorSpan ℝ (range z)) ≤ Module.finrank ℝ E :=
        Submodule.finrank_le _
      omega
    classical
    let e : ι ↪ Fin N := (Fintype.equivFin ι).toEmbedding.trans (Fin.castLEEmb hcard)
    let w' : Fin N → ℝ := Function.extend e w 0
    let z' : Fin N → E := Function.extend e z fun _ ↦ s₀
    have hw' (i : ι) : w' (e i) = w i := e.injective.extend_apply _ _ _
    have hz' (i : ι) : z' (e i) = z i := e.injective.extend_apply _ _ _
    have hw'0 (k : Fin N) (hk : k ∉ univ.map e) : w' k = 0 := by
      refine Function.extend_apply' _ _ _ fun ⟨i, hi⟩ ↦ hk ?_
      exact Finset.mem_map.2 ⟨i, mem_univ i, hi⟩
    have hsumw (g : Fin N → E) (hg : ∀ k ∉ univ.map e, g k = 0) :
        ∑ k, g k = ∑ i, g (e i) := by
      rw [← Finset.sum_subset (subset_univ (univ.map e)) fun k _ hk ↦ hg k hk, Finset.sum_map]
    have hsumr : ∑ k, w' k = ∑ i, w' (e i) := by
      rw [← Finset.sum_subset (subset_univ (univ.map e)) fun k _ hk ↦ hw'0 k hk, Finset.sum_map]
    refine ⟨(w', z'), ⟨⟨fun k ↦ ?_, ?_⟩, fun k _ ↦ ?_⟩, ?_⟩
    · show 0 ≤ w' k
      by_cases hk : k ∈ univ.map e
      · obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hk
        rw [hw']; exact (hwpos i).le
      · rw [hw'0 k hk]
    · show ∑ k, w' k = 1
      rw [hsumr]; simpa only [hw'] using hw1
    · by_cases hk : ∃ i, e i = k
      · obtain ⟨i, rfl⟩ := hk
        show z' (e i) ∈ s
        rw [hz']; exact hzs (mem_range_self i)
      · show z' k ∈ s
        simp only [z', Function.extend_apply' _ _ _ hk]; exact hs₀
    · show ∑ k, w' k • z' k = x
      rw [hsumw _ fun k hk ↦ by rw [hw'0 k hk, zero_smul]]
      simpa only [hw', hz'] using hsum
  · rintro _ ⟨⟨w, z⟩, ⟨⟨hw0, hw1⟩, hz⟩, rfl⟩
    exact (convex_convexHull ℝ s).sum_mem (fun i _ ↦ hw0 i) hw1
      fun i _ ↦ subset_convexHull ℝ s (hz i (mem_univ i))

/-- **Separation from a compact set.** If `0` is not in the convex hull of a compact set `S`,
some vector `w` has positive inner product with every vector of `S`. -/
theorem exists_forall_inner_pos_of_zero_notMem_convexHull {S : Set E} (hS : IsCompact S)
    (h0 : (0 : E) ∉ convexHull ℝ S) : ∃ w : E, ∀ v ∈ S, 0 < ⟪w, v⟫ := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, by simp⟩
  set K := convexHull ℝ S
  have hK : IsCompact K := isCompact_convexHull_of_isCompact hS
  obtain ⟨p, hpK, hp⟩ := exists_norm_eq_iInf_of_complete_convex (hne.mono (subset_convexHull ℝ S))
    hK.isClosed.isComplete (convex_convexHull ℝ S) 0
  have hp' := (norm_eq_iInf_iff_real_inner_le_zero (convex_convexHull ℝ S) hpK).1 hp
  have hp0 : p ≠ 0 := fun h ↦ h0 (h ▸ hpK)
  refine ⟨p, fun v hv ↦ ?_⟩
  have := hp' v (subset_convexHull ℝ S hv)
  rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at this
  have : 0 < ‖p‖ ^ 2 := by positivity
  linarith

/-! ### The Euclidean circumcenter -/

/-- **The circumcenter condition in a Euclidean space.** At a circumcenter `c` of a compact
nonempty set `A`, the vectors `a - c` towards the farthest points `a` of `A` have `0` in their
convex hull. -/
theorem zero_mem_convexHull_sub_of_isCircumcenter {A : Set E} (hA : IsCompact A)
    (hne : A.Nonempty) {c : E} (hc : IsCircumcenter A c) :
    (0 : E) ∈ convexHull ℝ ((fun a ↦ a - c) '' {a ∈ A | dist a c = radiusAt A c}) := by
  set R := radiusAt A c
  set F := {a ∈ A | dist a c = R}
  have hF : IsCompact F := hA.inter_right (isClosed_eq (continuous_id.dist continuous_const)
    continuous_const)
  by_contra h0
  obtain ⟨w, hw⟩ := exists_forall_inner_pos_of_zero_notMem_convexHull
    (hF.image (continuous_id.sub continuous_const)) h0
  obtain ⟨a₀, ha₀, ha₀R⟩ := exists_dist_eq_radiusAt hA hne c
  have hFne : F.Nonempty := ⟨a₀, ha₀, ha₀R⟩
  -- `δ = min_{a ∈ F} ⟪w, a - c⟫ > 0`
  obtain ⟨a₁, ha₁, hmin⟩ := hF.exists_isMinOn hFne
    (by fun_prop : Continuous fun a : E ↦ ⟪w, a - c⟫).continuousOn
  set δ := ⟪w, a₁ - c⟫
  have hδ : 0 < δ := hw _ ⟨a₁, ha₁, rfl⟩
  have hw0 : w ≠ 0 := by rintro rfl; simp [δ] at hδ
  -- the points with `⟪w, a - c⟫ ≤ δ / 2` stay at distance `< R` from `c`
  set B := {a ∈ A | ⟪w, a - c⟫ ≤ δ / 2}
  have hB : IsCompact B := hA.inter_right (isClosed_le
    (by fun_prop : Continuous fun a : E ↦ ⟪w, a - c⟫) continuous_const)
  have hBR : ∀ a ∈ B, dist a c < R := fun a ha ↦ by
    refine lt_of_le_of_ne (dist_le_radiusAt hA.isBounded ha.1 c) fun hR ↦ ?_
    have := hmin ⟨ha.1, hR⟩
    simp only [mem_ofPred_eq] at this
    linarith [ha.2]
  obtain ⟨R', hR'R, hR'⟩ : ∃ R' < R, ∀ a ∈ B, dist a c ≤ R' := by
    rcases B.eq_empty_or_nonempty with hBe | hBne
    · refine ⟨R - 1, by linarith, by simp [hBe]⟩
    obtain ⟨b, hb, hbmax⟩ :=
      hB.exists_isMaxOn hBne (continuous_id.dist continuous_const).continuousOn
    exact ⟨dist b c, hBR b hb, fun a ha ↦ hbmax ha⟩
  -- a small step in the direction `w`
  have hwpos : 0 < ‖w‖ := norm_pos_iff.2 hw0
  set t := min (δ / (2 * ‖w‖ ^ 2)) ((R - R') / (2 * ‖w‖))
  have ht : 0 < t := lt_min (by positivity) (div_pos (by linarith) (by positivity))
  have hR0 : 0 < R := by
    rcases (dist_nonneg : 0 ≤ dist a₁ c).lt_or_eq with h | h
    · exact ha₁.2 ▸ h
    · have : a₁ = c := dist_eq_zero.1 h.symm
      simp [δ, this] at hδ
  have hlt : radiusAt A (c + t • w) < R := radiusAt_lt hA hR0 fun a ha ↦ by
    by_cases hab : ⟪w, a - c⟫ ≤ δ / 2
    · calc dist a (c + t • w) ≤ dist a c + dist c (c + t • w) := dist_triangle _ _ _
        _ = dist a c + t * ‖w‖ := by
          rw [dist_comm c, dist_eq_norm (c + t • w) c, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg ht.le]
        _ ≤ R' + (R - R') / (2 * ‖w‖) * ‖w‖ := add_le_add (hR' a ⟨ha, hab⟩)
          (mul_le_mul_of_nonneg_right (min_le_right _ _) hwpos.le)
        _ < R := by field_simp; linarith
    · push Not at hab
      have hd : dist a c ≤ R := dist_le_radiusAt hA.isBounded ha c
      have hsq : dist a (c + t • w) ^ 2 = dist a c ^ 2 - 2 * t * ⟪w, a - c⟫ + t ^ 2 * ‖w‖ ^ 2 := by
        rw [dist_eq_norm, dist_eq_norm, show a - (c + t • w) = (a - c) - t • w by abel,
          norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg ht.le,
          real_inner_comm]
        ring
      have ht' : t * ‖w‖ ^ 2 ≤ δ / 2 := by
        have := mul_le_mul_of_nonneg_right (min_le_left (δ / (2 * ‖w‖ ^ 2)) ((R - R') /
          (2 * ‖w‖))) (sq_nonneg ‖w‖)
        calc t * ‖w‖ ^ 2 ≤ δ / (2 * ‖w‖ ^ 2) * ‖w‖ ^ 2 := this
          _ = δ / 2 := by field_simp
      have : dist a (c + t • w) ^ 2 < R ^ 2 := by
        have h1 : t * (δ / 2) < t * ⟪w, a - c⟫ := mul_lt_mul_of_pos_left hab ht
        have h2 : t ^ 2 * ‖w‖ ^ 2 ≤ t * (δ / 2) := by
          rw [sq t, mul_assoc]; exact mul_le_mul_of_nonneg_left ht' ht.le
        have h3 := pow_le_pow_left₀ dist_nonneg hd 2
        rw [hsq]; nlinarith
      exact lt_of_pow_lt_pow_left₀ 2 hR0.le this
  exact absurd (hc.radiusAt_le (c + t • w)) (not_le.2 hlt)

variable (E) in
/-- **Jung's theorem** (arXiv:2309.16648, Section 7): a compact set `A` in a Euclidean space of
dimension `n` has circumradius `R(A)` with `2 (n + 1) R(A)² ≤ n diam(A)²`, that is
`R(A) ≤ √(n / (2 (n + 1))) diam A`. -/
theorem euclidean_jung {A : Set E} (hA : IsCompact A) :
    2 * (Module.finrank ℝ E + 1) * circumradius A ^ 2 ≤
      Module.finrank ℝ E * diam A ^ 2 := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · have : circumradius (∅ : Set E) = 0 := by
      refine le_antisymm ((circumradius_le_radiusAt _ 0).trans ?_) (circumradius_nonneg _)
      simp [radiusAt]
    simp [this]
  obtain ⟨c, hc⟩ := exists_isCircumcenter_of_proper hA.isBounded hne
  have h0 := zero_mem_convexHull_sub_of_isCircumcenter hA hne hc
  obtain ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hab⟩ :=
    exists_finrank_mul_inner_le_of_zero_mem_convexHull (R := radiusAt A c)
      (by rintro _ ⟨a, ha, rfl⟩; rw [← dist_eq_norm]; exact ha.2) h0
  have := two_mul_finrank_succ_mul_sq_le_of_inner_le (by rw [← dist_eq_norm]; exact ha.2)
    (by rw [← dist_eq_norm]; exact hb.2) hab
  rw [hc, sub_sub_sub_cancel_right, ← dist_eq_norm] at this
  have hd : dist a b ≤ diam A := dist_le_diam_of_mem hA.isBounded ha.1 hb.1
  have := pow_le_pow_left₀ dist_nonneg hd 2
  nlinarith [(Nat.cast_nonneg (Module.finrank ℝ E) : (0 : ℝ) ≤ _)]

omit [FiniteDimensional ℝ E] in
/-- **Uniqueness of Euclidean circumcenters** (arXiv:2309.16648, Section 7). -/
theorem isCircumcenter_unique {A : Set E} (hA : IsBounded A) (hne : A.Nonempty) {c₁ c₂ : E}
    (h₁ : IsCircumcenter A c₁) (h₂ : IsCircumcenter A c₂) : c₁ = c₂ := by
  by_contra hc
  set R := circumradius A
  set m := midpoint ℝ c₁ c₂
  have hd : 0 < ‖c₁ - c₂‖ := norm_pos_iff.2 (sub_ne_zero.2 hc)
  have hR : 0 ≤ R := circumradius_nonneg A
  -- every point of `A` is at distance `≤ √(R² - ‖c₁ - c₂‖² / 4) < R` from the midpoint
  have hpt : ∀ a ∈ A, dist a m ^ 2 ≤ R ^ 2 - ‖c₁ - c₂‖ ^ 2 / 4 := fun a ha ↦ by
    have e1 : dist a c₁ ≤ R := (dist_le_radiusAt hA ha c₁).trans_eq h₁
    have e2 : dist a c₂ ≤ R := (dist_le_radiusAt hA ha c₂).trans_eq h₂
    have hpar : dist a m ^ 2 = (dist a c₁ ^ 2 + dist a c₂ ^ 2) / 2 - ‖c₁ - c₂‖ ^ 2 / 4 := by
      simp only [dist_eq_norm, m, midpoint_eq_smul_add, invOf_eq_inv]
      have key : a - (2 : ℝ)⁻¹ • (c₁ + c₂) = (2 : ℝ)⁻¹ • ((a - c₁) + (a - c₂)) := by
        rw [smul_add, smul_add]; module
      have key2 : ‖c₁ - c₂‖ = ‖(a - c₁) - (a - c₂)‖ := by
        rw [sub_sub_sub_cancel_left, norm_sub_rev]
      rw [key, key2]
      generalize a - c₁ = x
      generalize a - c₂ = y
      rw [norm_smul, mul_pow, norm_add_sq_real, norm_sub_sq_real]
      norm_num; ring
    rw [hpar]
    nlinarith [pow_le_pow_left₀ dist_nonneg e1 2, pow_le_pow_left₀ dist_nonneg e2 2]
  obtain ⟨a, ha⟩ := hne
  have hnn : 0 ≤ R ^ 2 - ‖c₁ - c₂‖ ^ 2 / 4 := (sq_nonneg _).trans (hpt a ha)
  have hm : radiusAt A m < R := by
    refine (radiusAt_le (Real.sqrt_nonneg _) fun b hb ↦
      Real.le_sqrt_of_sq_le (hpt b hb)).trans_lt ?_
    rw [Real.sqrt_lt' (by nlinarith)]
    nlinarith
  exact absurd (h₁.radiusAt_le m) (by rw [h₁]; exact not_le.2 hm)

end TopComb.Jung
