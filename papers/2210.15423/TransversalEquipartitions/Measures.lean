module

public import TransversalEquipartitions.AvisRamos
public import TopComb.MassPartition.OddEquiparting

/-!
# From measures to finite point sets: Theorem 1.4(v)–(vi)

Section 1.1 of arXiv:2210.15423 notes that equipartitions of finite point sets and of measures
are related by approximation. This file proves the direction from absolutely continuous
probability measures to finite point sets (`pointEquipartProp_of_equipartPropK`): the uniform
measure on `X_l`, smoothed by the uniform measure on a ball of radius `1/(n + 1)`, has a common
equipartition for every `n`; a limit of these hyperplanes (points of the compact sphere `S^c`,
possibly at infinity) has at most `|X_l| / 2^k` points of `X_l` in every open orthant, and a
hyperplane at infinity is replaced by a hyperplane with all points on one side.

With the values `Δ(2, 3) = 5` and `Δ(4, 3) = 10` for masses (arXiv:1509.02959, Theorem 1.6, in the
library) and the lower bound of Avis and Ramos this gives Theorem 1.4(v)–(vi)
(`theorem_1_4_v`, `theorem_1_4_vi`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal RealInnerProductSpace
open TopComb.MassPartition (EquipartPropK smoothMeasure smoothMeasure_apply
  smoothMeasure_absolutelyContinuous hypValue hypNormal hypNormal_ne_zero_or measurableSet_orthant
  tendsto_cond_ball_orthant)

namespace TransversalEquipartitions

variable {c k : ℕ}

/-- The uniform probability measure on a nonempty finite set of points (the Dirac measure at `0`
for the empty set). -/
def pointMeasure (X : Finset (Pt c)) : Measure (Pt c) :=
  if X.Nonempty then (X.card : ℝ≥0∞)⁻¹ • ∑ y ∈ X, Measure.dirac y else Measure.dirac 0

instance isProbabilityMeasure_pointMeasure (X : Finset (Pt c)) :
    IsProbabilityMeasure (pointMeasure X) := by
  unfold pointMeasure
  split_ifs with hX
  · constructor
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, FunLike.coe_sum, Finset.sum_apply,
      measure_univ, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact ENNReal.inv_mul_cancel (by simpa using hX.ne_empty) (by simp)
  · infer_instance

/-- The points of `X` in a set `A`, counted with `Set.ncard`, are the points of `X` filtered by
`A`. -/
theorem ncard_inter_eq_card_filter (X : Finset (Pt c)) (A : Set (Pt c)) [DecidablePred (· ∈ A)] :
    ((X : Set (Pt c)) ∩ A).ncard = (X.filter (· ∈ A)).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext z
  simp

/-- A limit of common equipartitions of the smoothed uniform measures on `X_1, …, X_m`: oriented
hyperplanes of `S^c` (possibly at infinity) with at most `|X_l| / 2^k` points of `X_l` in every
open orthant. -/
theorem exists_orthant_card_le {m : ℕ} (h : EquipartPropK m k c) (X : Fin m → Finset (Pt c)) :
    ∃ x : Fin k → TopComb.Examples.Sphere c, ∀ l β,
      2 ^ k * ((X l : Set (Pt c)) ∩ TopComb.MassPartition.orthant
        (fun i => (x i : EuclideanSpace ℝ (Fin (c + 1)))) β).ncard ≤ (X l).card := by
  classical
  choose x hx using fun n : ℕ => h (fun l => smoothMeasure (pointMeasure (X l)) n) fun l =>
    ⟨inferInstance, smoothMeasure_absolutelyContinuous _ n⟩
  obtain ⟨x₀, -, φ, hφ, hlim⟩ := isCompact_univ.tendsto_subseq (x := x) fun _ => trivial
  refine ⟨x₀, fun l β => ?_⟩
  set O := TopComb.MassPartition.orthant (fun i => (x₀ i : EuclideanSpace ℝ (Fin (c + 1)))) β
  rw [ncard_inter_eq_card_filter]
  rcases (X l).eq_empty_or_nonempty with hX | hX
  · simp [hX]
  -- the mass of the orthant near each point of `X_l`
  let f : ℕ → Pt c → ℝ≥0∞ := fun n y =>
    cond volume (Metric.ball (0 : Pt c) ((φ n : ℝ) + 1)⁻¹)
      {z | y + z ∈ TopComb.MassPartition.orthant
        (fun i => (x (φ n) i : EuclideanSpace ℝ (Fin (c + 1)))) β}
  have hsum (n : ℕ) : ∑ y ∈ X l, f n y = (X l).card * (2 ^ k)⁻¹ := by
    have h1 := hx (φ n) l β
    rw [smoothMeasure_apply _ _ (measurableSet_orthant _ β), pointMeasure] at h1
    simp only [hX, ↓reduceIte] at h1
    rw [lintegral_smul_measure, lintegral_finsetSum_measure] at h1
    simp_rw [lintegral_dirac] at h1
    have hc0 : ((X l).card : ℝ≥0∞) ≠ 0 := by simpa using hX.ne_empty
    rw [← h1, smul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel hc0 (by simp), one_mul]
  have hlimit : Tendsto (fun n => ∑ y ∈ (X l).filter (· ∈ O), f n y) atTop
      (𝓝 (((X l).filter (· ∈ O)).card : ℝ≥0∞)) := by
    have hy : ∀ y ∈ (X l).filter (· ∈ O), Tendsto (fun n => f n y) atTop (𝓝 1) := by
      intro y hy
      have hyO : y ∈ O := (Finset.mem_filter.mp hy).2
      have h1 := tendsto_cond_ball_orthant hlim hφ.tendsto_atTop (y := y) (fun i h0 => by
        have := hyO i
        rw [h0, mul_zero] at this
        exact lt_irrefl _ this) β
      rwa [Set.indicator_of_mem hyO, Pi.one_apply] at h1
    simpa using tendsto_finsetSum _ hy
  have hle : (((X l).filter (· ∈ O)).card : ℝ≥0∞) ≤ (X l).card * (2 ^ k)⁻¹ :=
    le_of_tendsto' hlimit fun n =>
      (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans (hsum n).le
  have h2 : ((2 ^ k * ((X l).filter (· ∈ O)).card : ℕ) : ℝ≥0∞) ≤ (X l).card := by
    push_cast
    calc (2 : ℝ≥0∞) ^ k * ((X l).filter (· ∈ O)).card
        ≤ 2 ^ k * ((X l).card * (2 ^ k)⁻¹) := by gcongr
      _ = (X l).card := by
        rw [mul_comm ((X l).card : ℝ≥0∞), ← mul_assoc,
          ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
  exact_mod_cast h2

/-- **From measures to finite point sets** (the approximation remark of Section 1.1 of
arXiv:2210.15423): if any `m` absolutely continuous probability measures on `ℝ^c`, `c ≥ 1`, have a
common equipartition by `k` hyperplanes, then any `m` finite point sets in `ℝ^c` do. -/
theorem pointEquipartProp_of_equipartPropK {m : ℕ} (hc : 1 ≤ c) (h : EquipartPropK m k c) :
    PointEquipartProp m k c := by
  classical
  intro X
  obtain ⟨x, hx⟩ := exists_orthant_card_le h X
  -- a nonzero vector and bounds for all points of all sets in its direction
  set e : Pt c := EuclideanSpace.single (⟨0, hc⟩ : Fin c) 1
  have he : e ≠ 0 := by
    intro h0
    have := congrArg (fun v : Pt c => v ⟨0, hc⟩) h0
    simp [e] at this
  set S := Finset.univ.biUnion X
  set R : ℝ := 1 + ∑ y ∈ S, |⟪e, y⟫|
  have hR : ∀ l, ∀ y ∈ X l, -R < ⟪e, y⟫ ∧ ⟪e, y⟫ < R := by
    intro l y hy
    have h1 : |⟪e, y⟫| ≤ ∑ y ∈ S, |⟪e, y⟫| :=
      Finset.single_le_sum (f := fun y => |⟪e, y⟫|) (fun _ _ => abs_nonneg _)
        (Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ _, hy⟩)
    constructor <;> linarith [neg_abs_le ⟪e, y⟫, le_abs_self ⟪e, y⟫]
  -- the hyperplanes: `x i` itself, or, at infinity, a hyperplane with all points on its side
  let p : Fin k → EuclideanSpace ℝ (Fin (c + 1)) := fun i => x i
  let H : Fin k → Pt c × ℝ := fun i =>
    if hypNormal (p i) ≠ 0 then (hypNormal (p i), p i (Fin.last c))
    else if p i (Fin.last c) < 0 then (e, -R) else (e, R)
  have hH : ∀ i, (H i).1 ≠ 0 := by
    intro i
    simp only [H]
    split_ifs with h1 <;> assumption
  refine ⟨H, hH, fun l s => ?_⟩
  let β : Fin k → ZMod 2 := fun i => if s i then 0 else 1
  -- every point of `X_l` in the orthant `s` of `H` lies in the orthant `β` of `x`
  have hsub : ∀ y ∈ X l, y ∈ orthant H s → y ∈ TopComb.MassPartition.orthant p β := by
    intro y hy hyH i
    have hyi := hyH i
    have hp : p i ≠ 0 := fun h0 => by simpa [p, h0] using (x i).2
    simp only [β, hypValue]
    by_cases hn : hypNormal (p i) ≠ 0
    · simp only [H, hn, ne_eq, not_false_eq_true, ↓reduceIte] at hyi
      split_ifs at hyi ⊢ <;> simp [TopComb.Products.walshSign_zero,
        TopComb.Products.walshSign_one] <;> linarith
    · have ha := (hypNormal_ne_zero_or hp).resolve_left hn
      push Not at hn
      rw [hn, inner_zero_left, zero_sub]
      obtain ⟨hlo, hhi⟩ := hR l y hy
      by_cases hneg : p i (Fin.last c) < 0
      · simp only [H, hn, ne_eq, not_true_eq_false, ↓reduceIte, hneg] at hyi
        split_ifs at hyi ⊢
        · simp [TopComb.Products.walshSign_zero]; linarith
        · linarith
      · simp only [H, hn, ne_eq, not_true_eq_false, ↓reduceIte, hneg] at hyi
        have hpos : 0 < p i (Fin.last c) := lt_of_le_of_ne (not_lt.mp hneg) (Ne.symm ha)
        split_ifs at hyi ⊢
        · linarith
        · simp [TopComb.Products.walshSign_one]; linarith
  refine le_trans (Nat.mul_le_mul_left _ (Set.ncard_le_ncard (fun y hy => ?_)
    ((X l).finite_toSet.inter_of_left _))) (hx l β)
  exact ⟨hy.1, hsub y hy.1 hy.2⟩

/-- Theorem 1.4(v) of arXiv:2210.15423: `Δ(2, 3) = 5`. The upper bound is `Δ(2, 3) = 5` for
masses (arXiv:1509.02959, Theorem 1.6) through `pointEquipartProp_of_equipartPropK`, and the lower
bound is the bound of Avis and Ramos. -/
theorem theorem_1_4_v : pointDelta 2 3 = 5 := by
  have hup : pointDelta 2 3 ≤ 5 :=
    Nat.sInf_le (pointEquipartProp_of_equipartPropK (by norm_num)
      ((TopComb.MassPartition.massEquipartPropK_iff_massDelta_le (by norm_num)).mpr
        TopComb.MassPartition.massDelta_two_three.le).equipartPropK)
  have hlow := avis_ramos_pointDelta 2 3
  norm_num at hlow
  omega

/-- Theorem 1.4(vi) of arXiv:2210.15423: `Δ(4, 3) = 10`. The upper bound is `Δ(4, 3) = 10` for
masses (arXiv:1509.02959, Theorem 1.6) through `pointEquipartProp_of_equipartPropK`, and the lower
bound is the bound of Avis and Ramos. -/
theorem theorem_1_4_vi : pointDelta 4 3 = 10 := by
  have hup : pointDelta 4 3 ≤ 10 :=
    Nat.sInf_le (pointEquipartProp_of_equipartPropK (by norm_num)
      ((TopComb.MassPartition.massEquipartPropK_iff_massDelta_le (by norm_num)).mpr
        TopComb.MassPartition.massDelta_four_three.le).equipartPropK)
  have hlow := avis_ramos_pointDelta 4 3
  norm_num at hlow
  omega

end TransversalEquipartitions
