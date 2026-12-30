module

public import TopComb.MetricThickening.Complex
public import TopComb.MetricThickening.CommonSupport
public import TopComb.MetricThickening.Continuity

@[expose] public section

/-!
# Reweighting finite probability laws

Multiplying the masses by a nonnegative function and normalizing gives a law on a subset
of the original support. To compare two reweightings, lift both to a coupling of the
original laws and compare the lifted weights on their common finite support.

The reweighting is used for Proposition 5.3 of M. Adamaszek, H. Adams, F. Frick, *Metric
reconstruction via optimal transport*, arXiv:1706.04876.
-/

noncomputable section

open Finsupp Finset
open scoped Topology

namespace TopComb.FiniteProbability

variable {X Y : Type*}

/-- Multiply the masses by a nonnegative weight function and normalize. -/
def reweight (μ : FiniteProbability X) (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hZ : 0 < μ.linearExt w) : FiniteProbability X := by
  classical
  refine ⟨⟨Finsupp.onFinset μ.weights.support (fun x => μ.weights x * w x / μ.linearExt w)
      (fun x hx => Finsupp.mem_support_iff.mpr (fun h => hx (by simp [h]))),
    fun x => div_nonneg (mul_nonneg (μ.nonneg x) (hw x)) hZ.le, ?_⟩⟩
  change (Finsupp.onFinset _ _ _).sum (fun (_ : X) t => t) = 1
  rw [Finsupp.sum_onFinset _ _ _ _ (by simp), ← Finset.sum_div]
  exact div_self hZ.ne'

@[simp] theorem weights_reweight (μ : FiniteProbability X) (w : X → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hZ : 0 < μ.linearExt w) (x : X) :
    (μ.reweight w hw hZ).weights x = μ.weights x * w x / μ.linearExt w := rfl

theorem support_reweight_subset (μ : FiniteProbability X) (w : X → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hZ : 0 < μ.linearExt w) :
    (μ.reweight w hw hZ).weights.support ⊆ μ.weights.support := by
  intro x hx
  rw [Finsupp.mem_support_iff, weights_reweight] at hx
  exact Finsupp.mem_support_iff.mpr fun h => hx (by simp [h])

theorem pos_of_mem_support_reweight {μ : FiniteProbability X} {w : X → ℝ}
    {hw : ∀ x, 0 ≤ w x} {hZ : 0 < μ.linearExt w} {x : X}
    (hx : x ∈ (μ.reweight w hw hZ).weights.support) : 0 < w x := by
  rw [Finsupp.mem_support_iff, weights_reweight] at hx
  exact lt_of_le_of_ne (hw x) fun h => hx (by simp [← h])

theorem linearExt_reweight (μ : FiniteProbability X) (w f : X → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hZ : 0 < μ.linearExt w) :
    (μ.reweight w hw hZ).linearExt f = μ.linearExt (fun x => w x * f x) / μ.linearExt w := by
  classical
  rw [linearExt, Finsupp.sum_of_support_subset _
    (support_reweight_subset μ w hw hZ) (fun x t => t * f x) (fun _ _ => zero_mul _)]
  simp only [weights_reweight, linearExt, Finsupp.sum]
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun x _ => by ring

theorem map_reweight (f : X → Y) (μ : FiniteProbability X) (w : Y → ℝ)
    (hw : ∀ y, 0 ≤ w y) (hZ : 0 < (μ.map f).linearExt w) :
    (μ.reweight (w ∘ f) (fun x => hw (f x)) (linearExt_map w f μ ▸ hZ)).map f =
      (μ.map f).reweight w hw hZ := by
  classical
  apply FiniteProbability.ext
  ext y
  simp only [weights_map, weights_reweight, Finsupp.mapDomain_apply]
  rw [Finsupp.sum_of_support_subset _ (support_reweight_subset μ _ _ _) _
    (fun _ _ => by simp)]
  simp only [weights_reweight, ← linearExt_map, Function.comp_apply, Finsupp.sum,
    Finsupp.single_apply]
  simp only [mul_comm _ (w y)] at *
  rw [Finset.mul_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp_all [mul_comm]


variable [MetricSpace X]

/-- Comparison of normalized reweightings using only bounds on the two supports. -/
theorem dist_reweight_le_of_coupling_on_support {μ ν : FiniteProbability X} (π : Coupling μ ν)
    {w v : X → ℝ} (hw : ∀ x, 0 ≤ w x) (hv : ∀ x, 0 ≤ v x)
    (hμ : 0 < μ.linearExt w) (hν : 0 < ν.linearExt v)
    {D M a L : ℝ} (hD0 : 0 ≤ D)
    (hD : ∀ x ∈ μ.weights.support, ∀ y ∈ μ.weights.support, dist x y ≤ D)
    (hD' : ∀ x ∈ ν.weights.support, ∀ y ∈ ν.weights.support, dist x y ≤ D)
    (hM : ∀ x ∈ μ.weights.support, w x ≤ M)
    (h : ∀ x ∈ μ.weights.support, ∀ y ∈ ν.weights.support, |w x - v y| ≤ a + L * dist x y) :
    dist (μ.reweight w hw hμ) (ν.reweight v hv hν) ≤
      (M * π.cost + 2 * D * (a + L * π.cost)) / μ.linearExt w := by
  classical
  let p : FiniteProbability (X × X) := ⟨⟨π.weights, π.nonneg, π.total⟩⟩
  have hfst : p.map Prod.fst = μ := FiniteProbability.ext π.fst_eq
  have hsnd : p.map Prod.snd = ν := FiniteProbability.ext π.snd_eq
  have hpw : p.linearExt (w ∘ Prod.fst) = μ.linearExt w := by
    rw [← linearExt_map, hfst]
  have hpv : p.linearExt (v ∘ Prod.snd) = ν.linearExt v := by
    rw [← linearExt_map, hsnd]
  let P := p.reweight (w ∘ Prod.fst) (fun xy => hw xy.1) (hpw.symm ▸ hμ)
  let Q := p.reweight (v ∘ Prod.snd) (fun xy => hv xy.2) (hpv.symm ▸ hν)
  have hP : P.map Prod.fst = μ.reweight w hw hμ := by
    unfold P
    have hp : p.map Prod.fst = μ := hfst
    have hpos : 0 < (p.map Prod.fst).linearExt w := hp.symm ▸ hμ
    exact (map_reweight Prod.fst p w hw hpos).trans (by simp only [hp])
  have hQ : Q.map Prod.snd = ν.reweight v hv hν := by
    unfold Q
    have hp : p.map Prod.snd = ν := hsnd
    have hpos : 0 < (p.map Prod.snd).linearExt v := hp.symm ▸ hν
    exact (map_reweight Prod.snd p v hv hpos).trans (by simp only [hp])
  have hm (xy : X × X) : P.weights xy = p.weights xy * w xy.1 / μ.linearExt w := by
    simp [P, hpw, Function.comp_apply]
  have hn (xy : X × X) : Q.weights xy = p.weights xy * v xy.2 / ν.linearExt v := by
    simp [Q, hpv, Function.comp_apply]
  have hp {xy : X × X} (hxy : xy ∈ p.weights.support) :
      xy.1 ∈ μ.weights.support ∧ xy.2 ∈ ν.weights.support :=
    Finset.mem_product.mp (π.support_subset hxy)
  have hs : ∑ xy ∈ p.weights.support, p.weights xy * |w xy.1 - v xy.2| ≤ a + L * π.cost := by
    calc
      _ ≤ ∑ xy ∈ p.weights.support, p.weights xy * (a + L * dist xy.1 xy.2) :=
        Finset.sum_le_sum fun xy hxy =>
          mul_le_mul_of_nonneg_left (h xy.1 (hp hxy).1 xy.2 (hp hxy).2) (p.nonneg xy)
      _ = a + L * π.cost := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
        change (p.weights.sum fun _ t => t) * a +
          (∑ xy ∈ p.weights.support, p.weights xy * (L * dist xy.1 xy.2)) = _
        rw [p.total, one_mul]
        change _ = a + L * ∑ xy ∈ p.weights.support, p.weights xy * dist xy.1 xy.2
        rw [Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun xy _ => by ring
  have hZ : |μ.linearExt w - ν.linearExt v| ≤ a + L * π.cost := by
    rw [← hpw, ← hpv, ← linearExt_sub]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simpa only [Function.comp_apply, abs_mul, abs_of_nonneg (p.nonneg _)] using hs
  have hcost : dist (P.map Prod.fst) (P.map Prod.snd) ≤ M * π.cost / μ.linearExt w := by
    refine (dist_map_map_le Prod.fst Prod.snd P).trans ?_
    change P.linearExt (fun xy => dist xy.1 xy.2) ≤ _
    rw [linearExt_reweight, hpw]
    apply div_le_div_of_nonneg_right _ hμ.le
    change (∑ xy ∈ p.weights.support, p.weights xy * (w xy.1 * dist xy.1 xy.2)) ≤ _
    change _ ≤ M * ∑ xy ∈ p.weights.support, p.weights xy * dist xy.1 xy.2
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun xy hxy => by
      calc
        p.weights xy * (w xy.1 * dist xy.1 xy.2) ≤
            p.weights xy * (M * dist xy.1 xy.2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hM _ (hp hxy).1) dist_nonneg) (p.nonneg _)
        _ = _ := by ring
  have hd : ∑ xy ∈ p.weights.support, |P.weights xy - Q.weights xy| ≤
      2 * (a + L * π.cost) / μ.linearExt w := by
    calc
      _ ≤ ∑ xy ∈ p.weights.support,
          (p.weights xy * |w xy.1 - v xy.2| / μ.linearExt w +
            Q.weights xy * |μ.linearExt w - ν.linearExt v| / μ.linearExt w) := by
        apply Finset.sum_le_sum
        intro xy _
        rw [hm, hn]
        have heq : p.weights xy * w xy.1 / μ.linearExt w -
            p.weights xy * v xy.2 / ν.linearExt v =
            p.weights xy * (w xy.1 - v xy.2) / μ.linearExt w +
              (p.weights xy * v xy.2 / ν.linearExt v) *
                (ν.linearExt v - μ.linearExt w) / μ.linearExt w := by
          field_simp; ring
        rw [heq]
        refine (abs_add_le _ _).trans_eq ?_
        rw [abs_div, abs_div, abs_of_nonneg hμ.le, abs_mul, abs_of_nonneg (p.nonneg _),
          abs_mul,
          abs_of_nonneg (div_nonneg (mul_nonneg (p.nonneg _) (hv _)) hν.le),
          abs_sub_comm (ν.linearExt v) (μ.linearExt w)]
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, ← Finset.sum_mul]
        have hQt : ∑ xy ∈ p.weights.support, Q.weights xy = 1 := by
          rw [← Q.total]
          exact (Finsupp.sum_of_support_subset _ (support_reweight_subset p _ _ _)
            (fun _ t => t) (fun _ _ => rfl)).symm
        rw [hQt, one_mul, ← add_div]
        exact div_le_div_of_nonneg_right (by linarith [add_le_add hs hZ]) hμ.le
  have hPQ : dist P Q ≤ D * (2 * (a + L * π.cost) / μ.linearExt w) := by
    exact (wasserstein1_le_mul_sum_abs P Q (s := p.weights.support)
      (fun x hx y hy => max_le (hD x.1 (hp hx).1 y.1 (hp hy).1)
        (hD' x.2 (hp hx).2 y.2 (hp hy).2))
      (support_reweight_subset p _ _ _) (support_reweight_subset p _ _ _)).trans
      (mul_le_mul_of_nonneg_left hd hD0)
  rw [← hP, ← hQ]
  calc
    _ ≤ dist (P.map Prod.fst) (P.map Prod.snd) + dist (P.map Prod.snd) (Q.map Prod.snd) :=
      dist_triangle _ _ _
    _ ≤ M * π.cost / μ.linearExt w + D * (2 * (a + L * π.cost) / μ.linearExt w) :=
      add_le_add hcost (by
        have lip : LipschitzWith 1 (Prod.snd : X × X → X) :=
          LipschitzWith.of_dist_le_mul fun x y => by
            simp only [NNReal.coe_one, one_mul, Prod.dist_eq]
            exact le_max_right _ _
        exact ((lipschitzWith_map_of_lipschitzWith lip).dist_le_mul P Q).trans
          (by simpa using hPQ))
    _ = _ := by ring

/-- Comparison of two normalized reweightings using a coupling of the original laws. -/
theorem dist_reweight_le_of_coupling {μ ν : FiniteProbability X} (π : Coupling μ ν)
    {w v : X → ℝ} (hw : ∀ x, 0 ≤ w x) (hv : ∀ x, 0 ≤ v x)
    (hμ : 0 < μ.linearExt w) (hν : 0 < ν.linearExt v)
    {D M a L : ℝ} (hD : ∀ x y : X, dist x y ≤ D) (hD0 : 0 ≤ D)
    (hM : ∀ x, w x ≤ M)
    (h : ∀ x y, |w x - v y| ≤ a + L * dist x y) :
    dist (μ.reweight w hw hμ) (ν.reweight v hv hν) ≤
      (M * π.cost + 2 * D * (a + L * π.cost)) / μ.linearExt w :=
  dist_reweight_le_of_coupling_on_support π hw hv hμ hν hD0
    (fun x _ y _ => hD x y) (fun x _ y _ => hD x y) (fun x _ => hM x)
    (fun x _ y _ => h x y)


/-- Reweighting depends continuously on a law with bounded support diameter and on
weights that vary locally uniformly, provided the normalizing integral is positive. -/
theorem continuous_reweight_of_uniformVariation {Z : Type*} [TopologicalSpace Z]
    (μ : Z → FiniteProbability X) (hμ : Continuous μ)
    {D M : ℝ} (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hdiam : ∀ z, ∀ a ∈ (μ z).weights.support, ∀ b ∈ (μ z).weights.support, dist a b ≤ D)
    (w : Z → X → ℝ) (hw : ∀ z x, 0 ≤ w z x) (hwb : ∀ z x, w z x ≤ M)
    (hc : ∀ z, Continuous (w z))
    (hvariation : ∀ z η, 0 < η → ∀ᶠ z' in 𝓝 z, ∀ x, |w z x - w z' x| ≤ η)
    (hpos : ∀ z, 0 < (μ z).linearExt (w z)) :
    Continuous (fun z => (μ z).reweight (w z) (hw z) (hpos z)) := by
  rw [continuous_iff_continuousAt]
  intro z
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  let U := (μ z).linearExt (w z)
  have hU : 0 < U := hpos z
  let η := ε * U / (4 * (D + 1))
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨K, hK, hcontrol⟩ := exists_linear_control (hc z) hM
    (fun x => by simpa only [abs_of_nonneg (hw z x)] using hwb z x) (μ z).weights.support (half_pos hη)
  let L := M + 2 * D * K
  have hL : 0 ≤ L := by dsimp [L]; positivity
  let δ := ε * U / (2 * (L + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hnear := Metric.tendsto_nhds.mp (hμ.continuousAt (x := z)) δ hδ
  filter_upwards [hnear, hvariation z (η / 2) (half_pos hη)] with z' hnear' hwnear
  rw [dist_comm] at hnear'
  obtain ⟨γ, hγ⟩ := exists_cost_lt (μ := μ z) (ν := μ z') hnear'
  have hwγ (x) (hx : x ∈ (μ z).weights.support) (y) :
      |w z x - w z' y| ≤ η + K * dist x y :=
    (abs_sub_le _ _ _).trans (by linarith [hcontrol x hx y, hwnear y])
  rw [dist_comm]
  refine (dist_reweight_le_of_coupling_on_support γ (hw z) (hw z') (hpos z) (hpos z')
    hD (hdiam z) (hdiam z') (fun x _ => hwb z x)
    (fun x hx y _ => hwγ x hx y)).trans_lt ?_
  apply (div_lt_iff₀ hU).mpr
  have h₁ : L * δ < ε * U / 2 := by
    have hEq : 2 * (L + 1) * δ = ε * U := by
      dsimp [δ]
      field_simp
    nlinarith
  have h₂ : 2 * D * η < ε * U / 2 := by
    have hEq : 4 * (D + 1) * η = ε * U := by
      dsimp [η]
      field_simp
    nlinarith
  calc
    _ = L * γ.cost + 2 * D * η := by dsimp [L]; ring
    _ ≤ L * δ + 2 * D * η := add_le_add (mul_le_mul_of_nonneg_left hγ.le hL) le_rfl
    _ < ε * U := by linarith


end TopComb.FiniteProbability
