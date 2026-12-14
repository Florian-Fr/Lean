module

public import VietorisThickening.GoodCover

@[expose] public section

/-!
# Pumping mass into an open set: Lemma 4.3 of arXiv:2206.08812

For a function `φ : X → [0, 1]`, the *pump* of a finite law `μ = ∑ aᵢ δ_{xᵢ}` with
`a = ∑ aᵢ φ(xᵢ) > 0` is the law `∑ (aᵢ φ(xᵢ) / a) δ_{xᵢ}` (`pump`). When `φ` vanishes exactly
off `U`, the pump of `μ` is supported in `supp μ ∩ U` (`support_pump_subset_inter`).

The key estimate (`dist_pump_le`) is the one of the paper's proof: for an `L`-Lipschitz `φ` whose
nonzero set has diameter at most `D`,
`W₁(pump μ, pump ν) ≤ (1 + 2 L D) / a · W₁(μ, ν)`, where `a = ∑ μ(x) φ(x)`. Its proof turns a
transport plan `q` between `μ` and `ν` into the partial plan `q_{xy} min(φ(x)/a, φ(y)/b)` between
the pumped laws and completes it with Lemma 2.2. Hence the pump is continuous where `a > 0`
(`continuousOn_pump`).

A set `A` of laws has the *mass concentration property* `MCP(p, U)` if every law in `A` gives `U`
mass more than `p` (`MCP`), and is *`U`-pumping convex* if it contains `(1 − t) μ + t ν` whenever
`μ ∈ A` and `supp ν ⊆ supp μ ∩ U` (`PumpingConvex`). Lemma 4.3 (`lemma_4_3`): if `A` has
`MCP(p, U)`, `U` has finite diameter and `φ` is a Lipschitz function to `[0, 1]` with
`φ⁻¹(0) = X ∖ U`, then the pump is a continuous map `A → M_U`, and if `A` is `U`-pumping convex,
`H(μ, t) = (1 − t) μ + t pump(μ)` is a continuous homotopy in `A`.
-/

noncomputable section

open Set Metric TopComb TopComb.FiniteProbability unitInterval

namespace VietorisThickening

variable {X : Type*}

/-- The mass concentration property `MCP(p, U)`: every law of `A` gives `U` mass more than `p`. -/
def MCP (p : ℝ) (U : Set X) (A : Set (FiniteProbability X)) : Prop :=
  ∀ μ ∈ A, p < FiniteProbability.mass μ U

/-- `A` is `U`-pumping convex: it contains `(1 − t) μ + t ν` for `μ ∈ A` and
`supp ν ⊆ supp μ ∩ U`. -/
def PumpingConvex (U : Set X) (A : Set (FiniteProbability X)) : Prop :=
  ∀ μ ∈ A, ∀ ν : FiniteProbability X,
    (ν.weights.support : Set X) ⊆ ↑μ.weights.support ∩ U → ∀ t : I, mix t μ ν ∈ A

namespace FiniteProbability

theorem linearExt_eq_sum (f : X → ℝ) (μ : FiniteProbability X) :
    linearExt f μ = ∑ x ∈ μ.weights.support, μ.weights x * f x := rfl

/-- The pump of `μ` along `φ ≥ 0`: the law with masses proportional to `μ(x) φ(x)`, or `μ` itself
if all these vanish. -/
def pump (φ : X → ℝ) (hφ : ∀ x, 0 ≤ φ x) (μ : FiniteProbability X) : FiniteProbability X :=
  if ha : 0 < linearExt φ μ then
    ⟨{ weights := Finsupp.onFinset μ.weights.support
          (fun x => μ.weights x * φ x / linearExt φ μ) (fun x hx => by
            refine Finsupp.mem_support_iff.mpr fun h0 => hx ?_
            simp [h0])
       nonneg := fun x => by
         simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.onFinset_apply]
         exact div_nonneg (mul_nonneg (μ.nonneg x) (hφ x)) ha.le
       total := by
         rw [Finsupp.onFinset_sum _ (fun _ => rfl), ← Finset.sum_div, ← linearExt_eq_sum]
         exact div_self ha.ne' }⟩
  else μ

variable {φ : X → ℝ} {hφ : ∀ x, 0 ≤ φ x}

theorem pump_weights {μ : FiniteProbability X} (ha : 0 < linearExt φ μ) (x : X) :
    (pump φ hφ μ).weights x = μ.weights x * φ x / linearExt φ μ := by
  unfold pump
  split_ifs
  rfl

theorem pump_of_not_pos {μ : FiniteProbability X} (ha : ¬ 0 < linearExt φ μ) :
    pump φ hφ μ = μ := by
  simp [pump, ha]

theorem support_pump_subset (μ : FiniteProbability X) :
    (pump φ hφ μ).weights.support ⊆ μ.weights.support := by
  by_cases ha : 0 < linearExt φ μ
  · intro x hx
    rw [Finsupp.mem_support_iff, pump_weights ha] at hx
    exact Finsupp.mem_support_iff.mpr fun h0 => hx (by simp [h0])
  · rw [pump_of_not_pos ha]

theorem ne_zero_of_mem_support_pump {μ : FiniteProbability X} (ha : 0 < linearExt φ μ) {x : X}
    (hx : x ∈ (pump φ hφ μ).weights.support) : φ x ≠ 0 := by
  rw [Finsupp.mem_support_iff, pump_weights ha] at hx
  exact fun h0 => hx (by simp [h0])

/-- When `φ` vanishes off `U`, the pump of `μ` is supported in `supp μ ∩ U`. -/
theorem support_pump_subset_inter {U : Set X} (hφU : ∀ x ∉ U, φ x = 0) {μ : FiniteProbability X}
    (ha : 0 < linearExt φ μ) :
    ((pump φ hφ μ).weights.support : Set X) ⊆ ↑μ.weights.support ∩ U := fun x hx =>
  ⟨support_pump_subset μ hx, by_contra fun hxU => ne_zero_of_mem_support_pump ha hx (hφU x hxU)⟩

/-- A law that gives positive mass to `U = {φ ≠ 0}` has `∑ μ(x) φ(x) > 0`. -/
theorem linearExt_pos (hφ : ∀ x, 0 ≤ φ x) {U : Set X} (hφU : ∀ x ∈ U, 0 < φ x)
    {μ : FiniteProbability X} (hμ : 0 < mass μ U) : 0 < linearExt φ μ := by
  obtain ⟨x, hxs, hxU⟩ := exists_mem_support_of_mass_pos hμ
  rw [linearExt_eq_sum]
  refine Finset.sum_pos' (fun y _ => mul_nonneg (μ.nonneg y) (hφ y)) ⟨x, hxs, ?_⟩
  exact mul_pos (lt_of_le_of_ne (μ.nonneg x) (Ne.symm (Finsupp.mem_support_iff.mp hxs)))
    (hφU x hxU)

section Estimate

variable [MetricSpace X]

omit [MetricSpace X] in
/-- A sum over a transport plan as a sum over the product of the supports. -/
theorem Coupling.sum_eq_sum_product {μ ν : FiniteProbability X} (q : Coupling μ ν)
    (g : X × X → ℝ) :
    q.weights.sum (fun p t => t * g p) =
      ∑ p ∈ μ.weights.support ×ˢ ν.weights.support, q.weights p * g p :=
  Finsupp.sum_of_support_subset _ q.support_subset _ (by simp)

/-- The partial plan `q_{xy} min(φ(x)/a, φ(y)/b)` between the pumped laws. -/
def pumpPlan {μ ν : FiniteProbability X} (q : Coupling μ ν) (ha : 0 < linearExt φ μ)
    (hb : 0 < linearExt φ ν) : PartialCoupling (pump φ hφ μ) (pump φ hφ ν) where
  weights := Finsupp.onFinset (μ.weights.support ×ˢ ν.weights.support)
    (fun p => q.weights p * min (φ p.1 / linearExt φ μ) (φ p.2 / linearExt φ ν)) (fun p hp => by
      refine q.support_subset (Finsupp.mem_support_iff.mpr fun h0 => hp ?_)
      simp [h0])
  nonneg p := by
    simp only [Finsupp.onFinset_apply]
    exact mul_nonneg (q.nonneg p) (le_min (div_nonneg (hφ _) ha.le) (div_nonneg (hφ _) hb.le))
  fst_le x := by
    rw [mapDomain_fst_apply (t := ν.weights.support) (fun p hp =>
      (Finset.mem_product.mp (Finsupp.support_onFinset_subset hp)).2), pump_weights ha,
      ← q.row_sum x, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [Finsupp.onFinset_apply, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) (q.nonneg _)
  snd_le y := by
    rw [mapDomain_snd_apply (s := μ.weights.support) (fun p hp =>
      (Finset.mem_product.mp (Finsupp.support_onFinset_subset hp)).1), pump_weights hb,
      ← q.col_sum y, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finsupp.onFinset_apply, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) (q.nonneg _)

/-- The pump estimate of the proof of Lemma 4.3, for one transport plan `q`:
`a · W₁(pump μ, pump ν) ≤ (1 + 2 L D) cost(q)`. -/
theorem mul_dist_pump_le_cost {L D : ℝ} (hφ1 : ∀ x, φ x ≤ 1) (hL : ∀ x y, φ x ≤ φ y + L * dist x y)
    (hL0 : 0 ≤ L) (hD : ∀ x y, φ x ≠ 0 → φ y ≠ 0 → dist x y ≤ D) (hD0 : 0 ≤ D)
    {μ ν : FiniteProbability X} (ha : 0 < linearExt φ μ) (hb : 0 < linearExt φ ν)
    (q : Coupling μ ν) :
    linearExt φ μ * dist (pump φ hφ μ) (pump φ hφ ν) ≤ (1 + 2 * L * D) * q.cost := by
  set a := linearExt φ μ with ha_def
  set b := linearExt φ ν with hb_def
  set S := μ.weights.support ×ˢ ν.weights.support
  set c : PartialCoupling (pump φ hφ μ) (pump φ hφ ν) := pumpPlan q ha hb
  set m : X × X → ℝ := fun p => min (φ p.1 / a) (φ p.2 / b)
  set k := q.cost
  have hk : k = ∑ p ∈ S, q.weights p * dist p.1 p.2 := Coupling.sum_eq_sum_product q _
  have haS : a = ∑ p ∈ S, q.weights p * φ p.1 := by
    rw [ha_def, ← q.sum_fst φ]; exact Coupling.sum_eq_sum_product q _
  have hbS : b = ∑ p ∈ S, q.weights p * φ p.2 := by
    rw [hb_def, ← q.sum_snd φ]; exact Coupling.sum_eq_sum_product q _
  have hcw : ∀ p, c.weights p = q.weights p * m p := fun p => rfl
  have hcS : c.weights.support ⊆ S := fun p hp => q.support_subset
    (Finsupp.mem_support_iff.mpr fun h0 =>
      Finsupp.mem_support_iff.mp hp (by rw [hcw p, h0, zero_mul]))
  have hmass : c.mass = ∑ p ∈ S, q.weights p * m p := by
    rw [PartialCoupling.mass, Finsupp.sum_of_support_subset _ hcS _ (by simp)]
    exact Finset.sum_congr rfl fun p _ => hcw p
  have hcost : c.cost = ∑ p ∈ S, q.weights p * m p * dist p.1 p.2 := by
    rw [PartialCoupling.cost, Finsupp.sum_of_support_subset _ hcS _ (by simp)]
    exact Finset.sum_congr rfl fun p _ => by rw [hcw p]
  -- `a · cost(c) ≤ cost(q)`
  have h1 : a * c.cost ≤ k := by
    rw [hcost, hk, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    have hm : a * m p ≤ 1 := by
      calc a * m p ≤ a * (φ p.1 / a) := mul_le_mul_of_nonneg_left (min_le_left _ _) ha.le
        _ = φ p.1 := by field_simp
        _ ≤ 1 := hφ1 _
    have := mul_le_mul_of_nonneg_right hm
      (mul_nonneg (q.nonneg p) (dist_nonneg (x := p.1) (y := p.2)))
    nlinarith [q.nonneg p, dist_nonneg (x := p.1) (y := p.2)]
  -- `|a − b| ≤ L cost(q)`
  have hab : b ≤ a + L * k := by
    rw [hbS, haS, hk, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p _ => ?_
    have := mul_le_mul_of_nonneg_left (hL p.2 p.1) (q.nonneg p)
    rw [dist_comm] at this
    nlinarith [this]
  set M := max a b
  have hMa : a ≤ M := le_max_left _ _
  have hMb : b ≤ M := le_max_right _ _
  have hM : M ≤ a + L * k := max_le (by nlinarith [q.cost_nonneg]) hab
  have hM0 : 0 < M := ha.trans_le hMa
  -- `M · mass(c) ≥ a − L cost(q)`
  have h2 : a - L * k ≤ M * c.mass := by
    rw [hmass, haS, hk, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun p _ => ?_
    have hpt : φ p.1 - L * dist p.1 p.2 ≤ M * m p := by
      rw [mul_min_of_nonneg _ _ hM0.le]
      refine le_min ?_ ?_
      · rw [← mul_div_assoc, le_div_iff₀ ha]
        nlinarith [mul_le_mul_of_nonneg_left hMa (hφ p.1),
          mul_nonneg (mul_nonneg hL0 (dist_nonneg (x := p.1) (y := p.2))) ha.le]
      · rw [← mul_div_assoc, le_div_iff₀ hb]
        nlinarith [mul_le_mul_of_nonneg_left hMb (hφ p.2),
          mul_le_mul_of_nonneg_right (hL p.1 p.2) hb.le]
    nlinarith [q.nonneg p]
  have hm1 : c.mass ≤ 1 := c.mass_le_one
  -- `a (1 − mass(c)) ≤ 2 L cost(q)`
  have h3 : a * (1 - c.mass) ≤ 2 * L * k := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hMa) (sub_nonneg.mpr hm1)]
  have hDc : ∀ x ∈ (pump φ hφ μ).weights.support, ∀ y ∈ (pump φ hφ ν).weights.support,
      dist x y ≤ D := fun x hx y hy =>
    hD x y (ne_zero_of_mem_support_pump ha hx) (ne_zero_of_mem_support_pump hb hy)
  have h4 := dist_le_cost_add_mul c hDc
  calc a * dist (pump φ hφ μ) (pump φ hφ ν) ≤ a * (c.cost + (1 - c.mass) * D) :=
        mul_le_mul_of_nonneg_left h4 ha.le
    _ = a * c.cost + a * (1 - c.mass) * D := by ring
    _ ≤ k + 2 * L * k * D := add_le_add h1 (mul_le_mul_of_nonneg_right h3 hD0)
    _ = (1 + 2 * L * D) * k := by ring

/-- The pump estimate: `W₁(pump μ, pump ν) ≤ (1 + 2 L D) / a · W₁(μ, ν)`. -/
theorem dist_pump_le {L D : ℝ} (hφ1 : ∀ x, φ x ≤ 1) (hL : ∀ x y, φ x ≤ φ y + L * dist x y)
    (hL0 : 0 ≤ L) (hD : ∀ x y, φ x ≠ 0 → φ y ≠ 0 → dist x y ≤ D) (hD0 : 0 ≤ D)
    {μ ν : FiniteProbability X} (ha : 0 < linearExt φ μ) (hb : 0 < linearExt φ ν) :
    dist (pump φ hφ μ) (pump φ hφ ν) ≤ (1 + 2 * L * D) / linearExt φ μ * dist μ ν := by
  have hC : 0 < 1 + 2 * L * D := by positivity
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set δ := ε * linearExt φ μ / (1 + 2 * L * D) with hδ_def
  have hδ0 : 0 < δ := by positivity
  have hδ : (1 + 2 * L * D) * δ = ε * linearExt φ μ := by
    rw [hδ_def]; field_simp [ha.ne']
  have hlt : wasserstein1 μ ν < dist μ ν + δ := by
    rw [← dist_eq_wasserstein1]; linarith
  obtain ⟨q, hq⟩ := exists_cost_lt hlt
  have h := mul_dist_pump_le_cost (hφ := hφ) hφ1 hL hL0 hD hD0 ha hb q
  have h' := mul_le_mul_of_nonneg_left hq.le hC.le
  rw [div_mul_eq_mul_div, div_add' _ _ _ ha.ne', le_div_iff₀ ha]
  nlinarith

/-- The pump is continuous on the laws with `∑ μ(x) φ(x) > 0`. -/
theorem continuousOn_pump {L D : ℝ} (hφ1 : ∀ x, φ x ≤ 1) (hL : ∀ x y, φ x ≤ φ y + L * dist x y)
    (hL0 : 0 ≤ L) (hD : ∀ x y, φ x ≠ 0 → φ y ≠ 0 → dist x y ≤ D) (hD0 : 0 ≤ D) :
    ContinuousOn (pump φ hφ) {μ | 0 < linearExt φ μ} := by
  intro μ ha
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hC : 0 < 1 + 2 * L * D := by positivity
  refine ⟨ε * linearExt φ μ / (1 + 2 * L * D), by have := ha.out; positivity, fun ν hb hνμ => ?_⟩
  rw [dist_comm]
  refine (dist_pump_le hφ1 hL hL0 hD hD0 ha hb).trans_lt ?_
  rw [dist_comm] at hνμ
  calc (1 + 2 * L * D) / linearExt φ μ * dist μ ν
      < (1 + 2 * L * D) / linearExt φ μ * (ε * linearExt φ μ / (1 + 2 * L * D)) :=
        mul_lt_mul_of_pos_left hνμ (div_pos hC ha)
    _ = ε := by
      have ha' : linearExt φ μ ≠ 0 := (show 0 < linearExt φ μ from ha).ne'
      field_simp

end Estimate

end FiniteProbability

open FiniteProbability

variable [MetricSpace X]

/-- **Lemma 4.3.** Let `A` have the mass concentration property `MCP(p, U)` with `p ≥ 0`, let `U`
have diameter at most `D`, and let `φ : X → [0, 1]` be Lipschitz with `φ⁻¹(0) = X ∖ U`. Then the
pump `μ ↦ ∑ (aᵢ φ(xᵢ) / ∑ⱼ aⱼ φ(xⱼ)) δ_{xᵢ}` is a continuous map `A → M_U`, and if `A` is
`U`-pumping convex, `H(μ, t) = (1 − t) μ + t pump(μ)` is a continuous map `A × [0, 1] → A`. -/
theorem lemma_4_3 {U : Set X} {A : Set (FiniteProbability X)} {p : ℝ} (hp : 0 ≤ p)
    (hA : MCP p U A) {D : ℝ} (hD : ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ D) {φ : X → ℝ}
    (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1) {K : NNReal} (hφL : LipschitzWith K φ)
    (hφU : ∀ x, φ x = 0 ↔ x ∉ U) :
    ContinuousOn (pump φ hφ0) A ∧ MapsTo (pump φ hφ0) A (M U) ∧
      (PumpingConvex U A →
        ContinuousOn (fun q : FiniteProbability X × I => mix q.2 q.1 (pump φ hφ0 q.1))
          (A ×ˢ univ) ∧
        MapsTo (fun q : FiniteProbability X × I => mix q.2 q.1 (pump φ hφ0 q.1))
          (A ×ˢ univ) A) := by
  have hpos : ∀ μ ∈ A, 0 < linearExt φ μ := fun μ hμ =>
    linearExt_pos hφ0 (U := U)
      (fun x hx => lt_of_le_of_ne (hφ0 x) fun h => (hφU x).mp h.symm hx)
      (hp.trans_lt (hA μ hμ))
  have hL : ∀ x y, φ x ≤ φ y + K * dist x y := fun x y => by
    have := (lipschitzWith_iff_dist_le_mul.mp hφL) x y
    rw [Real.dist_eq] at this
    linarith [le_abs_self (φ x - φ y)]
  have hD' : ∀ x y, φ x ≠ 0 → φ y ≠ 0 → dist x y ≤ max D 0 := fun x y hx hy =>
    (hD x (by_contra fun h => hx ((hφU x).mpr h)) y (by_contra fun h => hy ((hφU y).mpr h))).trans
      (le_max_left _ _)
  have hcont : ContinuousOn (pump φ hφ0) A :=
    (continuousOn_pump hφ1 hL K.2 hD' (le_max_right _ _)).mono fun μ hμ => hpos μ hμ
  have hsupp : ∀ μ ∈ A, ((pump φ hφ0 μ).weights.support : Set X) ⊆ ↑μ.weights.support ∩ U :=
    fun μ hμ => support_pump_subset_inter (fun x hx => (hφU x).mpr hx) (hpos μ hμ)
  refine ⟨hcont, fun μ hμ => (hsupp μ hμ).trans inter_subset_right, fun hconv =>
    ⟨lemma_2_1 hcont, fun q hq => hconv q.1 hq.1 _ (hsupp q.1 hq.1) q.2⟩⟩

end VietorisThickening
