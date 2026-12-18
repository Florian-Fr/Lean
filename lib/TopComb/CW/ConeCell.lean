module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Topology.Order.Lattice

@[expose] public section

/-!
# Closed cells of cones are balls

Let `c = {x | f x = 0 (f ∈ F), g x > 0 (g ∈ G)}` be a nonempty relatively open polyhedral cone
in a finite-dimensional real normed space `E`, with `0 ∉ c`, and let `ν : E → ℝ` be *radial*:
continuous, positively homogeneous and positive off `0` (`IsRadial`; the norm, or the square root
of a positive definite quadratic form). Then the closure of `c ∩ {ν = 1}` is a closed ball of
dimension `dim c − 1` with interior `c ∩ {ν = 1}`, by an explicit chart on the cube
`closedBall (0 : Fin m → ℝ) 1` (`ConeCell.Chart`).

The chart: pick `q ∈ c` and a complement `P` of `ℝq` in the span `W` of `c`, parametrized by
`j : ℝ^m ≅ P`. The closed cone `{x ∈ W | g x ≥ 0}` is the epigraph `{j v + t q | t ≥ γ v}` of the
positively homogeneous convex function `γ v = max_g (−g (j v) / g q)`, and
`v ↦ ν-normalization of j v + (1 − ‖v‖ + γ v) q` maps the closed cube homeomorphically onto the
closed cell, and the open cube onto the open cell (`Chart.image_closedBall`, `Chart.image_ball`,
`Chart.chartInv_chart`, `Chart.chart_chartInv`). `exists_chart` builds the chart of a relatively
open polyhedral cone, and `finrank_span_lt` compares the dimensions of a cone and of a cone in its
closure.

Used for the regular CW model of arXiv:1509.02959, Section 3 (`CW/ConeComplex.lean`).
-/

noncomputable section

open Set Metric Topology Filter Module

namespace TopComb.CW.ConeCell

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Radial functions -/

/-- A *radial* function: continuous, positively homogeneous and positive off the origin. Its level
set `{ν = 1}` is a sphere for the radial structure of `E`. -/
structure IsRadial (ν : E → ℝ) : Prop where
  continuous : Continuous ν
  smul : ∀ {t : ℝ}, 0 < t → ∀ x, ν (t • x) = t * ν x
  pos : ∀ {x : E}, x ≠ 0 → 0 < ν x

theorem IsRadial.zero {ν : E → ℝ} (h : IsRadial ν) : ν 0 = 0 := by
  have := h.smul (t := 2) two_pos 0
  simp only [smul_zero] at this
  linarith

theorem isRadial_norm : IsRadial (fun x : E => ‖x‖) :=
  ⟨continuous_norm, fun ht x => by simp [norm_smul, abs_of_pos ht], fun hx => norm_pos_iff.2 hx⟩

/-- The normalization `x ↦ x / ν x`. -/
def nrm (ν : E → ℝ) (x : E) : E := (ν x)⁻¹ • x

theorem IsRadial.nrm_apply {ν : E → ℝ} (h : IsRadial ν) {x : E} (hx : x ≠ 0) :
    ν (nrm ν x) = 1 := by
  rw [nrm, h.smul (inv_pos.2 (h.pos hx)), inv_mul_cancel₀ (h.pos hx).ne']

theorem IsRadial.nrm_smul {ν : E → ℝ} (h : IsRadial ν) {t : ℝ} (ht : 0 < t) (x : E) :
    nrm ν (t • x) = nrm ν x := by
  rw [nrm, nrm, h.smul ht, smul_smul, mul_inv, mul_comm t⁻¹ (ν x)⁻¹, mul_assoc,
    inv_mul_cancel₀ ht.ne', mul_one]

theorem nrm_eq_self {ν : E → ℝ} {x : E} (hx : ν x = 1) : nrm ν x = x := by
  simp [nrm, hx]

theorem IsRadial.nrm_ne_zero {ν : E → ℝ} (h : IsRadial ν) {x : E} (hx : x ≠ 0) :
    nrm ν x ≠ 0 :=
  smul_ne_zero (inv_ne_zero (h.pos hx).ne') hx

/-! ### Charts -/

/-- Chart data for a relatively open polyhedral cone `{x ∈ W | g x > 0 (g ∈ G)}`: a
parametrization `j` of a complement of `ℝq` in `W` with `q` in the cone, and left inverses `p`,
`τ` of `(v, t) ↦ j v + t q`. -/
structure Chart (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (m : ℕ) where
  /-- The parametrization of a complement of `ℝ q` in the span. -/
  j : (Fin m → ℝ) →L[ℝ] E
  /-- A point of the cone. -/
  q : E
  /-- The first component of the inverse of `(v, t) ↦ j v + t q`. -/
  p : E →L[ℝ] (Fin m → ℝ)
  /-- The second component of the inverse of `(v, t) ↦ j v + t q`. -/
  τ : E →L[ℝ] ℝ
  /-- The functionals of the strict inequalities. -/
  G : Finset (E →L[ℝ] ℝ)
  G_nonempty : G.Nonempty
  p_j : ∀ v, p (j v) = v
  p_q : p q = 0
  τ_j : ∀ v, τ (j v) = 0
  τ_q : τ q = 1
  g_q : ∀ g ∈ G, 0 < g q

namespace Chart

variable {m : ℕ} (A : Chart E m)

/-- The span `W = {j v + t q}`. -/
def span : Set E := {x | A.j (A.p x) + A.τ x • A.q = x}

/-- The open cone `{x ∈ W | g x > 0}`. -/
def cone : Set E := {x | x ∈ A.span ∧ ∀ g ∈ A.G, 0 < g x}

/-- The closed cone `{x ∈ W | g x ≥ 0}`. -/
def closedCone : Set E := {x | x ∈ A.span ∧ ∀ g ∈ A.G, 0 ≤ g x}

/-- `γ v = max_g (−g (j v) / g q)`: `j v + t q` lies in the closed cone iff `t ≥ γ v`. -/
def γ (v : Fin m → ℝ) : ℝ := A.G.sup' A.G_nonempty fun g => -g (A.j v) / g A.q

/-- The lift `v ↦ j v + (1 − ‖v‖ + γ v) q` of the cube to the closed cone. -/
def lift (v : Fin m → ℝ) : E := A.j v + (1 - ‖v‖ + A.γ v) • A.q

/-- The radial retraction of `ℝ^m` onto the closed unit cube. -/
def clampBall (v : Fin m → ℝ) : Fin m → ℝ := (max 1 ‖v‖)⁻¹ • v

/-- The chart of the closed cell, `v ↦ ν-normalization of the lift`. -/
def chart (ν : E → ℝ) (v : Fin m → ℝ) : E := nrm ν (A.lift (clampBall v))

/-- The inverse of the chart. -/
def chartInv (x : E) : Fin m → ℝ := (A.τ x - A.γ (A.p x) + ‖A.p x‖)⁻¹ • A.p x

theorem mem_span_iff {x : E} : x ∈ A.span ↔ ∃ v : Fin m → ℝ, ∃ t : ℝ, A.j v + t • A.q = x := by
  refine ⟨fun h => ⟨_, _, h⟩, ?_⟩
  rintro ⟨v, t, rfl⟩
  simp [span, A.p_j, A.p_q, A.τ_j, A.τ_q]

theorem p_add (v : Fin m → ℝ) (t : ℝ) : A.p (A.j v + t • A.q) = v := by
  simp [A.p_j, A.p_q]

theorem τ_add (v : Fin m → ℝ) (t : ℝ) : A.τ (A.j v + t • A.q) = t := by
  simp [A.τ_j, A.τ_q]

theorem smul_mem_span {x : E} (hx : x ∈ A.span) (t : ℝ) : t • x ∈ A.span := by
  obtain ⟨v, s, rfl⟩ := A.mem_span_iff.1 hx
  exact A.mem_span_iff.2 ⟨t • v, t * s, by simp [smul_add, smul_smul]⟩

theorem isClosed_span : IsClosed A.span :=
  isClosed_eq (by fun_prop) continuous_id

theorem isClosed_closedCone : IsClosed A.closedCone := by
  have : A.closedCone = A.span ∩ ⋂ g ∈ A.G, {x | 0 ≤ g x} := by
    ext x; simp [closedCone]
  rw [this]
  exact A.isClosed_span.inter (isClosed_biInter fun g _ => isClosed_le continuous_const g.continuous)

theorem cone_subset_closedCone : A.cone ⊆ A.closedCone :=
  fun _ hx => ⟨hx.1, fun g hg => (hx.2 g hg).le⟩

theorem γ_smul {t : ℝ} (ht : 0 ≤ t) (v : Fin m → ℝ) : A.γ (t • v) = t * A.γ v := by
  unfold γ
  rw [Finset.apply_sup'_eq_sup'_comp A.G_nonempty (fun a => t * a)
    (fun a b => mul_max_of_nonneg a b ht)]
  congr 1
  funext g
  simp only [map_smul, smul_eq_mul, Function.comp_apply]
  ring

theorem γ_zero : A.γ 0 = 0 := by
  simpa using A.γ_smul (le_refl 0) 0

theorem continuous_γ : Continuous A.γ := by
  unfold γ
  exact Continuous.finset_sup'_apply A.G_nonempty fun g _ => by fun_prop

/-- On the span, `g ≥ 0` for all `g` iff `γ (p x) ≤ τ x`. -/
theorem forall_nonneg_iff {x : E} (hx : x ∈ A.span) :
    (∀ g ∈ A.G, 0 ≤ g x) ↔ A.γ (A.p x) ≤ A.τ x := by
  rw [γ, Finset.sup'_le_iff]
  refine forall₂_congr fun g hg => ?_
  have hq := A.g_q g hg
  conv_lhs => rw [← hx]
  simp only [map_add, map_smul, smul_eq_mul]
  rw [div_le_iff₀ hq]
  constructor <;> intro h <;> linarith

/-- On the span, `g > 0` for all `g` iff `γ (p x) < τ x`. -/
theorem forall_pos_iff {x : E} (hx : x ∈ A.span) :
    (∀ g ∈ A.G, 0 < g x) ↔ A.γ (A.p x) < A.τ x := by
  rw [γ, Finset.sup'_lt_iff]
  refine forall₂_congr fun g hg => ?_
  have hq := A.g_q g hg
  conv_lhs => rw [← hx]
  simp only [map_add, map_smul, smul_eq_mul]
  rw [div_lt_iff₀ hq]
  constructor <;> intro h <;> linarith

theorem p_lift (v : Fin m → ℝ) : A.p (A.lift v) = v := A.p_add _ _

theorem τ_lift (v : Fin m → ℝ) : A.τ (A.lift v) = 1 - ‖v‖ + A.γ v := A.τ_add _ _

theorem lift_mem_span (v : Fin m → ℝ) : A.lift v ∈ A.span := A.mem_span_iff.2 ⟨_, _, rfl⟩

theorem lift_ne_zero (v : Fin m → ℝ) : A.lift v ≠ 0 := by
  intro h
  have h1 := A.p_lift v
  rw [h, map_zero] at h1
  have h2 := A.τ_lift v
  rw [h, map_zero, ← h1, norm_zero, A.γ_zero] at h2
  norm_num at h2

theorem lift_mem_closedCone_iff (v : Fin m → ℝ) : A.lift v ∈ A.closedCone ↔ ‖v‖ ≤ 1 := by
  rw [closedCone, mem_ofPred_eq, A.forall_nonneg_iff (A.lift_mem_span v), A.p_lift, A.τ_lift]
  simp only [A.lift_mem_span v, true_and]
  constructor <;> intro h <;> linarith

theorem lift_mem_cone_iff (v : Fin m → ℝ) : A.lift v ∈ A.cone ↔ ‖v‖ < 1 := by
  rw [cone, mem_ofPred_eq, A.forall_pos_iff (A.lift_mem_span v), A.p_lift, A.τ_lift]
  simp only [A.lift_mem_span v, true_and]
  constructor <;> intro h <;> linarith

theorem continuous_lift : Continuous A.lift :=
  A.j.continuous.add
    (((continuous_const.sub continuous_norm).add A.continuous_γ).smul continuous_const)

theorem clampBall_mem (v : Fin m → ℝ) : clampBall v ∈ closedBall (0 : Fin m → ℝ) 1 := by
  rw [mem_closedBall_zero_iff, clampBall, norm_smul, norm_inv, Real.norm_eq_abs,
    abs_of_pos (lt_max_of_lt_left one_pos)]
  rw [inv_mul_le_iff₀ (lt_max_of_lt_left one_pos), mul_one]
  exact le_max_right _ _

theorem clampBall_eq {v : Fin m → ℝ} (hv : v ∈ closedBall (0 : Fin m → ℝ) 1) : clampBall v = v := by
  rw [mem_closedBall_zero_iff] at hv
  simp [clampBall, max_eq_left hv]

theorem continuous_clampBall : Continuous (clampBall (m := m)) := by
  unfold clampBall
  refine Continuous.smul (Continuous.inv₀ (continuous_const.max continuous_norm) fun v => ?_)
    continuous_id
  exact (lt_max_of_lt_left one_pos).ne'

theorem chart_eq {ν : E → ℝ} {v : Fin m → ℝ} (hv : v ∈ closedBall (0 : Fin m → ℝ) 1) :
    A.chart ν v = nrm ν (A.lift v) := by
  rw [chart, clampBall_eq hv]

variable {ν : E → ℝ}

theorem continuous_chart (hν : IsRadial ν) : Continuous (A.chart ν) := by
  unfold chart nrm
  have hl := A.continuous_lift.comp continuous_clampBall
  refine Continuous.smul (Continuous.inv₀ (hν.continuous.comp hl) fun v => ?_) hl
  exact (hν.pos (A.lift_ne_zero _)).ne'

theorem chart_mem_span (v : Fin m → ℝ) : A.chart ν v ∈ A.span :=
  A.smul_mem_span (A.lift_mem_span _) _

theorem nu_chart (hν : IsRadial ν) (v : Fin m → ℝ) : ν (A.chart ν v) = 1 :=
  hν.nrm_apply (A.lift_ne_zero _)

theorem chart_ne_zero (hν : IsRadial ν) (v : Fin m → ℝ) : A.chart ν v ≠ 0 :=
  hν.nrm_ne_zero (A.lift_ne_zero _)

/-- The chart takes `v` to a positive multiple of its lift. -/
theorem chart_eq_smul (hν : IsRadial ν) {v : Fin m → ℝ}
    (hv : v ∈ closedBall (0 : Fin m → ℝ) 1) :
    ∃ s : ℝ, 0 < s ∧ A.chart ν v = s • A.lift v :=
  ⟨_, inv_pos.2 (hν.pos (A.lift_ne_zero v)), by rw [A.chart_eq hv, nrm]⟩

theorem mem_closedCone_smul_iff {x : E} {s : ℝ} (hs : 0 < s) :
    s • x ∈ A.closedCone ↔ x ∈ A.closedCone := by
  constructor
  · intro h
    have hx : x ∈ A.span := by
      have := A.smul_mem_span h.1 s⁻¹
      rwa [smul_smul, inv_mul_cancel₀ hs.ne', one_smul] at this
    refine ⟨hx, fun g hg => ?_⟩
    have := h.2 g hg
    rw [map_smul, smul_eq_mul] at this
    exact nonneg_of_mul_nonneg_right (by linarith) hs
  · intro h
    exact ⟨A.smul_mem_span h.1 s, fun g hg => by
      rw [map_smul, smul_eq_mul]; exact mul_nonneg hs.le (h.2 g hg)⟩

theorem mem_cone_smul_iff {x : E} {s : ℝ} (hs : 0 < s) : s • x ∈ A.cone ↔ x ∈ A.cone := by
  constructor
  · intro h
    have hx : x ∈ A.span := by
      have := A.smul_mem_span h.1 s⁻¹
      rwa [smul_smul, inv_mul_cancel₀ hs.ne', one_smul] at this
    refine ⟨hx, fun g hg => ?_⟩
    have := h.2 g hg
    rw [map_smul, smul_eq_mul] at this
    exact pos_of_mul_pos_right this hs.le
  · intro h
    exact ⟨A.smul_mem_span h.1 s, fun g hg => by
      rw [map_smul, smul_eq_mul]; exact mul_pos hs (h.2 g hg)⟩

theorem chart_mem_closedCone (hν : IsRadial ν) (v : Fin m → ℝ) : A.chart ν v ∈ A.closedCone := by
  obtain ⟨s, hs, h⟩ := A.chart_eq_smul hν (clampBall_mem v)
  have e : A.chart ν v = A.chart ν (clampBall v) := by
    rw [chart, chart, clampBall_eq (clampBall_mem v)]
  rw [e, h, A.mem_closedCone_smul_iff hs, A.lift_mem_closedCone_iff]
  exact mem_closedBall_zero_iff.1 (clampBall_mem v)

theorem chart_mem_cone_iff (hν : IsRadial ν) {v : Fin m → ℝ}
    (hv : v ∈ closedBall (0 : Fin m → ℝ) 1) : A.chart ν v ∈ A.cone ↔ ‖v‖ < 1 := by
  obtain ⟨s, hs, h⟩ := A.chart_eq_smul hν hv
  rw [h, A.mem_cone_smul_iff hs, A.lift_mem_cone_iff]

/-- The denominator of `chartInv`. -/
def den (x : E) : ℝ := A.τ x - A.γ (A.p x) + ‖A.p x‖

theorem continuous_den : Continuous A.den :=
  (A.τ.continuous.sub (A.continuous_γ.comp A.p.continuous)).add
    (continuous_norm.comp A.p.continuous)

theorem den_pos {x : E} (hx : x ∈ A.closedCone) (h0 : x ≠ 0) : 0 < A.den x := by
  have h1 := (A.forall_nonneg_iff hx.1).1 hx.2
  unfold den
  rcases (norm_nonneg (A.p x)).lt_or_eq with h | h
  · linarith
  · have hp : A.p x = 0 := norm_eq_zero.1 h.symm
    have hx1 := hx.1
    rw [span, mem_ofPred_eq, hp, map_zero, zero_add] at hx1
    rw [hp, A.γ_zero] at h1 ⊢
    rcases h1.lt_or_eq with h2 | h2
    · simpa using h2
    · exact absurd (by rw [← hx1, ← h2, zero_smul]) h0

theorem chartInv_chart (hν : IsRadial ν) {v : Fin m → ℝ}
    (hv : v ∈ closedBall (0 : Fin m → ℝ) 1) : A.chartInv (A.chart ν v) = v := by
  obtain ⟨s, hs, h⟩ := A.chart_eq_smul hν hv
  rw [h, chartInv, map_smul, map_smul, A.p_lift, A.τ_lift, A.γ_smul hs.le, norm_smul,
    Real.norm_eq_abs, abs_of_pos hs, smul_smul]
  have : (s * (1 - ‖v‖ + A.γ v) - s * A.γ v + s * ‖v‖) = s := by ring
  simp only [smul_eq_mul] at this ⊢
  rw [this, inv_mul_cancel₀ hs.ne', one_smul]

theorem chartInv_mem_closedBall {x : E} (hx : x ∈ A.closedCone) (h0 : x ≠ 0) :
    A.chartInv x ∈ closedBall (0 : Fin m → ℝ) 1 := by
  have hd := A.den_pos hx h0
  have h1 := (A.forall_nonneg_iff hx.1).1 hx.2
  rw [mem_closedBall_zero_iff, chartInv, norm_smul, norm_inv, Real.norm_eq_abs]
  change |A.den x|⁻¹ * ‖A.p x‖ ≤ 1
  rw [abs_of_pos hd, inv_mul_le_iff₀ hd, mul_one, den]
  linarith

theorem lift_chartInv {x : E} (hx : x ∈ A.closedCone) (h0 : x ≠ 0) :
    A.lift (A.chartInv x) = (A.den x)⁻¹ • x := by
  have hd := A.den_pos hx h0
  have hx1 : A.j (A.p x) + A.τ x • A.q = x := hx.1
  have hD : A.den x = A.τ x - A.γ (A.p x) + ‖A.p x‖ := rfl
  have key : A.lift (A.chartInv x) = (A.den x)⁻¹ • (A.j (A.p x) + A.τ x • A.q) := by
    have e : A.chartInv x = (A.den x)⁻¹ • A.p x := rfl
    rw [e, lift, A.γ_smul (inv_pos.2 hd).le, norm_smul, norm_inv, Real.norm_eq_abs,
      abs_of_pos hd, map_smul, smul_add, smul_smul]
    congr 2
    field_simp
    linarith
  rw [key, hx1]

theorem chart_chartInv (hν : IsRadial ν) {x : E} (hx : x ∈ A.closedCone) (h1 : ν x = 1) :
    A.chart ν (A.chartInv x) = x := by
  have h0 : x ≠ 0 := fun h => by rw [h, hν.zero] at h1; norm_num at h1
  rw [A.chart_eq (A.chartInv_mem_closedBall hx h0), A.lift_chartInv hx h0,
    hν.nrm_smul (inv_pos.2 (A.den_pos hx h0)), nrm_eq_self h1]

theorem chartInv_mem_ball_iff (hν : IsRadial ν) {x : E} (hx : x ∈ A.closedCone)
    (h1 : ν x = 1) : A.chartInv x ∈ ball (0 : Fin m → ℝ) 1 ↔ x ∈ A.cone := by
  have h0 : x ≠ 0 := fun h => by rw [h, hν.zero] at h1; norm_num at h1
  rw [mem_ball_zero_iff, ← A.chart_mem_cone_iff hν (A.chartInv_mem_closedBall hx h0),
    A.chart_chartInv hν hx h1]

theorem continuousOn_chartInv :
    ContinuousOn A.chartInv (A.closedCone ∩ {x | x ≠ 0}) := by
  unfold chartInv
  refine ContinuousOn.smul (ContinuousOn.inv₀ A.continuous_den.continuousOn fun x hx => ?_)
    A.p.continuous.continuousOn
  exact (A.den_pos hx.1 hx.2).ne'

theorem injOn_chart (hν : IsRadial ν) : InjOn (A.chart ν) (closedBall 0 1) := by
  intro v hv w hw h
  rw [← A.chartInv_chart hν hv, h, A.chartInv_chart hν hw]

theorem image_closedBall (hν : IsRadial ν) :
    A.chart ν '' closedBall 0 1 = A.closedCone ∩ {x | ν x = 1} := by
  ext x
  constructor
  · rintro ⟨v, -, rfl⟩
    exact ⟨A.chart_mem_closedCone hν v, A.nu_chart hν v⟩
  · rintro ⟨hx, h1⟩
    have h0 : x ≠ 0 := fun h => by rw [mem_ofPred_eq, h, hν.zero] at h1; norm_num at h1
    exact ⟨_, A.chartInv_mem_closedBall hx h0, A.chart_chartInv hν hx h1⟩

theorem image_ball (hν : IsRadial ν) :
    A.chart ν '' ball 0 1 = A.cone ∩ {x | ν x = 1} := by
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨(A.chart_mem_cone_iff hν (ball_subset_closedBall hv)).2 (mem_ball_zero_iff.1 hv),
      A.nu_chart hν v⟩
  · rintro ⟨hx, h1⟩
    exact ⟨_, (A.chartInv_mem_ball_iff hν (A.cone_subset_closedCone hx) h1).2 hx,
      A.chart_chartInv hν (A.cone_subset_closedCone hx) h1⟩

theorem image_sphere (hν : IsRadial ν) :
    A.chart ν '' sphere 0 1 = (A.closedCone \ A.cone) ∩ {x | ν x = 1} := by
  have h := (A.injOn_chart hν).image_sdiff_subset (ball_subset_closedBall (x := 0) (ε := 1))
  rw [closedBall_sdiff_ball] at h
  rw [h, A.image_closedBall hν, A.image_ball hν]
  ext x
  simp only [Set.mem_sdiff, mem_inter_iff, mem_ofPred_eq]
  tauto

/-- The closed cell is the closure of the open cell. -/
theorem closure_cone_inter (hν : IsRadial ν) :
    closure (A.cone ∩ {x | ν x = 1}) = A.closedCone ∩ {x | ν x = 1} := by
  refine Subset.antisymm (closure_minimal (inter_subset_inter_left _ A.cone_subset_closedCone)
    (A.isClosed_closedCone.inter (isClosed_eq hν.continuous continuous_const))) ?_
  rw [← A.image_closedBall hν, ← A.image_ball hν, ← closure_ball (0 : Fin m → ℝ) one_ne_zero]
  exact image_closure_subset_closure_image (A.continuous_chart hν)

end Chart

/-! ### Charts of relatively open polyhedral cones -/

/-- The subspace `{x | f x = 0 (f ∈ F)}`. -/
def kerSub (F : Set (E →L[ℝ] ℝ)) : Submodule ℝ E where
  carrier := {x | ∀ f ∈ F, f x = 0}
  add_mem' hx hy f hf := by simp [hx f hf, hy f hf]
  zero_mem' f _ := map_zero f
  smul_mem' a x hx f hf := by simp [hx f hf]

/-- The relatively open polyhedral cone `{x | f x = 0 (f ∈ F), g x > 0 (g ∈ G)}`. -/
def polyCone (F G : Set (E →L[ℝ] ℝ)) : Set E := {x | (∀ f ∈ F, f x = 0) ∧ ∀ g ∈ G, 0 < g x}

/-- Its closure (for a nonempty cone): `{x | f x = 0 (f ∈ F), g x ≥ 0 (g ∈ G)}`. -/
def polyClosedCone (F G : Set (E →L[ℝ] ℝ)) : Set E :=
  {x | (∀ f ∈ F, f x = 0) ∧ ∀ g ∈ G, 0 ≤ g x}

theorem polyCone_subset_kerSub (F G : Set (E →L[ℝ] ℝ)) : polyCone F G ⊆ kerSub F :=
  fun _ hx => hx.1

/-- The span and the vector span of a set closed under doubling agree. -/
theorem vectorSpan_eq_span {c : Set E} (hc : ∀ x ∈ c, (2 : ℝ) • x ∈ c) :
    vectorSpan ℝ c = Submodule.span ℝ c := by
  rw [vectorSpan_def]
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 fun x hx => ?_)
  · rintro _ ⟨a, ha, b, hb, rfl⟩
    exact Submodule.sub_mem _ (Submodule.subset_span ha) (Submodule.subset_span hb)
  · refine Submodule.subset_span ⟨_, hc x hx, x, hx, ?_⟩
    simp only [vsub_eq_sub]
    rw [two_smul, add_sub_cancel_right]

/-- A nonempty relatively open polyhedral cone spans the subspace cut out by its equations. -/
theorem span_polyCone {F G : Set (E →L[ℝ] ℝ)} (hG : G.Finite) (hne : (polyCone F G).Nonempty) :
    Submodule.span ℝ (polyCone F G) = kerSub F := by
  refine le_antisymm (Submodule.span_le.2 (polyCone_subset_kerSub F G)) fun w hw => ?_
  obtain ⟨q, hq⟩ := hne
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ g ∈ G, 0 < g (q + t • w) := by
    refine (Filter.eventually_all_finite hG).2 fun g hg => ?_
    have hcont : Continuous fun t : ℝ => g (q + t • w) := by fun_prop
    have h0 : 0 < g (q + (0 : ℝ) • w) := by simpa using hq.2 g hg
    exact hcont.continuousAt.eventually (lt_mem_nhds h0)
  obtain ⟨t, ht, ht0⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := ({0}ᶜ : Set ℝ)))).exists
  have h1 : q + t • w ∈ polyCone F G := ⟨fun f hf => by simp [hq.1 f hf, hw f hf], ht⟩
  have h2 : t • w ∈ Submodule.span ℝ (polyCone F G) := by
    simpa using Submodule.sub_mem _ (Submodule.subset_span h1) (Submodule.subset_span hq)
  have := Submodule.smul_mem _ t⁻¹ h2
  rwa [smul_smul, inv_mul_cancel₀ ht0, one_smul] at this

variable [FiniteDimensional ℝ E]

/-- The chart of a nonempty relatively open polyhedral cone `c ∌ 0` of dimension `m + 1`. -/
theorem exists_chart {F G : Set (E →L[ℝ] ℝ)} (hG : G.Finite) (hne : (polyCone F G).Nonempty)
    (h0 : (0 : E) ∉ polyCone F G) {m : ℕ}
    (hm : finrank ℝ (Submodule.span ℝ (polyCone F G)) = m + 1) :
    ∃ A : Chart E m, A.cone = polyCone F G ∧ A.closedCone = polyClosedCone F G := by
  obtain ⟨q, hq⟩ := hne
  have hq0 : q ≠ 0 := fun h => h0 (h ▸ hq)
  obtain ⟨g0, -, hg0⟩ := exists_dual_vector ℝ q (norm_ne_zero_iff.2 hq0)
  set τ0 : E →L[ℝ] ℝ := ‖q‖⁻¹ • g0
  have hτ0 : τ0 q = 1 := by
    simp [τ0, hg0, norm_ne_zero_iff.2 hq0]
  set W := kerSub (E := E) F
  have hqW : q ∈ W := hq.1
  set P : Submodule ℝ E := W ⊓ LinearMap.ker (τ0 : E →ₗ[ℝ] ℝ)
  have hsup : P ⊔ (ℝ ∙ q) = W := by
    refine le_antisymm (sup_le inf_le_left ((Submodule.span_singleton_le_iff_mem _ _).2 hqW))
      fun w hw => Submodule.mem_sup.2 ⟨w - τ0 w • q, ⟨Submodule.sub_mem _ hw
        (Submodule.smul_mem _ _ hqW), ?_⟩, τ0 w • q,
        Submodule.mem_span_singleton.2 ⟨τ0 w, rfl⟩, by abel⟩
    simp [hτ0]
  have hinf : P ⊓ (ℝ ∙ q) = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx.2
    have : τ0 (a • q) = 0 := hx.1.2
    simp [hτ0] at this
    simp [this]
  have hP : finrank ℝ P = m := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq P (ℝ ∙ q)
    rw [hsup, hinf, finrank_bot, add_zero, finrank_span_singleton hq0] at h
    have hW : finrank ℝ W = m + 1 := by
      rw [show W = Submodule.span ℝ (polyCone F G) from (span_polyCone hG ⟨q, hq⟩).symm]
      exact hm
    omega
  set e : P ≃ₗ[ℝ] (Fin m → ℝ) := (Module.finBasisOfFinrankEq ℝ P hP).equivFun
  set j : (Fin m → ℝ) →L[ℝ] E := LinearMap.toContinuousLinearMap (P.subtype ∘ₗ e.symm.toLinearMap)
  have hjP : ∀ v, j v ∈ P := fun v => (e.symm v).2
  have hτj : ∀ v, τ0 (j v) = 0 := fun v => (hjP v).2
  set Φ : ((Fin m → ℝ) × ℝ) →ₗ[ℝ] E := (j : (Fin m → ℝ) →ₗ[ℝ] E).coprod (LinearMap.toSpanSingleton ℝ E q)
  have hΦ : ∀ v t, Φ (v, t) = j v + t • q := fun v t => by
    simp [Φ, LinearMap.coprod_apply]
  have hker : LinearMap.ker Φ = ⊥ := by
    refine (LinearMap.ker_eq_bot').2 fun ⟨v, t⟩ h => ?_
    rw [hΦ] at h
    have ht : t = 0 := by simpa [hτj, hτ0] using congrArg τ0 h
    subst ht
    have hv : e.symm v = 0 := by
      apply Subtype.ext
      simpa [j] using h
    simp [show v = 0 by simpa using congrArg e hv]
  obtain ⟨Ψ, hΨ⟩ := Φ.exists_leftInverse_of_injective hker
  have hΨΦ : ∀ v t, Ψ (j v + t • q) = (v, t) := fun v t => by
    rw [← hΦ]; exact LinearMap.congr_fun hΨ (v, t)
  set p : E →L[ℝ] (Fin m → ℝ) := LinearMap.toContinuousLinearMap (LinearMap.fst ℝ _ _ ∘ₗ Ψ)
  set τ : E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (LinearMap.snd ℝ _ _ ∘ₗ Ψ)
  have hp : ∀ (v : Fin m → ℝ) (t : ℝ), p (j v + t • q) = v := fun v t => by
    change (Ψ (j v + t • q)).1 = v
    rw [hΨΦ]
  have hτ : ∀ (v : Fin m → ℝ) (t : ℝ), τ (j v + t • q) = t := fun v t => by
    change (Ψ (j v + t • q)).2 = t
    rw [hΨΦ]
  have hGne : hG.toFinset.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Set.Finite.toFinset_eq_empty] at hemp
    exact h0 ⟨fun f _ => map_zero f, by simp [hemp]⟩
  let A : Chart E m :=
    { j := j, q := q, p := p, τ := τ, G := hG.toFinset, G_nonempty := hGne
      p_j := fun v => by simpa using hp v 0
      p_q := by simpa using hp 0 1
      τ_j := fun v => by simpa using hτ v 0
      τ_q := by simpa using hτ 0 1
      g_q := fun g hg => hq.2 g ((Set.Finite.mem_toFinset hG).1 hg) }
  have hspan : ∀ x, x ∈ A.span ↔ x ∈ W := by
    intro x
    constructor
    · intro hx
      rw [← hx]
      exact Submodule.add_mem _ (inf_le_left (a := W) (hjP _))
        (Submodule.smul_mem _ _ hqW)
    · intro hx
      have hxP : x - τ0 x • q ∈ P :=
        ⟨Submodule.sub_mem _ hx (Submodule.smul_mem _ _ hqW), by simp [hτ0]⟩
      obtain ⟨v, hv⟩ : ∃ v, j v = x - τ0 x • q :=
        ⟨e ⟨_, hxP⟩, by simp [j]⟩
      have hx' : x = j v + τ0 x • q := by rw [hv]; abel
      change j (p x) + τ x • q = x
      rw [hx', hp, hτ]
  have hG' : ∀ g, g ∈ A.G ↔ g ∈ G := fun g => Set.Finite.mem_toFinset hG
  refine ⟨A, ?_, ?_⟩
  · ext x
    simp only [Chart.cone, polyCone, mem_ofPred_eq, hspan, hG']
    exact Iff.rfl
  · ext x
    simp only [Chart.closedCone, polyClosedCone, mem_ofPred_eq, hspan, hG']
    exact Iff.rfl

/-- A cone in the closure of another, and disjoint from it, has smaller dimension. -/
theorem finrank_span_lt {F G F' G' : Set (E →L[ℝ] ℝ)} (hG : G.Finite) (hG' : G'.Finite)
    (hne : (polyCone F G).Nonempty) (hne' : (polyCone F' G').Nonempty)
    (hsub : polyCone F' G' ⊆ closure (polyCone F G))
    (hdisj : Disjoint (polyCone F G) (polyCone F' G')) :
    finrank ℝ (Submodule.span ℝ (polyCone F' G')) < finrank ℝ (Submodule.span ℝ (polyCone F G)) := by
  have hle : Submodule.span ℝ (polyCone F' G') ≤ Submodule.span ℝ (polyCone F G) :=
    Submodule.span_le.2 (hsub.trans (closure_minimal Submodule.subset_span
      (Submodule.isClosed_of_finiteDimensional _)))
  refine lt_of_le_of_ne (Submodule.finrank_mono hle) fun heq => ?_
  have hspan := Submodule.eq_of_le_of_finrank_eq hle heq
  rw [span_polyCone hG' hne', span_polyCone hG hne] at hspan
  obtain ⟨q, hq⟩ := hne'
  have hU : IsOpen {x : E | ∀ g ∈ G', 0 < g x} := by
    have : {x : E | ∀ g ∈ G', 0 < g x} = ⋂ g ∈ G', {x | 0 < g x} := by ext; simp
    rw [this]
    exact hG'.isOpen_biInter fun g _ => isOpen_lt continuous_const g.continuous
  obtain ⟨x, hxU, hxc⟩ := mem_closure_iff_nhds.1 (hsub hq) _ (hU.mem_nhds hq.2)
  have hxW : x ∈ kerSub F' := hspan ▸ polyCone_subset_kerSub F G hxc
  exact hdisj.le_bot ⟨hxc, hxW, hxU⟩

end TopComb.CW.ConeCell
