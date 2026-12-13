module

public import TopComb.MetricThickening.Metric
public import Mathlib.Topology.Homotopy.Basic
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.UnitInterval
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Tactic.Module

@[expose] public section

/-!
# Linear homotopies in metric thickenings

For `s ∈ [0, 1]` the convex combination `(1 − s)μ + sν` of two finite probability laws
(`FiniteProbability.mix`) depends continuously on `(s, μ, ν)` for the first Wasserstein metric:

`W₁((1 − s)μ + sν, (1 − s')μ' + s'ν') ≤ |s − s'| W₁(μ, ν) + W₁(μ, μ') + W₁(ν, ν')`

(`FiniteProbability.dist_mix_le`), from the convexity of transport costs and the transport plan
that moves the mass `|s − s'|` from `μ` to `ν`. In a metric thickening `VR^m(X; δ)` the
combination stays in the thickening when the union of the two supports has diameter at most `δ`
(`MetricThickening.mix`), and it is continuous there (`MetricThickening.continuous_mix`, Lemma 3.8
of M. Adamaszek, H. Adams, F. Frick, *Metric reconstruction via optimal transport*,
arXiv:1706.04876). The linear homotopy between two continuous maps into the
thickening whose values have supports of small common diameter is
`MetricThickening.linearHomotopy`. A law is joined to the Dirac mass at any point of its support
by such a segment, so `VR^m(X; δ)` is path-connected when `X` is and `δ ≥ 0`
(`MetricThickening.pathConnectedSpace`).
-/

noncomputable section

open Finsupp Finset unitInterval

namespace TopComb.FiniteProbability

variable {X : Type*}

/-- The convex combination `(1 − s)μ + sν` of two finite probability laws, `s ∈ [0, 1]`. -/
def mix (s : I) (μ ν : FiniteProbability X) : FiniteProbability X :=
  ⟨Convexity.convexCombPair (1 - (s : ℝ)) s (sub_nonneg.mpr s.2.2) s.2.1 (by ring)
    μ.toStdSimplex ν.toStdSimplex⟩

@[simp] theorem weights_mix (s : I) (μ ν : FiniteProbability X) :
    (mix s μ ν).weights = (1 - (s : ℝ)) • μ.weights + (s : ℝ) • ν.weights :=
  Convexity.StdSimplex.weights_convexCombPair _ _ _ _ _ _ _

theorem support_mix_subset (s : I) (μ ν : FiniteProbability X) :
    ((mix s μ ν).weights.support : Set X) ⊆ ↑μ.weights.support ∪ ↑ν.weights.support := by
  intro x hx
  rw [Finset.mem_coe, Finsupp.mem_support_iff, weights_mix, Finsupp.add_apply,
    Finsupp.smul_apply, Finsupp.smul_apply] at hx
  by_contra h
  simp only [Set.mem_union, Finset.mem_coe, Finsupp.mem_support_iff, not_or, not_not] at h
  rw [h.1, h.2] at hx
  simp at hx

@[simp] theorem mix_zero (μ ν : FiniteProbability X) : mix 0 μ ν = μ := by
  ext x
  simp

@[simp] theorem mix_one (μ ν : FiniteProbability X) : mix 1 μ ν = ν := by
  ext x
  simp

namespace Coupling

variable [MetricSpace X]

/-- The transport cost is a linear function of the weights of the plan. -/
theorem cost_eq_linearCombination {μ ν : FiniteProbability X} (π : Coupling μ ν) :
    π.cost = Finsupp.linearCombination ℝ (fun p : X × X => dist p.1 p.2) π.weights := by
  simp [cost, Finsupp.linearCombination_apply, smul_eq_mul]

/-- The convex combination of two transport plans with the same coefficients. -/
def mix (s : I) {μ μ' ν ν' : FiniteProbability X} (π : Coupling μ μ') (ρ : Coupling ν ν') :
    Coupling (FiniteProbability.mix s μ ν) (FiniteProbability.mix s μ' ν') where
  weights := (1 - (s : ℝ)) • π.weights + (s : ℝ) • ρ.weights
  nonneg p := by
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr s.2.2) (π.nonneg p))
      (mul_nonneg s.2.1 (ρ.nonneg p))
  fst_eq := by
    rw [Finsupp.mapDomain_add, Finsupp.mapDomain_smul, Finsupp.mapDomain_smul, π.fst_eq,
      ρ.fst_eq, weights_mix]
  snd_eq := by
    rw [Finsupp.mapDomain_add, Finsupp.mapDomain_smul, Finsupp.mapDomain_smul, π.snd_eq,
      ρ.snd_eq, weights_mix]

theorem cost_mix (s : I) {μ μ' ν ν' : FiniteProbability X} (π : Coupling μ μ')
    (ρ : Coupling ν ν') : (mix s π ρ).cost = (1 - (s : ℝ)) * π.cost + s * ρ.cost := by
  rw [cost_eq_linearCombination, cost_eq_linearCombination, cost_eq_linearCombination]
  change Finsupp.linearCombination ℝ _ ((1 - (s : ℝ)) • π.weights + (s : ℝ) • ρ.weights) = _
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- For `s ≤ s'`, the plan that keeps `(1 − s')μ + sν` in place and moves the mass `s' − s` from
`μ` to `ν` along `π`. -/
def shift {s s' : I} (hss' : (s : ℝ) ≤ s') {μ ν : FiniteProbability X} (π : Coupling μ ν) :
    Coupling (FiniteProbability.mix s μ ν) (FiniteProbability.mix s' μ ν) where
  weights := (1 - (s' : ℝ)) • (diag μ).weights + (s : ℝ) • (diag ν).weights +
    ((s' : ℝ) - s) • π.weights
  nonneg p := by
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    exact add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr s'.2.2) ((diag μ).nonneg p))
      (mul_nonneg s.2.1 ((diag ν).nonneg p))) (mul_nonneg (sub_nonneg.mpr hss') (π.nonneg p))
  fst_eq := by
    rw [Finsupp.mapDomain_add, Finsupp.mapDomain_add, Finsupp.mapDomain_smul,
      Finsupp.mapDomain_smul, Finsupp.mapDomain_smul, (diag μ).fst_eq, (diag ν).fst_eq, π.fst_eq,
      weights_mix]
    module
  snd_eq := by
    rw [Finsupp.mapDomain_add, Finsupp.mapDomain_add, Finsupp.mapDomain_smul,
      Finsupp.mapDomain_smul, Finsupp.mapDomain_smul, (diag μ).snd_eq, (diag ν).snd_eq, π.snd_eq,
      weights_mix]
    module

theorem cost_shift {s s' : I} (hss' : (s : ℝ) ≤ s') {μ ν : FiniteProbability X}
    (π : Coupling μ ν) : (shift hss' π).cost = ((s' : ℝ) - s) * π.cost := by
  have hμ := cost_diag μ
  have hν := cost_diag ν
  rw [cost_eq_linearCombination] at hμ hν ⊢
  rw [cost_eq_linearCombination]
  change Finsupp.linearCombination ℝ _ ((1 - (s' : ℝ)) • (diag μ).weights +
    (s : ℝ) • (diag ν).weights + ((s' : ℝ) - s) • π.weights) = _
  rw [map_add, map_add, map_smul, map_smul, map_smul, hμ, hν]
  simp

end Coupling

variable [MetricSpace X]

/-- Transport costs are jointly convex: `W₁((1 − s)μ + sν, (1 − s)μ' + sν')` is at most
`(1 − s) W₁(μ, μ') + s W₁(ν, ν')`. -/
theorem dist_mix_mix_le (s : I) (μ μ' ν ν' : FiniteProbability X) :
    dist (mix s μ ν) (mix s μ' ν') ≤ (1 - (s : ℝ)) * dist μ μ' + s * dist ν ν' := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨π, hπ⟩ := exists_cost_lt (μ := μ) (ν := μ')
    (lt_add_of_pos_right (wasserstein1 μ μ') hε)
  obtain ⟨ρ, hρ⟩ := exists_cost_lt (μ := ν) (ν := ν')
    (lt_add_of_pos_right (wasserstein1 ν ν') hε)
  have h := dist_le_cost (Coupling.mix s π ρ)
  rw [Coupling.cost_mix] at h
  have hs0 : (0 : ℝ) ≤ s := s.2.1
  have hs1 : (0 : ℝ) ≤ 1 - s := sub_nonneg.mpr s.2.2
  simp only [dist_eq_wasserstein1] at h ⊢
  have h1 := mul_le_mul_of_nonneg_left hπ.le hs1
  have h2 := mul_le_mul_of_nonneg_left hρ.le hs0
  nlinarith

/-- Moving the parameter of a convex combination: `W₁((1 − s)μ + sν, (1 − s')μ + s'ν)` is at
most `|s − s'| W₁(μ, ν)`. -/
theorem dist_mix_le_abs_sub (s s' : I) (μ ν : FiniteProbability X) :
    dist (mix s μ ν) (mix s' μ ν) ≤ |(s : ℝ) - s'| * dist μ ν := by
  wlog hss' : (s : ℝ) ≤ s' generalizing s s'
  · rw [dist_comm, abs_sub_comm]
    exact this s' s (le_of_not_ge hss')
  apply le_of_forall_pos_lt_add
  intro ε hε
  have hd : 0 ≤ (s' : ℝ) - s := sub_nonneg.mpr hss'
  obtain ⟨π, hπ⟩ := exists_cost_lt (μ := μ) (ν := ν)
    (lt_add_of_pos_right (wasserstein1 μ ν) (show 0 < ε / ((s' : ℝ) - s + 1) by positivity))
  have h := dist_le_cost (Coupling.shift hss' π)
  rw [Coupling.cost_shift] at h
  rw [abs_sub_comm, abs_of_nonneg hd, dist_eq_wasserstein1 μ ν]
  have h1 := mul_le_mul_of_nonneg_left hπ.le hd
  have h2 : ((s' : ℝ) - s) * (ε / ((s' : ℝ) - s + 1)) < ε := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  nlinarith

/-- `W₁((1 − s)μ + sν, (1 − s')μ' + s'ν') ≤ |s − s'| W₁(μ, ν) + W₁(μ, μ') + W₁(ν, ν')`. -/
theorem dist_mix_le (s s' : I) (μ ν μ' ν' : FiniteProbability X) :
    dist (mix s μ ν) (mix s' μ' ν') ≤
      |(s : ℝ) - s'| * dist μ ν + dist μ μ' + dist ν ν' := by
  have h1 := dist_mix_le_abs_sub s s' μ ν
  have h2 := dist_mix_mix_le s' μ μ' ν ν'
  have hs0 : (0 : ℝ) ≤ s' := s'.2.1
  have hs1 : (s' : ℝ) ≤ 1 := s'.2.2
  have hμ := dist_nonneg (x := μ) (y := μ')
  have hν := dist_nonneg (x := ν) (y := ν')
  calc dist (mix s μ ν) (mix s' μ' ν')
      ≤ dist (mix s μ ν) (mix s' μ ν) + dist (mix s' μ ν) (mix s' μ' ν') := dist_triangle _ _ _
    _ ≤ |(s : ℝ) - s'| * dist μ ν + dist μ μ' + dist ν ν' := by nlinarith

/-- The convex combination `(s, μ, ν) ↦ (1 − s)μ + sν` is continuous for the first Wasserstein
metric. -/
theorem continuous_mix :
    Continuous fun p : I × FiniteProbability X × FiniteProbability X => mix p.1 p.2.1 p.2.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨s, μ, ν⟩
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hcont : Continuous fun p : I × FiniteProbability X × FiniteProbability X =>
      |(p.1 : ℝ) - s| * dist p.2.1 p.2.2 + dist p.2.1 μ + dist p.2.2 ν := by
    fun_prop
  have hlim := hcont.tendsto (s, μ, ν)
  simp only [sub_self, abs_zero, zero_mul, dist_self, add_zero] at hlim
  refine squeeze_zero (fun _ => dist_nonneg) (fun p => ?_) hlim
  exact dist_mix_le p.1 s p.2.1 p.2.2 μ ν

end TopComb.FiniteProbability

namespace TopComb.MetricThickening

variable {X : Type*} [MetricSpace X] {δ : ℝ}

/-- Two laws of the thickening whose supports together have diameter at most `δ`. -/
def Compatible (μ ν : MetricThickening X δ) : Prop :=
  ∀ x ∈ (μ.weights.support : Set X) ∪ ↑ν.weights.support,
    ∀ y ∈ (μ.weights.support : Set X) ∪ ↑ν.weights.support, dist x y ≤ δ

/-- The convex combination `(1 − s)μ + sν` of two laws of `VR^m(X; δ)` whose supports together
have diameter at most `δ`. -/
def mix (s : I) (μ ν : MetricThickening X δ) (h : Compatible μ ν) : MetricThickening X δ where
  toFiniteProbability := FiniteProbability.mix s μ.toFiniteProbability ν.toFiniteProbability
  dist_le x hx y hy := h x (FiniteProbability.support_mix_subset s _ _ hx) y
    (FiniteProbability.support_mix_subset s _ _ hy)

@[simp] theorem weights_mix (s : I) (μ ν : MetricThickening X δ) (h : Compatible μ ν) :
    (mix s μ ν h).weights = (1 - (s : ℝ)) • μ.weights + (s : ℝ) • ν.weights :=
  FiniteProbability.weights_mix s _ _

theorem support_mix_subset (s : I) (μ ν : MetricThickening X δ) (h : Compatible μ ν) :
    ((mix s μ ν h).weights.support : Set X) ⊆ ↑μ.weights.support ∪ ↑ν.weights.support :=
  FiniteProbability.support_mix_subset s _ _

@[simp] theorem mix_zero (μ ν : MetricThickening X δ) (h : Compatible μ ν) : mix 0 μ ν h = μ :=
  toFiniteProbability_injective (FiniteProbability.mix_zero _ _)

@[simp] theorem mix_one (μ ν : MetricThickening X δ) (h : Compatible μ ν) : mix 1 μ ν h = ν :=
  toFiniteProbability_injective (FiniteProbability.mix_one _ _)

theorem compatible_self (μ : MetricThickening X δ) : Compatible μ μ := by
  intro x hx y hy
  rw [Set.union_self] at hx hy
  exact μ.dist_le x hx y hy

theorem dist_mix_le (s s' : I) (μ ν μ' ν' : MetricThickening X δ) (h : Compatible μ ν)
    (h' : Compatible μ' ν') :
    dist (mix s μ ν h) (mix s' μ' ν' h') ≤ |(s : ℝ) - s'| * dist μ ν + dist μ μ' + dist ν ν' :=
  FiniteProbability.dist_mix_le s s' _ _ _ _

/-- **Lemma 3.8 of Adamaszek–Adams–Frick** (arXiv:1706.04876): the linear homotopy
`((μ, ν), s) ↦ (1 − s)μ + sν` is continuous on the pairs of laws of `VR^m(X; δ)` whose supports
together have diameter at most `δ`. -/
theorem continuous_mix :
    Continuous fun p :
        {q : MetricThickening X δ × MetricThickening X δ // Compatible q.1 q.2} × I =>
      mix p.2 p.1.1.1 p.1.1.2 p.1.2 := by
  have h := FiniteProbability.continuous_mix (X := X).comp
    (show Continuous fun p : {q : MetricThickening X δ × MetricThickening X δ //
        Compatible q.1 q.2} × I =>
        (p.2, p.1.1.1.toFiniteProbability, p.1.1.2.toFiniteProbability) by
      have hi := isometry_toFiniteProbability (X := X) (δ := δ)
      fun_prop)
  exact isometry_toFiniteProbability.isEmbedding.isInducing.continuous_iff.mpr h

/-- The linear homotopy is continuous along continuous families of compatible pairs. -/
theorem continuous_mix_of_continuous {Z : Type*} [TopologicalSpace Z]
    {f g : Z → MetricThickening X δ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ z, Compatible (f z) (g z)) :
    Continuous fun p : I × Z => mix p.1 (f p.2) (g p.2) (h p.2) := by
  let G : I × Z → {q : MetricThickening X δ × MetricThickening X δ // Compatible q.1 q.2} × I :=
    fun p => (⟨(f p.2, g p.2), h p.2⟩, p.1)
  have hG : Continuous G :=
    (((hf.comp continuous_snd).prodMk (hg.comp continuous_snd)).subtype_mk _).prodMk
      continuous_fst
  have hc := (continuous_mix (X := X) (δ := δ)).comp hG
  refine hc.congr fun p => ?_
  simp only [Function.comp_apply, G]

/-- The linear homotopy `(s, z) ↦ (1 − s) f(z) + s g(z)` from `f` to `g`, for continuous maps into
`VR^m(X; δ)` whose values have supports of common diameter at most `δ`. -/
def linearHomotopy {Z : Type*} [TopologicalSpace Z] (f g : C(Z, MetricThickening X δ))
    (h : ∀ z, Compatible (f z) (g z)) : ContinuousMap.Homotopy f g where
  toFun p := mix p.1 (f p.2) (g p.2) (h p.2)
  continuous_toFun := continuous_mix_of_continuous f.continuous g.continuous h
  map_zero_left _ := mix_zero _ _ _
  map_one_left _ := mix_one _ _ _

/-- A law is compatible with the Dirac mass at a point of its support. -/
theorem compatible_dirac (hδ : 0 ≤ δ) {μ : MetricThickening X δ} {x : X}
    (hx : x ∈ μ.weights.support) : Compatible μ (dirac hδ x) := by
  classical
  have hsub : ((μ.weights.support : Set X) ∪ ↑(dirac hδ x).weights.support) =
      ↑μ.weights.support := by
    rw [weights_dirac, Finsupp.support_single _ one_ne_zero, Finset.coe_singleton,
      Set.union_eq_left, Set.singleton_subset_iff]
    exact hx
  intro a ha b hb
  rw [hsub] at ha hb
  exact μ.dist_le a ha b hb

/-- The segment `s ↦ (1 − s)μ + sν` between two compatible laws, as a path. -/
def mixPath (μ ν : MetricThickening X δ) (h : Compatible μ ν) : Path μ ν where
  toFun s := mix s μ ν h
  continuous_toFun := by
    let G : I → {q : MetricThickening X δ × MetricThickening X δ // Compatible q.1 q.2} × I :=
      fun s => (⟨(μ, ν), h⟩, s)
    have hG : Continuous G := continuous_const.prodMk continuous_id
    refine ((continuous_mix (X := X) (δ := δ)).comp hG).congr fun s => ?_
    simp only [Function.comp_apply, G]
  source' := mix_zero _ _ _
  target' := mix_one _ _ _

/-- `VR^m(X; δ)` is path-connected when `X` is path-connected and `δ ≥ 0`. -/
theorem pathConnectedSpace [PathConnectedSpace X] (hδ : 0 ≤ δ) :
    PathConnectedSpace (MetricThickening X δ) where
  nonempty := ⟨dirac hδ (Classical.arbitrary X)⟩
  joined μ ν := by
    obtain ⟨x, hx⟩ := μ.support_nonempty
    obtain ⟨y, hy⟩ := ν.support_nonempty
    have hμ : Joined μ (dirac hδ x) := ⟨mixPath _ _ (compatible_dirac hδ hx)⟩
    have hν : Joined ν (dirac hδ y) := ⟨mixPath _ _ (compatible_dirac hδ hy)⟩
    exact Joined.trans hμ
      (Joined.trans ((PathConnectedSpace.joined x y).map (isometry_dirac hδ).continuous)
        (Joined.symm hν))

end TopComb.MetricThickening
