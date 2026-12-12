module

public import ProjectiveCodes.Covering
public import ProjectiveCodes.HamSandwich
public import TopComb.Index.Sphere
public import Mathlib.MeasureTheory.Integral.Indicator

@[expose] public section

/-!
# The classical theorems: Borsuk–Ulam, Ham Sandwich, Lyusternik–Shnirel'man–Borsuk

Theorem 5 (Borsuk–Ulam), Theorems 9 and 11 (Ham Sandwich in `ℝ^d` and on `S^d`), and
Theorems 13 and 14 (Lyusternik–Shnirel'man–Borsuk) of arXiv:2106.14677, the classical results
that Theorems 1, 10, 12 and 15 generalize. The Borsuk–Ulam theorem is the library's
`TopComb.sphere_obstruction`; in the language of Section 4 it says `c_d(S^d) = 0`
(`caraNum_self`), and Theorem 14 is then Theorem 15 at `n = d`.

Both Ham Sandwich theorems come from `exists_bisecting`: for finite measures `μ_1, …, μ_d` on a
space `X` and a continuous map `φ : X → ℝ^{d+1}` such that every set `{x | ⟪φ x, a⟫ = 0}` is
null, the map `a ↦ (μ_i{⟪φ x, a⟫ ≥ 0} − μ_i{⟪φ x, a⟫ ≤ 0})_i` on `S^d` is odd and continuous
(dominated convergence), so it has a zero. Theorem 11 takes `φ` the inclusion of `S^d`,
Theorem 9 takes `φ x = (x, 1)`, so that linear half-spaces of `ℝ^{d+1}` cut out affine half-spaces
of `ℝ^d`.
-/

noncomputable section

open scoped BigOperators InnerProductSpace ENNReal Topology
open TopComb TopComb.Rips TopComb.OddMaps MeasureTheory Set Filter

namespace ProjectiveCodes

/-! ### Borsuk–Ulam -/

/-- Theorem 5 of arXiv:2106.14677 (Borsuk–Ulam): every continuous odd map `S^d → ℝ^d` has a
zero. -/
theorem theorem_5 {d : ℕ} (f : C(S d, Fin d → ℝ)) (hf : ∀ x, f (-x) = -f x) :
    ∃ x, f x = 0 := by
  have hc : CoindexGE (Examples.antipode d) d := ⟨ContinuousMap.id _, fun _ => rfl⟩
  obtain ⟨x, hx⟩ := hc.exists_eq f.continuous
  refine ⟨x, ?_⟩
  have h : f x = -f x := hx.trans (hf x)
  have h2 : (2 : ℝ) • f x = 0 := by rw [two_smul]; nth_rewrite 1 [h]; exact neg_add_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Theorem 5 of arXiv:2106.14677, second form: there is no continuous odd map
`S^{d+1} → S^d`. -/
theorem theorem_5_sphere {d : ℕ} (g : C(S (d + 1), S d)) : ¬ ∀ x, g (-x) = -g x := by
  intro hg
  have hi : IndexLE (Examples.antipode (d + 1)) d :=
    ⟨(ContinuousMap.mk Subtype.val continuous_subtype_val).comp g, fun x => by simp,
      fun x => by simp [Examples.antipode, hg]⟩
  have := sphere_obstruction hi
  omega

/-- Points of the sphere at angle `0` coincide. -/
theorem eq_of_θ_le_zero {d : ℕ} {a b : S d} (h : θ a b ≤ 0) : a = b := by
  have h0 : θ a b = 0 := le_antisymm h (InnerProductGeometry.angle_nonneg _ _)
  obtain ⟨_, r, hr, hb⟩ := InnerProductGeometry.angle_eq_zero_iff.mp h0
  have hn : ‖b.val‖ = r * ‖a.val‖ := by rw [hb, norm_smul, Real.norm_of_nonneg hr.le]
  rw [unit, unit, mul_one] at hn
  apply Subtype.ext
  rw [hb, ← hn, one_smul]

/-- The Borsuk–Ulam theorem phrased as `c_d(S^d) = 0`, as in Section 4 of arXiv:2106.14677. -/
theorem caraNum_self (d : ℕ) : caraNum d d = 0 := by
  refine le_antisymm (csInf_le ⟨0, fun _ h => h.1⟩ ⟨le_rfl, fun f hf => ?_⟩) (caraNum_nonneg d d)
  obtain ⟨x, hx⟩ := theorem_5 f hf
  refine ⟨{x}, ?_, ?_⟩
  · rintro a rfl b rfl
    simp
  · rw [image_singleton, ← hx]
    exact subset_convexHull ℝ _ (mem_singleton _)

/-! ### Lyusternik–Shnirel'man–Borsuk -/

/-- Theorem 14 of arXiv:2106.14677 (Lyusternik–Shnirel'man–Borsuk, in the form of Aigner–Ziegler):
if `d + 1` sets cover `S^d` and the first `d` of them are each open or closed, one of them contains
a pair of antipodal points. It is Theorem 15 at `n = d`, since `c_d(S^d) = 0`. -/
theorem theorem_14 {d : ℕ} (A : Fin (d + 1) → Set (S d)) (hcov : ∀ x, ∃ i, x ∈ A i)
    (hoc : ∀ i : Fin d, IsOpen (A i.castSucc) ∨ IsClosed (A i.castSucc)) :
    ∃ i x, x ∈ A i ∧ -x ∈ A i := by
  refine antipodal_pair_of_small_cover A hoc fun X hX => ?_
  rw [caraNum_self] at hX
  rcases X.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact ⟨0, empty_subset _⟩
  · obtain ⟨i, hi⟩ := hcov x
    exact ⟨i, fun y hy => (eq_of_θ_le_zero (hX x hx y hy)) ▸ hi⟩

/-- Theorem 13 of arXiv:2106.14677 (Lyusternik–Shnirel'man–Borsuk): if `d + 1` closed sets cover
`S^d`, one of them contains a pair of antipodal points. -/
theorem theorem_13 {d : ℕ} (A : Fin (d + 1) → Set (S d)) (hc : ∀ i, IsClosed (A i))
    (hcov : ∀ x, ∃ i, x ∈ A i) : ∃ i x, x ∈ A i ∧ -x ∈ A i :=
  theorem_14 A hcov fun _ => Or.inr (hc _)

/-! ### Ham Sandwich -/

section HamSandwich

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- The measure of the closed half-space `{x | ⟪φ x, a⟫ ≥ 0}` depends continuously on `a`, when
every set `{x | ⟪φ x, a⟫ = 0}` is null: the indicators converge off that null set. -/
theorem continuous_measure_halfspace {d : ℕ} {φ : X → E d} (hφ : Continuous φ) (μ : Measure X)
    [IsFiniteMeasure μ] (hnull : ∀ a : S d, μ {x | ⟪φ x, a.val⟫_ℝ = 0} = 0) :
    Continuous fun a : S d => (μ {x | 0 ≤ ⟪φ x, a.val⟫_ℝ}).toReal := by
  have hmeas : ∀ a : S d, MeasurableSet {x | 0 ≤ ⟪φ x, a.val⟫_ℝ} := fun a =>
    (isClosed_le continuous_const (by fun_prop)).measurableSet
  rw [continuous_iff_continuousAt]
  intro a
  refine (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ?_
  refine tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (𝓝 a) (hmeas a) hmeas ?_
  have hae : ∀ᵐ x ∂μ, ⟪φ x, a.val⟫_ℝ ≠ 0 := by
    rw [ae_iff]
    simpa using hnull a
  filter_upwards [hae] with x hx
  have hc : Continuous fun b : S d => ⟪φ x, b.val⟫_ℝ := by fun_prop
  rcases hx.lt_or_gt with hlt | hgt
  · filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hlt)] with b hb
    constructor <;> intro h <;> linarith
  · filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hgt)] with b hb
    constructor <;> intro h <;> linarith

/-- The common engine of Theorems 9 and 11 of arXiv:2106.14677: `d` finite measures on `X` and a
continuous `φ : X → ℝ^{d+1}` whose sets `{x | ⟪φ x, a⟫ = 0}` are null admit a unit vector `a` that
bisects every measure. -/
theorem exists_bisecting {d : ℕ} {φ : X → E d} (hφ : Continuous φ) (μ : Fin d → Measure X)
    [∀ i, IsFiniteMeasure (μ i)] (hnull : ∀ i (a : S d), μ i {x | ⟪φ x, a.val⟫_ℝ = 0} = 0) :
    ∃ a : S d, ∀ i, μ i {x | 0 ≤ ⟪φ x, a.val⟫_ℝ} = μ i univ / 2 := by
  let F : C(S d, Fin d → ℝ) :=
    ⟨fun a i => (μ i {x | 0 ≤ ⟪φ x, a.val⟫_ℝ}).toReal -
        (μ i {x | 0 ≤ ⟪φ x, (-a).val⟫_ℝ}).toReal,
      continuous_pi fun i =>
        (continuous_measure_halfspace hφ (μ i) (hnull i)).sub
          ((continuous_measure_halfspace hφ (μ i) (hnull i)).comp continuous_neg)⟩
  obtain ⟨a, ha⟩ := theorem_5 F fun a => by
    funext i
    simp [F]
  refine ⟨a, fun i => ?_⟩
  have hi : (μ i {x | 0 ≤ ⟪φ x, a.val⟫_ℝ}).toReal =
      (μ i {x | 0 ≤ ⟪φ x, (-a).val⟫_ℝ}).toReal := by
    have := congrFun ha i
    simp only [F, ContinuousMap.coe_mk, Pi.zero_apply] at this
    linarith
  have heq := (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hi
  have hP : MeasurableSet {x | 0 ≤ ⟪φ x, a.val⟫_ℝ} :=
    (isClosed_le continuous_const (by fun_prop)).measurableSet
  have hN : MeasurableSet {x | 0 ≤ ⟪φ x, (-a).val⟫_ℝ} :=
    (isClosed_le continuous_const (by fun_prop)).measurableSet
  have hunion : {x | 0 ≤ ⟪φ x, a.val⟫_ℝ} ∪ {x | 0 ≤ ⟪φ x, (-a).val⟫_ℝ} = univ := by
    ext x
    simp only [mem_union, mem_ofPred_eq, coe_neg_sphere, inner_neg_right, Left.nonneg_neg_iff,
      mem_univ, iff_true]
    exact le_total 0 _
  have hinter : {x | 0 ≤ ⟪φ x, a.val⟫_ℝ} ∩ {x | 0 ≤ ⟪φ x, (-a).val⟫_ℝ} =
      {x | ⟪φ x, a.val⟫_ℝ = 0} := by
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, coe_neg_sphere, inner_neg_right,
      Left.nonneg_neg_iff]
    constructor
    · rintro ⟨h₁, h₂⟩
      exact le_antisymm h₂ h₁
    · intro h
      exact ⟨h.ge, h.le⟩
  have hsum := measure_union_add_inter (μ := μ i) {x | 0 ≤ ⟪φ x, a.val⟫_ℝ} hN
  rw [hunion, hinter, hnull i a, add_zero, ← heq] at hsum
  rw [ENNReal.eq_div_iff two_ne_zero ENNReal.ofNat_ne_top, two_mul, hsum]

end HamSandwich

/-- Theorem 11 of arXiv:2106.14677 (Ham Sandwich on the sphere): `d` finite measures on `S^d`,
for each of which every linear hyperplane is null, are bisected by one linear hyperplane. -/
theorem theorem_11 {d : ℕ} (μ : Fin d → Measure (S d)) [∀ i, IsFiniteMeasure (μ i)]
    (hμ : ∀ i (a : S d), μ i (Subtype.val ⁻¹' {y : E d | ⟪y, a.val⟫_ℝ = 0}) = 0) :
    ∃ a : S d, ∀ i, μ i (posHemisphere a) = μ i univ / 2 :=
  exists_bisecting continuous_subtype_val μ hμ

/-- The point `(x, 1)` of `ℝ^{d+1}`, which turns affine half-spaces of `ℝ^d` into linear
half-spaces of `ℝ^{d+1}`. -/
def lift {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : E d :=
  WithLp.toLp 2 (Fin.snoc (fun j => x j) 1)

theorem continuous_lift {d : ℕ} : Continuous (lift (d := d)) := by
  unfold lift
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simp only [Fin.snoc_last]
    exact continuous_const
  · simp only [Fin.snoc_castSucc]
    exact (PiLp.continuous_apply 2 _ j)

/-- The first `d` coordinates of a vector of `ℝ^{d+1}`. -/
def initPart {d : ℕ} (a : E d) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j => a (Fin.castSucc j)

theorem inner_lift {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (a : E d) :
    ⟪lift x, a⟫_ℝ = ⟪x, initPart a⟫_ℝ + a (Fin.last d) := by
  simp only [lift, initPart, PiLp.inner_apply, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
    Fin.snoc_last, RCLike.inner_apply, conj_trivial, mul_one]

/-- Theorem 9 of arXiv:2106.14677 (Ham Sandwich): `d` finite measures on `ℝ^d`, for each of which
every hyperplane is null, are bisected by one hyperplane `{x | ⟪x, u⟫ = c}`. -/
theorem theorem_9 {d : ℕ} (hd : 1 ≤ d) (μ : Fin d → Measure (EuclideanSpace ℝ (Fin d)))
    [∀ i, IsFiniteMeasure (μ i)]
    (hμ : ∀ i (u : EuclideanSpace ℝ (Fin d)) (c : ℝ), u ≠ 0 → μ i {x | ⟪x, u⟫_ℝ = c} = 0) :
    ∃ (u : EuclideanSpace ℝ (Fin d)) (c : ℝ), u ≠ 0 ∧
      ∀ i, μ i {x | c ≤ ⟪x, u⟫_ℝ} = μ i univ / 2 := by
  have hnull : ∀ i (a : S d), μ i {x | ⟪lift x, a.val⟫_ℝ = 0} = 0 := by
    intro i a
    simp_rw [inner_lift]
    by_cases hu : initPart a.val = 0
    · have hlast : a.val (Fin.last d) ≠ 0 := by
        intro hl
        have : a.val = 0 := by
          ext j
          refine Fin.lastCases ?_ (fun j => ?_) j
          · simpa using hl
          · simpa [initPart] using congrArg (fun v : EuclideanSpace ℝ (Fin d) => v j) hu
        exact nz a this
      simp [hu, hlast]
    · have := hμ i (initPart a.val) (-a.val (Fin.last d)) hu
      convert this using 2
      ext x
      simp only [mem_ofPred_eq]
      constructor <;> intro h <;> linarith
  obtain ⟨a, ha⟩ := exists_bisecting continuous_lift μ hnull
  simp_rw [inner_lift] at ha
  by_cases hu : initPart a.val = 0
  · -- the half-space is empty or everything, so every measure is zero
    have hz : ∀ i, μ i univ = 0 := by
      intro i
      have h := ha i
      simp only [hu, inner_zero_right, zero_add] at h
      by_cases hl : 0 ≤ a.val (Fin.last d)
      · simp only [hl, ofPred_true] at h
        have hf : μ i univ ≠ ⊤ := measure_ne_top _ _
        rw [ENNReal.eq_div_iff two_ne_zero ENNReal.ofNat_ne_top, two_mul] at h
        exact (ENNReal.add_right_inj hf).mp (h.trans (add_zero _).symm)
      · simp only [hl, ofPred_false, measure_empty] at h
        exact (ENNReal.div_eq_zero_iff.mp h.symm).resolve_right ENNReal.ofNat_ne_top
    let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
    refine ⟨e, 0, ?_, fun i => ?_⟩
    · intro he
      simpa [e] using congrArg (fun v : EuclideanSpace ℝ (Fin d) => v ⟨0, hd⟩) he
    · rw [hz i, ENNReal.zero_div]
      exact measure_mono_null (subset_univ _) (hz i)
  · refine ⟨initPart a.val, -a.val (Fin.last d), hu, fun i => ?_⟩
    rw [← ha i]
    congr 1
    ext x
    simp only [mem_ofPred_eq]
    constructor <;> intro h <;> linarith

end ProjectiveCodes
