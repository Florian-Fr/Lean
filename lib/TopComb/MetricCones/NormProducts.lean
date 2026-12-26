module

public import TopComb.LengthSpaces.Geodesics
public import TopComb.LengthStructures.InducedLength
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Topology.MetricSpace.ProperSpace.Real
import TopComb.MetricCones.Lengths

/-!
# Products with respect to a norm of the plane

Let `N` be a norm on `ℝ²` that is monotone on the quadrant of the nonnegative vectors, in each
variable (`MonotoneNorm`). The product `NormProd N X Y` of two metric spaces is the set `X × Y` with
the distance `N (d(x, x'), d(y, y'))` (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Remark 3.6.3).

* `NormProd.isLengthSpace`, `NormProd.isGeodesicSpace`: **products of length spaces are length
  spaces, and products of geodesic spaces are geodesic spaces**, for every monotone norm.
* `NormProd.dist_mk_mk_left`, `NormProd.isometry_mk_left`: the fibres are isometric to the factors
  if `N (1, 0) = 1` and `N (0, 1) = 1`, and in general up to a constant factor.
* `NormProd.isometryEquiv`: products of isometries are isometries.
* `NormProd.homeomorph`: the topology is the product topology.
* `MonotoneNorm.sum`, `MonotoneNorm.euclidean`: the sum and the Euclidean norm.
* `isMonotone_of_triangle`: monotony is necessary. If the formula satisfies the triangle inequality
  for the product of two Euclidean planes, then `N` is monotone. `exists_not_triangle`: a norm for
  which the triangle inequality fails.
-/

@[expose] public section

open Set Filter TauCeti TopComb.LengthSpaces TopComb.LengthStructures
open scoped ENNReal NNReal Topology

noncomputable section

namespace TopComb.MetricCones

/-! ### Monotone norms -/

/-- A **norm on `ℝ²` that is monotone** on the quadrant of the nonnegative vectors, in each
variable. -/
structure MonotoneNorm extends Seminorm ℝ (ℝ × ℝ) where
  /-- Only the vector `0` has the norm `0`. -/
  eq_zero : ∀ v, toFun v = 0 → v = 0
  /-- The norm is monotone in the first variable. -/
  mono_left : ∀ a a' b, 0 ≤ a → a ≤ a' → 0 ≤ b → toFun (a, b) ≤ toFun (a', b)
  /-- The norm is monotone in the second variable. -/
  mono_right : ∀ a b b', 0 ≤ a → 0 ≤ b → b ≤ b' → toFun (a, b) ≤ toFun (a, b')

namespace MonotoneNorm

variable (N : MonotoneNorm) {a a' b b' : ℝ}

/-- The norm of the vector `(a, b)`. -/
def nrm (a b : ℝ) : ℝ := N.toSeminorm (a, b)

theorem nrm_nonneg (a b : ℝ) : 0 ≤ N.nrm a b := apply_nonneg _ _

@[simp] theorem nrm_zero_zero : N.nrm 0 0 = 0 := map_zero N.toSeminorm

theorem nrm_mono (ha : 0 ≤ a) (haa' : a ≤ a') (hb : 0 ≤ b) (hbb' : b ≤ b') :
    N.nrm a b ≤ N.nrm a' b' :=
  (N.mono_left a a' b ha haa' hb).trans (N.mono_right a' b b' (ha.trans haa') hb hbb')

theorem nrm_add_le (a b a' b' : ℝ) : N.nrm (a + a') (b + b') ≤ N.nrm a b + N.nrm a' b' :=
  map_add_le_add N.toSeminorm (a, b) (a', b')

theorem nrm_mul {t : ℝ} (ht : 0 ≤ t) (a b : ℝ) : N.nrm (t * a) (t * b) = t * N.nrm a b := by
  have := map_smul_eq_mul N.toSeminorm t (a, b)
  rwa [Real.norm_of_nonneg ht] at this

theorem nrm_right_zero (ha : 0 ≤ a) : N.nrm a 0 = a * N.nrm 1 0 := by
  rw [← N.nrm_mul ha, mul_one, mul_zero]

theorem nrm_left_zero (hb : 0 ≤ b) : N.nrm 0 b = b * N.nrm 0 1 := by
  rw [← N.nrm_mul hb, mul_one, mul_zero]

theorem nrm_one_zero_pos : 0 < N.nrm 1 0 :=
  (N.nrm_nonneg _ _).lt_of_ne fun h => by simpa using N.eq_zero (1, 0) h.symm

theorem nrm_zero_one_pos : 0 < N.nrm 0 1 :=
  (N.nrm_nonneg _ _).lt_of_ne fun h => by simpa using N.eq_zero (0, 1) h.symm

theorem mul_le_nrm_left (ha : 0 ≤ a) (hb : 0 ≤ b) : a * N.nrm 1 0 ≤ N.nrm a b := by
  rw [← N.nrm_right_zero ha]; exact N.nrm_mono ha le_rfl le_rfl hb

theorem mul_le_nrm_right (ha : 0 ≤ a) (hb : 0 ≤ b) : b * N.nrm 0 1 ≤ N.nrm a b := by
  rw [← N.nrm_left_zero hb]; exact N.nrm_mono le_rfl ha hb le_rfl

theorem nrm_le (ha : 0 ≤ a) (hb : 0 ≤ b) : N.nrm a b ≤ a * N.nrm 1 0 + b * N.nrm 0 1 := by
  rw [← N.nrm_right_zero ha, ← N.nrm_left_zero hb]
  simpa using N.nrm_add_le a 0 0 b

theorem continuous_nrm : Continuous fun p : ℝ × ℝ => N.nrm p.1 p.2 := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
    (g := fun q : ℝ × ℝ => |q.1 - p.1| * N.nrm 1 0 + |q.2 - p.2| * N.nrm 0 1) (fun q => ?_) ?_)
  · have h1 : N.toSeminorm (q - p) ≤ |q.1 - p.1| * N.nrm 1 0 + |q.2 - p.2| * N.nrm 0 1 := by
      have h2 : q - p = (q.1 - p.1) • (1, 0) + (q.2 - p.2) • ((0, 1) : ℝ × ℝ) := by
        ext <;> simp
      rw [h2]
      refine (map_add_le_add _ _ _).trans_eq ?_
      rw [map_smul_eq_mul, map_smul_eq_mul]
      rfl
    exact (abs_sub_map_le_sub N.toSeminorm q p).trans h1
  · have : Continuous fun q : ℝ × ℝ => |q.1 - p.1| * N.nrm 1 0 + |q.2 - p.2| * N.nrm 0 1 := by
      fun_prop
    simpa using this.tendsto p

/-- The norm `|a| + |b|`. -/
def sum : MonotoneNorm where
  toSeminorm := .of (fun p => |p.1| + |p.2|)
    (fun p q => by
      have h1 := abs_add_le p.1 q.1
      have h2 := abs_add_le p.2 q.2
      simp only [Prod.fst_add, Prod.snd_add]; linarith)
    (fun c p => by simp [abs_mul, mul_add])
  eq_zero v h := by
    have h' : |v.1| + |v.2| = 0 := h
    have h1 := abs_nonneg v.1
    have h2 := abs_nonneg v.2
    exact Prod.ext (abs_eq_zero.1 (by linarith)) (abs_eq_zero.1 (by linarith))
  mono_left a a' b ha haa' _ := by
    change |a| + |b| ≤ |a'| + |b|
    rw [abs_of_nonneg ha, abs_of_nonneg (ha.trans haa')]; linarith
  mono_right a b b' _ hb hbb' := by
    change |a| + |b| ≤ |a| + |b'|
    rw [abs_of_nonneg hb, abs_of_nonneg (hb.trans hbb')]; linarith

theorem sum_nrm (ha : 0 ≤ a) (hb : 0 ≤ b) : sum.nrm a b = a + b := by
  change |a| + |b| = a + b
  rw [abs_of_nonneg ha, abs_of_nonneg hb]

/-- The Euclidean norm. -/
def euclidean : MonotoneNorm where
  toSeminorm := .of (fun p => ‖(⟨p.1, p.2⟩ : ℂ)‖)
    (fun p q => (norm_add_le (⟨p.1, p.2⟩ : ℂ) ⟨q.1, q.2⟩))
    (fun c p => by
      rw [← norm_smul]
      congr 1
      apply Complex.ext <;> simp)
  eq_zero v h := by
    have h1 : (⟨v.1, v.2⟩ : ℂ) = 0 := norm_eq_zero.1 h
    exact Prod.ext (congrArg Complex.re h1) (congrArg Complex.im h1)
  mono_left a a' b ha haa' _ := by
    have := ha.trans haa'
    change ‖(⟨a, b⟩ : ℂ)‖ ≤ ‖(⟨a', b⟩ : ℂ)‖
    rw [Complex.norm_def, Complex.norm_def, Complex.normSq_mk, Complex.normSq_mk]
    gcongr
  mono_right a b b' _ hb hbb' := by
    have := hb.trans hbb'
    change ‖(⟨a, b⟩ : ℂ)‖ ≤ ‖(⟨a, b'⟩ : ℂ)‖
    rw [Complex.norm_def, Complex.norm_def, Complex.normSq_mk, Complex.normSq_mk]
    gcongr

theorem euclidean_nrm (a b : ℝ) : euclidean.nrm a b = √(a ^ 2 + b ^ 2) := by
  change ‖(⟨a, b⟩ : ℂ)‖ = _
  rw [Complex.norm_def, Complex.normSq_mk, sq, sq]

end MonotoneNorm

/-! ### The product -/

/-- The product of `X` and `Y` with the distance `N (d(x, x'), d(y, y'))`. -/
@[nolint unusedArguments]
def NormProd (_N : MonotoneNorm) (X Y : Type*) : Type _ := X × Y

namespace NormProd

variable {N : MonotoneNorm} {X Y : Type*}

/-- The point of the product with the given components. -/
def mk (N : MonotoneNorm) (x : X) (y : Y) : NormProd N X Y := (x, y)

/-- The first component. -/
def fst (p : NormProd N X Y) : X := Prod.fst p

/-- The second component. -/
def snd (p : NormProd N X Y) : Y := Prod.snd p

@[simp] theorem fst_mk (x : X) (y : Y) : (mk N x y).fst = x := rfl

@[simp] theorem snd_mk (x : X) (y : Y) : (mk N x y).snd = y := rfl

@[simp] theorem mk_fst_snd (p : NormProd N X Y) : mk N p.fst p.snd = p := rfl

instance [Nonempty X] [Nonempty Y] : Nonempty (NormProd N X Y) :=
  ⟨mk N (Classical.arbitrary X) (Classical.arbitrary Y)⟩

section Pseudo

variable [PseudoMetricSpace X] [PseudoMetricSpace Y]

instance : PseudoMetricSpace (NormProd N X Y) where
  dist p q := N.nrm (dist p.fst q.fst) (dist p.snd q.snd)
  dist_self p := by simp
  dist_comm p q := by rw [dist_comm p.fst, dist_comm p.snd]
  dist_triangle p q r :=
    (N.nrm_mono dist_nonneg (dist_triangle _ q.fst _) dist_nonneg (dist_triangle _ q.snd _)).trans
      (N.nrm_add_le _ _ _ _)

/-- **The product metric** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001,
Remark 3.6.3). -/
theorem dist_def (p q : NormProd N X Y) :
    dist p q = N.nrm (dist p.fst q.fst) (dist p.snd q.snd) := rfl

@[simp] theorem dist_mk_mk (x x' : X) (y y' : Y) :
    dist (mk N x y) (mk N x' y') = N.nrm (dist x x') (dist y y') := rfl

/-- The product with the norm `|a| + |b|` has the sum of the distances as metric. -/
theorem dist_sum (p q : NormProd .sum X Y) :
    dist p q = dist p.fst q.fst + dist p.snd q.snd := by
  rw [dist_def, MonotoneNorm.sum_nrm dist_nonneg dist_nonneg]

theorem dist_euclidean (p q : NormProd .euclidean X Y) :
    dist p q = √(dist p.fst q.fst ^ 2 + dist p.snd q.snd ^ 2) := by
  rw [dist_def, MonotoneNorm.euclidean_nrm]

theorem dist_mk_mk_left (x x' : X) (y : Y) :
    dist (mk N x y) (mk N x' y) = dist x x' * N.nrm 1 0 := by
  rw [dist_mk_mk, dist_self, N.nrm_right_zero dist_nonneg]

theorem dist_mk_mk_right (x : X) (y y' : Y) :
    dist (mk N x y) (mk N x y') = dist y y' * N.nrm 0 1 := by
  rw [dist_mk_mk, dist_self, N.nrm_left_zero dist_nonneg]

/-- The horizontal fibres are isometric to `X` if the norm of `(1, 0)` is `1`. -/
theorem isometry_mk_left (h : N.nrm 1 0 = 1) (y : Y) : Isometry fun x : X => mk N x y :=
  .of_dist_eq fun x x' => by rw [dist_mk_mk_left, h, mul_one]

/-- The vertical fibres are isometric to `Y` if the norm of `(0, 1)` is `1`. -/
theorem isometry_mk_right (h : N.nrm 0 1 = 1) (x : X) : Isometry fun y : Y => mk N x y :=
  .of_dist_eq fun y y' => by rw [dist_mk_mk_right, h, mul_one]

theorem continuous_fst : Continuous (fst : NormProd N X Y → X) := by
  refine (LipschitzWith.of_dist_le_mul (K := (N.nrm 1 0)⁻¹.toNNReal) fun p q => ?_).continuous
  rw [Real.coe_toNNReal _ (inv_nonneg.2 (N.nrm_nonneg _ _)), ← div_eq_inv_mul,
    le_div_iff₀ N.nrm_one_zero_pos]
  exact N.mul_le_nrm_left dist_nonneg dist_nonneg

theorem continuous_snd : Continuous (snd : NormProd N X Y → Y) := by
  refine (LipschitzWith.of_dist_le_mul (K := (N.nrm 0 1)⁻¹.toNNReal) fun p q => ?_).continuous
  rw [Real.coe_toNNReal _ (inv_nonneg.2 (N.nrm_nonneg _ _)), ← div_eq_inv_mul,
    le_div_iff₀ N.nrm_zero_one_pos]
  exact N.mul_le_nrm_right dist_nonneg dist_nonneg

theorem continuous_mk : Continuous fun p : X × Y => mk N p.1 p.2 := by
  refine continuous_iff_continuousAt.2 fun p => tendsto_iff_dist_tendsto_zero.2 ?_
  have h : Continuous fun q : X × Y => N.nrm (dist q.1 p.1) (dist q.2 p.2) :=
    N.continuous_nrm.comp ((Continuous.dist _root_.continuous_fst continuous_const).prodMk
      (Continuous.dist _root_.continuous_snd continuous_const))
  simpa using h.tendsto p

variable (N X Y) in
/-- The topology of the product metric is the product topology. -/
def homeomorph : NormProd N X Y ≃ₜ X × Y where
  toEquiv := Equiv.refl _
  continuous_toFun := continuous_fst.prodMk continuous_snd
  continuous_invFun := continuous_mk

/-- **Products of isometries are isometries** of the products. -/
def isometryEquiv {X' Y' : Type*} [PseudoMetricSpace X'] [PseudoMetricSpace Y'] (N : MonotoneNorm)
    (e : X ≃ᵢ X') (e' : Y ≃ᵢ Y') : NormProd N X Y ≃ᵢ NormProd N X' Y' where
  toEquiv := e.toEquiv.prodCongr e'.toEquiv
  isometry_toFun := .of_dist_eq fun p q => by
    change N.nrm (dist (e p.fst) (e q.fst)) (dist (e' p.snd) (e' q.snd)) = _
    rw [e.dist_eq, e'.dist_eq, dist_def]

@[simp] theorem isometryEquiv_mk {X' Y' : Type*} [PseudoMetricSpace X'] [PseudoMetricSpace Y']
    (e : X ≃ᵢ X') (e' : Y ≃ᵢ Y') (x : X) (y : Y) :
    isometryEquiv N e e' (mk N x y) = mk N (e x) (e' y) := rfl

/-- The product of two geodesic segments is a geodesic segment. -/
theorem _root_.TauCeti.IsGeodesicSegment.normProd {γ : ℝ → X} {σ : ℝ → Y} {x x' : X} {y y' : Y}
    (hγ : IsGeodesicSegment γ x x') (hσ : IsGeodesicSegment σ y y') :
    IsGeodesicSegment (fun t => mk N (γ t) (σ t)) (mk N x y) (mk N x' y') := by
  refine ⟨by rw [hγ.source, hσ.source], by rw [hγ.target, hσ.target], fun s hs t ht => ?_⟩
  rw [dist_mk_mk, dist_mk_mk, hγ.dist_eq s hs t ht, hσ.dist_eq s hs t ht, N.nrm_mul (abs_nonneg _)]

/-- **Products of geodesic spaces are geodesic spaces** (D. Burago, Y. Burago, S. Ivanov, *A Course
in Metric Geometry*, 2001, Proposition 3.6.1 and Remark 3.6.3). -/
instance isGeodesicSpace [IsGeodesicSpace X] [IsGeodesicSpace Y] :
    IsGeodesicSpace (NormProd N X Y) := ⟨fun p q => by
  obtain ⟨γ, hγ⟩ := IsGeodesicSpace.exists_isGeodesicSegment p.fst q.fst
  obtain ⟨σ, hσ⟩ := IsGeodesicSpace.exists_isGeodesicSegment p.snd q.snd
  exact ⟨_, hγ.normProd hσ⟩⟩

end Pseudo

instance [MetricSpace X] [MetricSpace Y] : MetricSpace (NormProd N X Y) where
  eq_of_dist_eq_zero {p q} h := by
    have h1 := Prod.ext_iff.1 (N.eq_zero (dist p.fst q.fst, dist p.snd q.snd) h)
    exact Prod.ext (dist_eq_zero.1 h1.1) (dist_eq_zero.1 h1.2)

/-- **Products of length spaces are length spaces** (D. Burago, Y. Burago, S. Ivanov, *A Course in
Metric Geometry*, 2001, Proposition 3.6.1 and Remark 3.6.3). -/
instance isLengthSpace [MetricSpace X] [MetricSpace Y] [IsLengthSpace X] [IsLengthSpace Y] :
    IsLengthSpace (NormProd N X Y) := by
  refine IsLengthSpace.of_exists_eVariationOn_lt fun p q c hc => ?_
  rw [edist_dist, dist_def] at hc
  -- slightly larger distances in the factors
  obtain ⟨ε, hε, hεc⟩ : ∃ ε > 0,
      ENNReal.ofReal (N.nrm (dist p.fst q.fst + ε) (dist p.snd q.snd + ε)) < c := by
    have h1 : Continuous fun ε : ℝ =>
        ENNReal.ofReal (N.nrm (dist p.fst q.fst + ε) (dist p.snd q.snd + ε)) :=
      ENNReal.continuous_ofReal.comp (N.continuous_nrm.comp
        ((continuous_const.add continuous_id).prodMk (continuous_const.add continuous_id)))
    have h2 := h1.tendsto 0
    simp only [add_zero] at h2
    exact (((h2.eventually_lt_const hc).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists.imp fun _ h => h.symm
  set a := dist p.fst q.fst + ε with ha
  set b := dist p.snd q.snd + ε with hb
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  obtain ⟨γ, hγ, hγl⟩ := IsLengthSpace.exists_eVariationOn_lt (x := p.fst) (y := q.fst)
    (c := ENNReal.ofReal a) (by
      rw [edist_dist]; exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg).2 (by linarith))
  obtain ⟨σ, hσ, hσl⟩ := IsLengthSpace.exists_eVariationOn_lt (x := p.snd) (y := q.snd)
    (c := ENNReal.ofReal b) (by
      rw [edist_dist]; exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg).2 (by linarith))
  obtain ⟨g, g0, g1, hg⟩ := exists_edist_le_abs_sub hγ ha0 hγl.le
  obtain ⟨h, h0, h1, hh⟩ := exists_edist_le_abs_sub hσ hb0 hσl.le
  let Γ : ℝ → NormProd N X Y := fun t => mk N (g (t * a)) (h (t * b))
  have hmem {t d : ℝ} (hd : 0 ≤ d) (ht : t ∈ Icc (0 : ℝ) 1) : t * d ∈ Icc 0 d :=
    ⟨mul_nonneg ht.1 hd, mul_le_of_le_one_left hd ht.2⟩
  have hΓ : LipschitzOnWith (N.nrm a b).toNNReal Γ (Icc 0 1) := by
    refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
    have e {d : ℝ} (hd : 0 ≤ d) : |s * d - t * d| = |s - t| * d := by
      rw [← sub_mul, abs_mul, abs_of_nonneg hd]
    have h2 : dist (g (s * a)) (g (t * a)) ≤ |s - t| * a := by
      have := hg _ (hmem ha0 hs) _ (hmem ha0 ht)
      rwa [edist_dist, ENNReal.ofReal_le_ofReal_iff (abs_nonneg _), e ha0] at this
    have h3 : dist (h (s * b)) (h (t * b)) ≤ |s - t| * b := by
      have := hh _ (hmem hb0 hs) _ (hmem hb0 ht)
      rwa [edist_dist, ENNReal.ofReal_le_ofReal_iff (abs_nonneg _), e hb0] at this
    rw [Real.coe_toNNReal _ (N.nrm_nonneg _ _), Real.dist_eq, mul_comm, ← N.nrm_mul (abs_nonneg _)]
    exact N.nrm_mono dist_nonneg h2 dist_nonneg h3
  refine ⟨Γ, ⟨hΓ.continuousOn, ?_, ?_⟩, lt_of_le_of_lt ?_ hεc⟩
  · simp only [Γ, zero_mul, g0, h0, mk_fst_snd]
  · simp only [Γ, one_mul, g1, h1, mk_fst_snd]
  · have h2 := hΓ.comp_eVariationOn_le (g := fun t : ℝ => t) (s := Icc 0 1) fun t ht => ht
    refine h2.trans ?_
    have h3 : eVariationOn (fun t : ℝ => t) (Icc 0 1) ≤ 1 := by
      have h4 := (monotone_id.monotoneOn (Icc (0 : ℝ) 1)).eVariationOn_eq
        (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
      rw [inter_self, id, id, sub_zero, ENNReal.ofReal_one] at h4
      exact h4.le
    calc ((N.nrm a b).toNNReal : ℝ≥0∞) * _ ≤ (N.nrm a b).toNNReal * 1 := by gcongr
      _ = ENNReal.ofReal (N.nrm a b) := by rw [mul_one]; rfl

end NormProd

/-! ### Monotony is necessary -/

/-- **Necessity of monotony.** Let `N` be a seminorm on `ℝ²` such that `N (d(x, x'), d(y, y'))`
satisfies the triangle inequality on the product of two Euclidean planes. Then `N` is monotone on
the quadrant of the nonnegative vectors, in each variable. -/
theorem isMonotone_of_triangle (N : Seminorm ℝ (ℝ × ℝ))
    (h : ∀ x x' x'' y y' y'' : ℂ, N (dist x x'', dist y y'') ≤
      N (dist x x', dist y y') + N (dist x' x'', dist y' y'')) {a a' b b' : ℝ} (ha : 0 ≤ a)
    (haa' : a ≤ a') (hb : 0 ≤ b) (hbb' : b ≤ b') : N (a, b) ≤ N (a', b') := by
  -- an isosceles triangle with the base `a` and the sides `a' / 2`
  have key {a a' : ℝ} (ha : 0 ≤ a) (haa' : a ≤ a') : ∃ x x' x'' : ℂ,
      dist x x'' = a ∧ dist x x' = a' / 2 ∧ dist x' x'' = a' / 2 := by
    have ha' := ha.trans haa'
    have h0 : 0 ≤ (a' / 2) ^ 2 - (a / 2) ^ 2 := by nlinarith
    refine ⟨0, ⟨a / 2, √((a' / 2) ^ 2 - (a / 2) ^ 2)⟩, a, ?_, ?_, ?_⟩
    · rw [dist_zero_left, Complex.norm_real, Real.norm_of_nonneg ha]
    · rw [dist_zero_left, Complex.norm_def, Complex.normSq_mk, Real.mul_self_sqrt h0]
      rw [show a / 2 * (a / 2) + ((a' / 2) ^ 2 - (a / 2) ^ 2) = (a' / 2) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
    · rw [dist_eq_norm, Complex.norm_def, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
      rw [Real.mul_self_sqrt h0, show (a / 2 - a) * (a / 2 - a) + ((a' / 2) ^ 2 - (a / 2) ^ 2) =
        (a' / 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  obtain ⟨x, x', x'', h1, h2, h3⟩ := key ha haa'
  obtain ⟨y, y', y'', h4, h5, h6⟩ := key hb hbb'
  have h7 := h x x' x'' y y' y''
  rw [h1, h2, h3, h4, h5, h6] at h7
  have h8 : N ((2 : ℝ) • (a' / 2, b' / 2)) = 2 * N (a' / 2, b' / 2) := by
    rw [map_smul_eq_mul, Real.norm_two]
  have h9 : (2 : ℝ) • (a' / 2, b' / 2) = (a', b') := by ext <;> simp <;> ring
  rw [h9] at h8
  linarith

/-- For the norm `|a - b| + |a + b| / 4`, which is not monotone on the quadrant of the nonnegative
vectors, the triangle inequality of the product metric fails already on `ℝ × ℝ`. -/
theorem exists_not_triangle : ∃ N : Seminorm ℝ (ℝ × ℝ), (∀ v, N v = 0 → v = 0) ∧
    ∃ x x' x'' y y' y'' : ℝ,
      N (dist x x', dist y y') + N (dist x' x'', dist y' y'') < N (dist x x'', dist y y'') := by
  refine ⟨.of (fun p => |p.1 - p.2| + |p.1 + p.2| / 4) (fun p q => ?_) (fun c p => ?_),
    fun v hv => ?_, 0, 1, 2, 0, 1, 0, ?_⟩
  · have h1 := abs_add_le (p.1 - p.2) (q.1 - q.2)
    have h2 := abs_add_le (p.1 + p.2) (q.1 + q.2)
    simp only [Prod.fst_add, Prod.snd_add]
    rw [show p.1 + q.1 - (p.2 + q.2) = p.1 - p.2 + (q.1 - q.2) by ring,
      show p.1 + q.1 + (p.2 + q.2) = p.1 + p.2 + (q.1 + q.2) by ring]
    linarith
  · simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Real.norm_eq_abs]
    rw [← mul_sub, ← mul_add, abs_mul, abs_mul]
    ring
  · have hv' : |v.1 - v.2| + |v.1 + v.2| / 4 = 0 := hv
    have h1 := abs_nonneg (v.1 - v.2)
    have h2 := abs_nonneg (v.1 + v.2)
    have h3 : v.1 - v.2 = 0 := abs_eq_zero.1 (by linarith)
    have h4 : v.1 + v.2 = 0 := abs_eq_zero.1 (by linarith)
    exact Prod.ext (by simp only [Prod.fst_zero]; linarith) (by simp only [Prod.snd_zero]; linarith)
  · change |dist (0 : ℝ) 1 - dist (0 : ℝ) 1| + |dist (0 : ℝ) 1 + dist (0 : ℝ) 1| / 4 +
      (|dist (1 : ℝ) 2 - dist (1 : ℝ) 0| + |dist (1 : ℝ) 2 + dist (1 : ℝ) 0| / 4) <
      |dist (0 : ℝ) 2 - dist (0 : ℝ) 0| + |dist (0 : ℝ) 2 + dist (0 : ℝ) 0| / 4
    norm_num [Real.dist_eq]

end TopComb.MetricCones
