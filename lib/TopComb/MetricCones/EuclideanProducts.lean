module

public import TopComb.MetricCones.ConvexSets
public import TopComb.MetricCones.NormProducts
public import TopComb.SplittingTheorem.Splitting
import Mathlib.Tactic.LinearCombination

/-!
# Direct products of metric spaces

The **direct product** of two metric spaces `X` and `Y` is Mathlib's `WithLp 2 (X × Y)`, with the
metric `d² = d_X² + d_Y²` (`SplittingTheorem.prod_dist_sq`).

* `isLengthSpace_withLp`: **the product of two length spaces is a length space** (D. Burago, Y.
  Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Proposition 3.6.1). For geodesic spaces
  this is `SplittingTheorem.isGeodesicSpace_prod`.
* `prodIsometryHom`: the isometry group of the product contains the product of the isometry groups.
* `isGeodesicSegment_prod_iff`, `exists_isShortestWithSpeed_prod_iff`,
  `exists_isGeodesicWithSpeed_prod_iff`: **a path with constant speed is a shortest path (a
  geodesic) if and only if both components are** (Lemma 3.6.4).
* `eVariationOn_fst_of_shortest`, `eVariationOn_snd_of_shortest`: the components of a shortest curve
  are shortest curves, for every parametrization.
* `isMetricallyConvex_prod_paths`, `exists_rectangle_equiv`: the product of two shortest paths is
  convex and isometric to a Euclidean rectangle (Proposition 3.6.11).
-/

@[expose] public section

open Set Filter TauCeti TopComb.LengthSpaces TopComb.LengthStructures TopComb.SplittingTheorem
open scoped ENNReal NNReal Topology

noncomputable section

namespace TopComb.MetricCones

variable {X Y : Type*}

/-! ### Length spaces and isometries -/

/-- The direct product is the product with respect to the Euclidean norm. -/
def normProdEquivWithLp (X Y : Type*) [PseudoMetricSpace X] [PseudoMetricSpace Y] :
    NormProd .euclidean X Y ≃ᵢ WithLp 2 (X × Y) where
  toFun p := WithLp.toLp 2 (p.fst, p.snd)
  invFun p := NormProd.mk _ p.fst p.snd
  left_inv _ := rfl
  right_inv _ := rfl
  isometry_toFun := .of_dist_eq fun p q => by
    rw [NormProd.dist_euclidean, ← Real.sqrt_sq (dist_nonneg (x := WithLp.toLp 2 (p.fst, p.snd))),
      prod_dist_sq]
    rfl

/-- **The direct product of length spaces is a length space** (D. Burago, Y. Burago, S. Ivanov, *A
Course in Metric Geometry*, 2001, Proposition 3.6.1). -/
instance isLengthSpace_withLp [MetricSpace X] [MetricSpace Y] [IsLengthSpace X] [IsLengthSpace Y] :
    IsLengthSpace (WithLp 2 (X × Y)) :=
  isLengthSpace_of_isometryEquiv (normProdEquivWithLp X Y).symm

section Isometries

variable (X Y) [PseudoEMetricSpace X] [PseudoEMetricSpace Y]

/-- **Pairs of isometries act on the direct product.** -/
def prodIsometryHom : (X ≃ᵢ X) × (Y ≃ᵢ Y) →* (WithLp 2 (X × Y) ≃ᵢ WithLp 2 (X × Y)) where
  toFun e := e.1.withLpProdCongr 2 e.2
  map_one' := rfl
  map_mul' _ _ := rfl

variable {X Y}

theorem prodIsometryHom_apply (e : (X ≃ᵢ X) × (Y ≃ᵢ Y)) (x : X) (y : Y) :
    prodIsometryHom X Y e (WithLp.toLp 2 (x, y)) = WithLp.toLp 2 (e.1 x, e.2 y) := rfl

/-- The isometry group of the direct product of nonempty spaces contains an isomorphic copy of the
product of the isometry groups. -/
theorem prodIsometryHom_injective [Nonempty X] [Nonempty Y] :
    Function.Injective (prodIsometryHom X Y) := by
  intro e e' h
  have h1 (x : X) (y : Y) : e.1 x = e'.1 x ∧ e.2 y = e'.2 y := by
    have := DFunLike.congr_fun h (WithLp.toLp 2 (x, y))
    rw [prodIsometryHom_apply, prodIsometryHom_apply] at this
    exact Prod.ext_iff.1 (WithLp.toLp_injective 2 this)
  exact Prod.ext (IsometryEquiv.ext fun x => (h1 x (Classical.arbitrary Y)).1)
    (IsometryEquiv.ext fun y => (h1 (Classical.arbitrary X) y).2)

end Isometries

/-! ### Points between two points -/

section Between

/-- Equality in the triangle inequality of the plane, for nonnegative vectors. -/
private theorem split_eq {A B a b a' b' d p q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : 0 ≤ a')
    (hb' : 0 ≤ b') (hA0 : 0 ≤ A) (hB0 : 0 ≤ B) (hp : 0 ≤ p) (hq : 0 ≤ q) (hA : A ≤ a + a')
    (hB : B ≤ b + b') (hd : d ^ 2 = A ^ 2 + B ^ 2) (hp2 : p ^ 2 = a ^ 2 + b ^ 2)
    (hq2 : q ^ 2 = a' ^ 2 + b' ^ 2) (h : p + q = d) :
    a + a' = A ∧ b + b' = B ∧ a * d = A * p ∧ b * d = B * p := by
  have h1 : a * a' + b * b' ≤ p * q := by
    refine abs_le_of_sq_le_sq' ?_ (mul_nonneg hp hq) |>.2
    rw [mul_pow, hp2, hq2]
    nlinarith [sq_nonneg (a * b' - b * a')]
  have h2 : A ^ 2 ≤ (a + a') ^ 2 := by gcongr
  have h3 : B ^ 2 ≤ (b + b') ^ 2 := by gcongr
  have h4 : (a + a') ^ 2 + (b + b') ^ 2 ≤ A ^ 2 + B ^ 2 := by
    rw [← hd, ← h]; nlinarith
  have h5 : a + a' = A := (sq_eq_sq₀ (add_nonneg ha ha') hA0).1 (by linarith)
  have h6 : b + b' = B := (sq_eq_sq₀ (add_nonneg hb hb') hB0).1 (by linarith)
  have h7 : a * a' + b * b' = p * q := by
    have : (a + a') ^ 2 + (b + b') ^ 2 = (p + q) ^ 2 := by rw [h5, h6, h, hd]
    nlinarith
  have h8 : (a * q - a' * p) ^ 2 + (b * q - b' * p) ^ 2 = 0 := by
    linear_combination -q ^ 2 * hp2 - p ^ 2 * hq2 - 2 * p * q * h7
  have h9 : a * q - a' * p = 0 := by
    nlinarith [sq_nonneg (a * q - a' * p), sq_nonneg (b * q - b' * p)]
  have h10 : b * q - b' * p = 0 := by
    nlinarith [sq_nonneg (a * q - a' * p), sq_nonneg (b * q - b' * p)]
  refine ⟨h5, h6, ?_, ?_⟩
  · rw [← h5, ← h]; linear_combination h9
  · rw [← h6, ← h]; linear_combination h10

variable [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- If `m` lies between `x` and `y` in the direct product, then the components of `m` lie between
the components of `x` and `y`, and all distances are divided in the same ratio. -/
theorem components_of_between {x m y : WithLp 2 (X × Y)} (h : dist x m + dist m y = dist x y) :
    (dist x.fst m.fst + dist m.fst y.fst = dist x.fst y.fst ∧
      dist x.snd m.snd + dist m.snd y.snd = dist x.snd y.snd) ∧
    dist x.fst m.fst * dist x y = dist x.fst y.fst * dist x m ∧
    dist x.snd m.snd * dist x y = dist x.snd y.snd * dist x m := by
  obtain ⟨h1, h2, h3, h4⟩ := split_eq dist_nonneg dist_nonneg dist_nonneg dist_nonneg dist_nonneg
    dist_nonneg dist_nonneg dist_nonneg (dist_triangle x.fst m.fst y.fst)
    (dist_triangle x.snd m.snd y.snd) (prod_dist_sq x y) (prod_dist_sq x m) (prod_dist_sq m y) h
  exact ⟨⟨h1, h2⟩, h3, h4⟩

end Between

/-! ### Paths with constant speed -/

section Speed

/-- The curve `γ` is a **shortest path with the speed `v`** on `I`: the distance of `γ s` and `γ t`
is `v |s - t|`. For `v = 1` this is `LengthSpaces.IsShortestOn`. -/
def IsShortestWithSpeed {Z : Type*} [PseudoMetricSpace Z] (v : ℝ) (γ : ℝ → Z) (I : Set ℝ) : Prop :=
  ∀ s ∈ I, ∀ t ∈ I, dist (γ s) (γ t) = v * |s - t|

/-- The curve `γ` is a **geodesic with the speed `v`** on `I`: every `t ∈ I` has a neighbourhood in
`I` on which `γ` is a shortest path with the speed `v`. -/
def IsGeodesicWithSpeed {Z : Type*} [PseudoMetricSpace Z] (v : ℝ) (γ : ℝ → Z) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, ∃ U ∈ 𝓝[I] t, IsShortestWithSpeed v γ U

theorem isShortestWithSpeed_one_iff {Z : Type*} [PseudoMetricSpace Z] {γ : ℝ → Z} {I : Set ℝ} :
    IsShortestWithSpeed 1 γ I ↔ IsShortestOn γ I := by
  simp only [IsShortestWithSpeed, one_mul, IsShortestOn]

theorem isGeodesicSegment_iff_isShortestWithSpeed {Z : Type*} [PseudoMetricSpace Z] {γ : ℝ → Z}
    {x y : Z} : IsGeodesicSegment γ x y ↔
      γ 0 = x ∧ γ 1 = y ∧ IsShortestWithSpeed (dist x y) γ (Icc 0 1) :=
  ⟨fun h => ⟨h.source, h.target, fun s hs t ht => by rw [h.dist_eq s hs t ht, mul_comm]⟩,
    fun ⟨h0, h1, h⟩ => ⟨h0, h1, fun s hs t ht => by rw [h s hs t ht, mul_comm]⟩⟩

/-- If a curve on an interval is near each parameter a shortest path with some constant speed, then
the speeds agree. -/
theorem exists_isGeodesicWithSpeed_of_local {Z : Type*} [PseudoMetricSpace Z] {σ : ℝ → Z}
    {I : Set ℝ} (hI : I.OrdConnected)
    (h : ∀ t ∈ I, ∃ U ∈ 𝓝[I] t, ∃ w, IsShortestWithSpeed w σ U) :
    ∃ w, IsGeodesicWithSpeed w σ I := by
  rcases I.subsingleton_or_nontrivial with hs | hn
  · refine ⟨0, fun t ht => ⟨I, self_mem_nhdsWithin, fun s hs' u hu => ?_⟩⟩
    rw [hs hs' hu, dist_self, zero_mul]
  choose! U hU w hw using h
  -- neighbourhoods in `I` contain other points
  have hne {s : ℝ} (hs : s ∈ I) {V : Set ℝ} (hV : V ∈ 𝓝[I] s) : ∃ z ∈ V, z ≠ s := by
    obtain ⟨b, hb, hbs⟩ := hn.exists_ne s
    have h1 : Tendsto (fun t : ℝ => s + t * (b - s)) (𝓝[>] 0) (𝓝[I] s) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Continuous fun t : ℝ => s + t * (b - s) := by fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
        have := hI.convex hs hb (sub_nonneg.2 ht.2.le) ht.1.le (by ring)
        simp only [smul_eq_mul] at this
        convert this using 1
        ring
    obtain ⟨t, ht, ht0⟩ :=
      ((h1.eventually_mem hV).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    exact ⟨_, ht, by simpa using ⟨(ne_of_gt ht0 : t ≠ 0), sub_ne_zero.2 hbs⟩⟩
  -- the speeds are locally constant
  have hloc (t : ℝ) (ht : t ∈ I) : ∀ᶠ s in 𝓝[I] t, w t = w s := by
    filter_upwards [eventually_eventually_nhdsWithin.2 (hU t ht), hU t ht, self_mem_nhdsWithin]
      with s hs hst hsI
    obtain ⟨z, hz, hzs⟩ := hne hsI (inter_mem hs (hU s hsI))
    have h1 := hw t ht s hst z hz.1
    rw [hw s hsI s (mem_of_mem_nhdsWithin hsI (hU s hsI)) z hz.2] at h1
    exact (mul_right_cancel₀ (abs_ne_zero.2 (sub_ne_zero.2 hzs.symm)) h1).symm
  obtain ⟨t₀, ht₀⟩ := hn.nonempty
  refine ⟨w t₀, fun t ht => ⟨U t, hU t ht, ?_⟩⟩
  have : w t₀ = w t := hI.isPreconnected.induction₂ (fun s t => w s = w t) hloc
    (fun _ _ _ _ _ _ h h' => h.trans h') (fun _ _ _ _ h => h.symm) ht₀ ht
  rw [this]
  exact hw t ht

variable [PseudoMetricSpace X] [PseudoMetricSpace Y] {γ : ℝ → WithLp 2 (X × Y)} {I : Set ℝ}
  {v v₁ v₂ : ℝ}

/-- The speed of a pair of paths is given by the theorem of Pythagoras. -/
theorem IsShortestWithSpeed.prod (h₁ : IsShortestWithSpeed v₁ (fun t => (γ t).fst) I)
    (h₂ : IsShortestWithSpeed v₂ (fun t => (γ t).snd) I) :
    IsShortestWithSpeed (√(v₁ ^ 2 + v₂ ^ 2)) γ I := fun s hs t ht => by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), prod_dist_sq, h₁ s hs t ht, h₂ s hs t ht, mul_pow,
    mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  ring

/-- A function `f` of pairs that is proportional to the length on intervals with a common end is
proportional to the length on all intervals. -/
private theorem exists_speed_of_ratio {f : ℝ → ℝ → ℝ} (hI : I.OrdConnected)
    (h0 : ∀ s, f s s = 0) (hc : ∀ s t, f s t = f t s)
    (h : ∀ s ∈ I, ∀ t ∈ I, ∀ u ∈ I, s ≤ t → t ≤ u → s < u →
      f s t * (u - s) = f s u * (t - s) ∧ f t u * (u - s) = f s u * (u - t)) :
    ∃ w, ∀ s ∈ I, ∀ t ∈ I, f s t = w * |s - t| := by
  rcases I.subsingleton_or_nontrivial with hs | hn
  · refine ⟨0, fun s hs' t ht => ?_⟩
    rw [hs hs' ht, h0, zero_mul]
  obtain ⟨a, ha, b, hb, hab⟩ := hn.exists_lt
  -- the ratio for a smaller interval
  have key {m s t M : ℝ} (hm : m ∈ I) (hM : M ∈ I) (hms : m ≤ s) (hst : s ≤ t) (htM : t ≤ M)
      (hmM : m < M) : f s t * (M - m) = f m M * (t - s) := by
    have ht : t ∈ I := hI.out hm hM ⟨hms.trans hst, htM⟩
    have hs : s ∈ I := hI.out hm hM ⟨hms, hst.trans htM⟩
    rcases (hms.trans hst).eq_or_lt with h1 | h1
    · have h2 : s = t := le_antisymm hst (h1 ▸ hms)
      rw [h2, h0, sub_self, zero_mul, mul_zero]
    · have h2 := (h m hm s hs t ht hms hst h1).2
      have h3 := (h m hm t ht M hM h1.le htM hmM).1
      refine mul_right_cancel₀ (sub_pos.2 h1).ne' ?_
      linear_combination (M - m) * h2 + (t - s) * h3
  refine ⟨f a b / (b - a), ?_⟩
  have main {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) (hst : s ≤ t) :
      f s t = f a b / (b - a) * (t - s) := by
    have hm : min a s ∈ I := by rcases min_choice a s with h | h <;> rw [h] <;> assumption
    have hM : max b t ∈ I := by rcases max_choice b t with h | h <;> rw [h] <;> assumption
    have hmM : min a s < max b t := (min_le_left _ _).trans_lt (hab.trans_le (le_max_left _ _))
    have h1 := key hm hM (min_le_right _ _) hst (le_max_right _ _) hmM
    have h2 := key hm hM (min_le_left _ _) hab.le (le_max_left _ _) hmM
    have h3 := (sub_pos.2 hab).ne'
    rw [div_mul_eq_mul_div, eq_div_iff h3]
    refine mul_right_cancel₀ (sub_pos.2 hmM).ne' ?_
    linear_combination (b - a) * h1 - (t - s) * h2
  intro s hs t ht
  rcases le_total s t with hst | hst
  · rw [main hs ht hst, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst)]
  · rw [hc, main ht hs hst, abs_of_nonneg (sub_nonneg.2 hst)]

/-- The components of a shortest path with constant speed on an interval are shortest paths with
constant speeds. -/
theorem IsShortestWithSpeed.exists_components (h : IsShortestWithSpeed v γ I)
    (hI : I.OrdConnected) : (∃ v₁, IsShortestWithSpeed v₁ (fun t => (γ t).fst) I) ∧
      ∃ v₂, IsShortestWithSpeed v₂ (fun t => (γ t).snd) I := by
  have hb {s t u : ℝ} (hs : s ∈ I) (ht : t ∈ I) (hu : u ∈ I) (hst : s ≤ t) (htu : t ≤ u) :
      dist (γ s) (γ t) + dist (γ t) (γ u) = dist (γ s) (γ u) := by
    rw [h s hs t ht, h t ht u hu, h s hs u hu, abs_of_nonpos (sub_nonpos.2 hst),
      abs_of_nonpos (sub_nonpos.2 htu), abs_of_nonpos (sub_nonpos.2 (hst.trans htu))]
    ring
  have hv {s u : ℝ} (hs : s ∈ I) (hu : u ∈ I) (hsu : s ≤ u) : dist (γ s) (γ u) = v * (u - s) := by
    rw [h s hs u hu, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hsu)]
  -- both components have the ratio property
  have key (f : ℝ → ℝ → ℝ) (hle : ∀ s t, 0 ≤ f s t ∧ f s t ≤ dist (γ s) (γ t))
      (hf : ∀ s t u, dist (γ s) (γ t) + dist (γ t) (γ u) = dist (γ s) (γ u) →
        f s t + f t u = f s u ∧ f s t * dist (γ s) (γ u) = f s u * dist (γ s) (γ t)) :
      ∀ s ∈ I, ∀ t ∈ I, ∀ u ∈ I, s ≤ t → t ≤ u → s < u →
        f s t * (u - s) = f s u * (t - s) ∧ f t u * (u - s) = f s u * (u - t) := by
    intro s hs t ht u hu hst htu hsu
    obtain ⟨h1, h2⟩ := hf s t u (hb hs ht hu hst htu)
    have h3 : f s t * (u - s) = f s u * (t - s) := by
      rcases eq_or_ne v 0 with h0 | h0
      · have h4 (s t : ℝ) (hs : s ∈ I) (ht : t ∈ I) : f s t = 0 :=
          le_antisymm ((hle s t).2.trans_eq (by rw [h s hs t ht, h0, zero_mul])) (hle s t).1
        rw [h4 s t hs ht, h4 s u hs hu, zero_mul, zero_mul]
      · rw [hv hs hu hsu.le, hv hs ht hst] at h2
        exact mul_left_cancel₀ h0 (by linear_combination h2)
    exact ⟨h3, by linear_combination (u - s) * h1 - h3⟩
  constructor
  · refine exists_speed_of_ratio hI (fun _ => dist_self _) (fun _ _ => dist_comm _ _)
      (key (fun s t => dist (γ s).fst (γ t).fst) (fun s t => ⟨dist_nonneg, ?_⟩) fun s t u h => ?_)
    · refine le_of_sq_le_sq ?_ dist_nonneg
      rw [prod_dist_sq]; exact le_add_of_nonneg_right (sq_nonneg _)
    · exact ⟨(components_of_between h).1.1, (components_of_between h).2.1⟩
  · refine exists_speed_of_ratio hI (fun _ => dist_self _) (fun _ _ => dist_comm _ _)
      (key (fun s t => dist (γ s).snd (γ t).snd)
        (fun s t => ⟨dist_nonneg, dist_snd_le _ _⟩) fun s t u h => ?_)
    exact ⟨(components_of_between h).1.2, (components_of_between h).2.2⟩

/-- **Shortest paths in products** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*,
2001, Lemma 3.6.4): a path on an interval is a shortest path with constant speed if and only if both
components are shortest paths with constant speeds. -/
theorem exists_isShortestWithSpeed_prod_iff (hI : I.OrdConnected) :
    (∃ v, IsShortestWithSpeed v γ I) ↔ (∃ v₁, IsShortestWithSpeed v₁ (fun t => (γ t).fst) I) ∧
      ∃ v₂, IsShortestWithSpeed v₂ (fun t => (γ t).snd) I :=
  ⟨fun ⟨_, h⟩ => h.exists_components hI, fun ⟨⟨_, h₁⟩, _, h₂⟩ => ⟨_, h₁.prod h₂⟩⟩

/-- **Geodesic segments in products** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Lemma 3.6.4): a path on `[0, 1]` is a geodesic segment if and only if both
components are geodesic segments. -/
theorem isGeodesicSegment_prod_iff {p q : WithLp 2 (X × Y)} :
    IsGeodesicSegment γ p q ↔ IsGeodesicSegment (fun t => (γ t).fst) p.fst q.fst ∧
      IsGeodesicSegment (fun t => (γ t).snd) p.snd q.snd := by
  constructor
  · intro h
    obtain ⟨h0, h1, hs⟩ := isGeodesicSegment_iff_isShortestWithSpeed.1 h
    obtain ⟨⟨v₁, hv₁⟩, v₂, hv₂⟩ := hs.exists_components ordConnected_Icc
    have e1 := hv₁ 0 (left_mem_Icc.2 zero_le_one) 1 (right_mem_Icc.2 zero_le_one)
    have e2 := hv₂ 0 (left_mem_Icc.2 zero_le_one) 1 (right_mem_Icc.2 zero_le_one)
    simp only [h0, h1, zero_sub, abs_neg, abs_one, mul_one] at e1 e2
    exact ⟨isGeodesicSegment_iff_isShortestWithSpeed.2 ⟨by rw [h0], by rw [h1], e1 ▸ hv₁⟩,
      isGeodesicSegment_iff_isShortestWithSpeed.2 ⟨by rw [h0], by rw [h1], e2 ▸ hv₂⟩⟩
  · rintro ⟨h₁, h₂⟩
    refine ⟨?_, ?_, fun s hs t ht => ?_⟩
    · exact WithLp.ofLp_injective 2 (Prod.ext h₁.source h₂.source)
    · exact WithLp.ofLp_injective 2 (Prod.ext h₁.target h₂.target)
    · rw [← sq_eq_sq₀ dist_nonneg (by positivity), prod_dist_sq, h₁.dist_eq s hs t ht,
        h₂.dist_eq s hs t ht, mul_pow, mul_pow, mul_pow, prod_dist_sq]
      ring

/-- **Geodesics in products** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001,
Lemma 3.6.4): a path on an interval is a geodesic with constant speed if and only if both components
are geodesics with constant speeds. -/
theorem exists_isGeodesicWithSpeed_prod_iff (hI : I.OrdConnected) :
    (∃ v, IsGeodesicWithSpeed v γ I) ↔ (∃ v₁, IsGeodesicWithSpeed v₁ (fun t => (γ t).fst) I) ∧
      ∃ v₂, IsGeodesicWithSpeed v₂ (fun t => (γ t).snd) I := by
  constructor
  swap
  · rintro ⟨⟨v₁, h₁⟩, v₂, h₂⟩
    refine ⟨√(v₁ ^ 2 + v₂ ^ 2), fun t ht => ?_⟩
    obtain ⟨U, hU, hU'⟩ := h₁ t ht
    obtain ⟨V, hV, hV'⟩ := h₂ t ht
    exact ⟨U ∩ V, inter_mem hU hV, IsShortestWithSpeed.prod
      (fun s hs t ht => hU' s hs.1 t ht.1) (fun s hs t ht => hV' s hs.2 t ht.2)⟩
  rintro ⟨v, h⟩
  -- the components on small intervals
  have key (t : ℝ) (ht : t ∈ I) : ∃ U ∈ 𝓝[I] t,
      (∃ w, IsShortestWithSpeed w (fun t => (γ t).fst) U) ∧
        ∃ w, IsShortestWithSpeed w (fun t => (γ t).snd) U := by
    obtain ⟨U, hU, hU'⟩ := h t ht
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhdsWithin_iff.1 hU
    refine ⟨Metric.ball t ε ∩ I, inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t hε))
      self_mem_nhdsWithin, ?_⟩
    refine IsShortestWithSpeed.exists_components (v := v)
      (fun s hs u hu => hU' s (hεU hs) u (hεU hu)) (OrdConnected.inter ?_ hI)
    rw [Real.ball_eq_Ioo]
    exact ordConnected_Ioo
  exact ⟨exists_isGeodesicWithSpeed_of_local hI fun t ht =>
      let ⟨U, hU, h, _⟩ := key t ht; ⟨U, hU, h⟩,
    exists_isGeodesicWithSpeed_of_local hI fun t ht => let ⟨U, hU, _, h⟩ := key t ht; ⟨U, hU, h⟩⟩

end Speed

/-! ### Shortest curves with any parametrization -/

section Shortest

/-- On a curve whose length is the distance of its ends, every point lies between the points before
and after it. -/
theorem dist_add_dist_of_eVariationOn_eq {Z : Type*} [PseudoMetricSpace Z] {σ : ℝ → Z} {a b : ℝ}
    (h : eVariationOn σ (Icc a b) = edist (σ a) (σ b)) {s t u : ℝ} (hs : a ≤ s) (hst : s ≤ t)
    (htu : t ≤ u) (hu : u ≤ b) : dist (σ s) (σ t) + dist (σ t) (σ u) = dist (σ s) (σ u) := by
  have hsu := hst.trans htu
  have h1 : eVariationOn σ (Icc a s) + eVariationOn σ (Icc s u) + eVariationOn σ (Icc u b) =
      eVariationOn σ (Icc a b) := by
    have h2 := eVariationOn.Icc_add_Icc σ (s := univ) hs hsu (mem_univ s)
    have h3 := eVariationOn.Icc_add_Icc σ (s := univ) (hs.trans hsu) hu (mem_univ u)
    simp only [univ_inter] at h2 h3
    rw [h2, h3]
  have h2 : edist (σ a) (σ s) + (edist (σ s) (σ t) + edist (σ t) (σ u)) + edist (σ u) (σ b) ≤
      edist (σ a) (σ s) + edist (σ s) (σ u) + edist (σ u) (σ b) := by
    calc _ ≤ eVariationOn σ (Icc a s) + eVariationOn σ (Icc s u) + eVariationOn σ (Icc u b) := by
          gcongr
          · exact eVariationOn.edist_le σ (left_mem_Icc.2 hs) (right_mem_Icc.2 hs)
          · exact edist_add_edist_le_eVariationOn ⟨hst, htu⟩
          · exact eVariationOn.edist_le σ (left_mem_Icc.2 hu) (right_mem_Icc.2 hu)
      _ = edist (σ a) (σ b) := h1.trans h
      _ ≤ _ := edist_triangle4 _ _ _ _
  simp only [edist_dist] at h2
  rw [← ENNReal.ofReal_add dist_nonneg dist_nonneg,
    ← ENNReal.ofReal_add dist_nonneg (by positivity),
    ← ENNReal.ofReal_add (by positivity) dist_nonneg, ← ENNReal.ofReal_add dist_nonneg dist_nonneg,
    ← ENNReal.ofReal_add (by positivity) dist_nonneg,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  exact le_antisymm (by linarith) (dist_triangle _ _ _)

/-- If every point of a curve lies between the points before and after it, then the length of the
curve is the distance of its ends. -/
theorem eVariationOn_eq_edist_of_between {Z : Type*} [PseudoMetricSpace Z] {σ : ℝ → Z} {a b : ℝ}
    (hab : a ≤ b) (h : ∀ s t u, a ≤ s → s ≤ t → t ≤ u → u ≤ b →
      dist (σ s) (σ t) + dist (σ t) (σ u) = dist (σ s) (σ u)) :
    eVariationOn σ (Icc a b) = edist (σ a) (σ b) := by
  refine le_antisymm ?_
    (eVariationOn.edist_le σ (left_mem_Icc.2 hab) (right_mem_Icc.2 hab))
  rw [eVariationOn_Icc_eq_iSup_partition]
  refine iSup_le fun n => iSup₂_le fun y hy => ?_
  have key (m : ℕ) (hm : m ≤ n) : partitionSum σ m y = edist (σ a) (σ (y m)) := by
    induction m with
    | zero => rw [hy.zero]; simp [partitionSum]
    | succ m ih =>
      have h1 := hy.mem_Icc (Nat.le_of_succ_le hm)
      have h2 := hy.mem_Icc hm
      rw [partitionSum, Finset.sum_range_succ, ← partitionSum, ih (Nat.le_of_succ_le hm),
        edist_dist, edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg,
        h _ _ _ le_rfl h1.1 (hy.le_succ m hm) h2.2]
  rw [key n le_rfl, hy.last]

variable [PseudoMetricSpace X] [PseudoMetricSpace Y] {γ : ℝ → WithLp 2 (X × Y)} {a b : ℝ}

/-- **The first component of a shortest curve is a shortest curve**, for every parametrization (D.
Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Section 3.6.1). -/
theorem eVariationOn_fst_of_shortest (hab : a ≤ b)
    (h : eVariationOn γ (Icc a b) = edist (γ a) (γ b)) :
    eVariationOn (fun t => (γ t).fst) (Icc a b) = edist (γ a).fst (γ b).fst :=
  eVariationOn_eq_edist_of_between hab fun _ _ _ hs hst htu hu =>
    (components_of_between (dist_add_dist_of_eVariationOn_eq h hs hst htu hu)).1.1

/-- **The second component of a shortest curve is a shortest curve**, for every parametrization. -/
theorem eVariationOn_snd_of_shortest (hab : a ≤ b)
    (h : eVariationOn γ (Icc a b) = edist (γ a) (γ b)) :
    eVariationOn (fun t => (γ t).snd) (Icc a b) = edist (γ a).snd (γ b).snd :=
  eVariationOn_eq_edist_of_between hab fun _ _ _ hs hst htu hu =>
    (components_of_between (dist_add_dist_of_eVariationOn_eq h hs hst htu hu)).1.2

end Shortest

/-! ### Products of shortest paths -/

section Rectangle

/-- The Euclidean **rectangle** `[a, b] × [c, d]`. -/
def rectangle (a b c d : ℝ) : Set (WithLp 2 (ℝ × ℝ)) := {p | p.fst ∈ Icc a b ∧ p.snd ∈ Icc c d}

variable [MetricSpace X] [MetricSpace Y] {a b c d : ℝ} {α : ℝ → X} {β : ℝ → Y}

/-- The map `(s, t) ↦ (α s, β t)` on the rectangle preserves distances. -/
theorem isometry_prod_paths (hα : IsShortestOn α (Icc a b)) (hβ : IsShortestOn β (Icc c d)) :
    Isometry fun p : rectangle a b c d =>
      (WithLp.toLp 2 (α (p : WithLp 2 (ℝ × ℝ)).fst, β (p : WithLp 2 (ℝ × ℝ)).snd) :
        WithLp 2 (X × Y)) :=
  .of_dist_eq fun p q => by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, prod_dist_sq, Subtype.dist_eq, prod_dist_sq]
    change dist (α (p : WithLp 2 (ℝ × ℝ)).fst) (α (q : WithLp 2 (ℝ × ℝ)).fst) ^ 2 +
      dist (β (p : WithLp 2 (ℝ × ℝ)).snd) (β (q : WithLp 2 (ℝ × ℝ)).snd) ^ 2 = _
    rw [hα _ p.2.1 _ q.2.1, hβ _ p.2.2 _ q.2.2, Real.dist_eq, Real.dist_eq]

/-- **Products of shortest paths** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*,
2001, Proposition 3.6.11): the product of the images of two shortest paths is isometric to a
Euclidean rectangle. The paths are parametrized by arc length. -/
theorem exists_rectangle_equiv (hα : IsShortestOn α (Icc a b)) (hβ : IsShortestOn β (Icc c d)) :
    ∃ e : rectangle a b c d ≃ᵢ
        {z : WithLp 2 (X × Y) | z.fst ∈ α '' Icc a b ∧ z.snd ∈ β '' Icc c d},
      ∀ p, (e p : WithLp 2 (X × Y)) = WithLp.toLp 2 (α (p : WithLp 2 (ℝ × ℝ)).fst,
        β (p : WithLp 2 (ℝ × ℝ)).snd) := by
  let f : rectangle a b c d →
      {z : WithLp 2 (X × Y) | z.fst ∈ α '' Icc a b ∧ z.snd ∈ β '' Icc c d} :=
    fun p => ⟨WithLp.toLp 2 (α (p : WithLp 2 (ℝ × ℝ)).fst, β (p : WithLp 2 (ℝ × ℝ)).snd),
      mem_image_of_mem α p.2.1, mem_image_of_mem β p.2.2⟩
  have hf : Isometry f := isometry_prod_paths hα hβ
  have hs : Function.Surjective f := by
    rintro ⟨z, ⟨s, hs, hs'⟩, t, ht, ht'⟩
    refine ⟨⟨WithLp.toLp 2 (s, t), hs, ht⟩, Subtype.ext (WithLp.ofLp_injective 2 ?_)⟩
    exact Prod.ext hs' ht'
  exact ⟨⟨.ofBijective f ⟨hf.injective, hs⟩, hf⟩, fun _ => rfl⟩

/-- **The product of the images of two shortest paths is convex** (D. Burago, Y. Burago, S. Ivanov,
*A Course in Metric Geometry*, 2001, Proposition 3.6.11). -/
theorem isMetricallyConvex_prod_paths (hα : IsShortestOn α (Icc a b))
    (hβ : IsShortestOn β (Icc c d)) :
    IsMetricallyConvex
      {z : WithLp 2 (X × Y) | z.fst ∈ α '' Icc a b ∧ z.snd ∈ β '' Icc c d} := by
  rw [isMetricallyConvex_iff_isGeodesicSegment]
  rintro p ⟨⟨s, hs, hs'⟩, t, ht, ht'⟩ q ⟨⟨s₁, hs₁, hs₁'⟩, t₁, ht₁, ht₁'⟩
  have hmem {a b s s₁ u : ℝ} (hs : s ∈ Icc a b) (hs₁ : s₁ ∈ Icc a b) (hu : u ∈ Icc (0 : ℝ) 1) :
      s + u * (s₁ - s) ∈ Icc a b := by
    have := (convex_Icc a b) hs hs₁ (sub_nonneg.2 hu.2) hu.1 (by ring)
    simp only [smul_eq_mul] at this
    convert this using 1
    ring
  refine ⟨fun u => WithLp.toLp 2 (α (s + u * (s₁ - s)), β (t + u * (t₁ - t))),
    isGeodesicSegment_prod_iff.2 ⟨⟨by simp [hs'], by simp [hs₁'], fun u hu v hv => ?_⟩,
      ⟨by simp [ht'], by simp [ht₁'], fun u hu v hv => ?_⟩⟩, fun u hu =>
    ⟨mem_image_of_mem α (hmem hs hs₁ hu), mem_image_of_mem β (hmem ht ht₁ hu)⟩⟩
  · change dist (α (s + u * (s₁ - s))) (α (s + v * (s₁ - s))) = _
    rw [← hs', ← hs₁', hα _ (hmem hs hs₁ hu) _ (hmem hs hs₁ hv), hα _ hs _ hs₁, ← abs_mul,
      ← abs_neg]
    congr 1
    ring
  · change dist (β (t + u * (t₁ - t))) (β (t + v * (t₁ - t))) = _
    rw [← ht', ← ht₁', hβ _ (hmem ht ht₁ hu) _ (hmem ht ht₁ hv), hβ _ ht _ ht₁, ← abs_mul,
      ← abs_neg]
    congr 1
    ring

end Rectangle

end TopComb.MetricCones
