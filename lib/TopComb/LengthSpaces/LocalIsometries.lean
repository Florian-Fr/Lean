module

public import TopComb.LengthSpaces.ConvexRegions
public import Mathlib.Topology.Homotopy.Lifting

/-!
# Local isometries of complete spaces are covering maps

A map `f : E → X` of metric spaces is a local isometry (`IsMetricLocalIsometry`) if every point of
`E` has a ball that `f` maps isometrically onto a set that contains a ball.

* `IsMetricLocalIsometry.exists_lift`: if `E` is complete, then curves of speed at most one have
  lifts, again of speed at most one.
* `IsMetricLocalIsometry.isCoveringMap`: if `E` is complete and every point of `X` has a ball that
  is a convex region, for example if `X` has curvature at most `κ` for some `κ ≤ 0`, then `f` is a
  covering map.
* `bijective_of_isCoveringMap`: a covering map from a path-connected space to a simply connected
  space is bijective.

The first two are Lemma 3.4.17 and a form of Theorem 3.4.18 of D. Burago, Y. Burago, S. Ivanov,
*A Course in Metric Geometry* (2001).
-/

@[expose] public section

open Set Filter TauCeti Topology unitInterval

namespace TopComb.LengthSpaces

variable {E X : Type*} [MetricSpace E] [MetricSpace X] {f : E → X} {U : Set X}

/-- A **local isometry** of metric spaces: every point has a ball on which `f` preserves the
distance and whose image contains the ball of the same radius. -/
def IsMetricLocalIsometry (f : E → X) : Prop :=
  ∀ e, ∃ ρ > 0, (∀ a ∈ Metric.ball e ρ, ∀ b ∈ Metric.ball e ρ, dist (f a) (f b) = dist a b) ∧
    ∀ x ∈ Metric.ball (f e) ρ, ∃ a ∈ Metric.ball e ρ, f a = x

namespace IsMetricLocalIsometry

theorem isLocalHomeomorph (hf : IsMetricLocalIsometry f) : IsLocalHomeomorph f := by
  classical
  refine .mk f fun e => ?_
  obtain ⟨ρ, hρ, hd, hs⟩ := hf e
  have : Nonempty E := ⟨e⟩
  choose! g hg hfg using hs
  have hm : MapsTo f (Metric.ball e ρ) (Metric.ball (f e) ρ) := fun a ha => by
    rw [Metric.mem_ball, hd a ha e (Metric.mem_ball_self hρ)]; exact ha
  have hinv : ∀ a ∈ Metric.ball e ρ, g (f a) = a := fun a ha => by
    rw [← dist_eq_zero, ← hd _ (hg _ (hm ha)) a ha, hfg _ (hm ha), dist_self]
  refine ⟨{
    toFun := f
    invFun := g
    source := Metric.ball e ρ
    target := Metric.ball (f e) ρ
    map_source' := hm
    map_target' := hg
    left_inv' := hinv
    right_inv' := hfg
    open_source := Metric.isOpen_ball
    open_target := Metric.isOpen_ball
    continuousOn_toFun := ?_
    continuousOn_invFun := ?_ }, Metric.mem_ball_self hρ, fun _ _ => rfl⟩
  · exact (LipschitzOnWith.of_dist_le_mul (K := 1) fun a ha b hb => by
      rw [hd a ha b hb, NNReal.coe_one, one_mul]).continuousOn
  · exact (LipschitzOnWith.of_dist_le_mul (K := 1) fun x hx y hy => by
      rw [← hd _ (hg x hx) _ (hg y hy), hfg x hx, hfg y hy, NNReal.coe_one, one_mul]).continuousOn

/-! ### Lifts of curves -/

variable {c : ℝ → X} {T : ℝ} {e : E}

/-- `g` is a lift of `c` on `[0, a]` of speed at most one that starts at `e`. -/
private def IsLift (f : E → X) (c : ℝ → X) (e : E) (a : ℝ) (g : ℝ → E) : Prop :=
  g 0 = e ∧ (∀ u ∈ Icc 0 a, f (g u) = c u) ∧
    ∀ u ∈ Icc 0 a, ∀ v ∈ Icc 0 a, dist (g u) (g v) ≤ |u - v|

omit [MetricSpace X] in
private theorem IsLift.mono {a b : ℝ} {g : ℝ → E} (hg : IsLift f c e b g) (h : a ≤ b) :
    IsLift f c e a g :=
  ⟨hg.1, fun u hu => hg.2.1 u ⟨hu.1, hu.2.trans h⟩, fun u hu v hv =>
    hg.2.2 u ⟨hu.1, hu.2.trans h⟩ v ⟨hv.1, hv.2.trans h⟩⟩

private theorem continuousOn_of_dist_le {Y : Type*} [MetricSpace Y] {g : ℝ → Y} {s : Set ℝ}
    (h : ∀ u ∈ s, ∀ v ∈ s, dist (g u) (g v) ≤ |u - v|) : ContinuousOn g s :=
  (LipschitzOnWith.of_dist_le_mul (K := 1) fun u hu v hv => by
    rw [NNReal.coe_one, one_mul, Real.dist_eq]; exact h u hu v hv).continuousOn

/-- Continuous lifts on `[0, a]` are determined by the initial point. -/
theorem eqOn_lift (hf : IsMetricLocalIsometry f) {a : ℝ} (ha : 0 ≤ a) {g₁ g₂ : ℝ → E}
    (h₁ : ContinuousOn g₁ (Icc 0 a)) (h₂ : ContinuousOn g₂ (Icc 0 a))
    (h : ∀ u ∈ Icc 0 a, f (g₁ u) = f (g₂ u)) (h0 : g₁ 0 = g₂ 0) : EqOn g₁ g₂ (Icc 0 a) :=
  (T2Space.isSeparatedMap f).eqOn_of_comp_eqOn hf.isLocalHomeomorph.isLocallyInjective
    isPreconnected_Icc h₁ h₂ h (left_mem_Icc.2 ha) h0

private theorem exists_extend (hf : IsMetricLocalIsometry f)
    (hc : ∀ u ∈ Icc 0 T, ∀ v ∈ Icc 0 T, dist (c u) (c v) ≤ |u - v|) {a : ℝ} (ha : 0 ≤ a)
    (haT : a < T) {g : ℝ → E} (hg : IsLift f c e a g) :
    ∃ b > a, b ≤ T ∧ ∃ g', IsLift f c e b g' := by
  obtain ⟨ρ, hρ, hd, hs⟩ := hf (g a)
  have : Nonempty E := ⟨e⟩
  choose! k hk hfk using hs
  have haa : a ∈ Icc 0 a := ⟨ha, le_rfl⟩
  have hga : f (g a) = c a := hg.2.1 a haa
  refine ⟨min T (a + ρ / 2), lt_min haT (by linarith), min_le_left _ _,
    fun t => if t ≤ a then g t else k (c t), ?_⟩
  set b := min T (a + ρ / 2)
  have hbT : b ≤ T := min_le_left _ _
  have hbρ : b ≤ a + ρ / 2 := min_le_right _ _
  have hcm {t : ℝ} (h1 : a ≤ t) (h2 : t ≤ b) : c t ∈ Metric.ball (f (g a)) ρ := by
    rw [hga, Metric.mem_ball]
    refine (hc t ⟨by linarith, by linarith⟩ a ⟨ha, haT.le⟩).trans_lt ?_
    rw [abs_of_nonneg (by linarith)]; linarith
  have hkk {s t : ℝ} (h1 : a ≤ s) (h2 : s ≤ b) (h3 : a ≤ t) (h4 : t ≤ b) :
      dist (k (c s)) (k (c t)) ≤ |s - t| := by
    rw [← hd _ (hk _ (hcm h1 h2)) _ (hk _ (hcm h3 h4)), hfk _ (hcm h1 h2), hfk _ (hcm h3 h4)]
    exact hc s ⟨by linarith, by linarith⟩ t ⟨by linarith, by linarith⟩
  have hka (h : a ≤ b) : k (c a) = g a := by
    rw [← dist_eq_zero, ← hd _ (hk _ (hcm le_rfl h)) _ (Metric.mem_ball_self hρ),
      hfk _ (hcm le_rfl h), hga, dist_self]
  refine ⟨?_, fun u hu => ?_, ?_⟩
  · beta_reduce; rw [ite_eq_left ha, hg.1]
  · beta_reduce
    by_cases h : u ≤ a
    · rw [ite_eq_left h]; exact hg.2.1 u ⟨hu.1, h⟩
    · rw [ite_eq_right h]; exact hfk _ (hcm (le_of_not_ge h) hu.2)
  · have mixed {u v : ℝ} (hu : 0 ≤ u) (hua : u ≤ a) (hv : a ≤ v) (hvb : v ≤ b) :
        dist (g u) (k (c v)) ≤ |u - v| := by
      have h1 := hg.2.2 u ⟨hu, hua⟩ a haa
      have h2 := hkk le_rfl (hv.trans hvb) hv hvb
      rw [hka (hv.trans hvb)] at h2
      rw [abs_sub_comm, abs_of_nonneg (by linarith)] at h1 h2 ⊢
      linarith [dist_triangle (g u) (g a) (k (c v))]
    intro u hu v hv
    beta_reduce
    by_cases h : u ≤ a <;> by_cases h' : v ≤ a
    · rw [ite_eq_left h, ite_eq_left h']; exact hg.2.2 u ⟨hu.1, h⟩ v ⟨hv.1, h'⟩
    · rw [ite_eq_left h, ite_eq_right h']; exact mixed hu.1 h (le_of_not_ge h') hv.2
    · rw [ite_eq_right h, ite_eq_left h', dist_comm, abs_sub_comm]
      exact mixed hv.1 h' (le_of_not_ge h) hu.2
    · rw [ite_eq_right h, ite_eq_right h']
      exact hkk (le_of_not_ge h) hu.2 (le_of_not_ge h') hv.2

private theorem exists_limit [CompleteSpace E] (hf : IsMetricLocalIsometry f)
    (hc : ∀ u ∈ Icc 0 T, ∀ v ∈ Icc 0 T, dist (c u) (c v) ≤ |u - v|) {a : ℝ} (ha : 0 < a)
    (haT : a ≤ T) (h : ∀ b, 0 ≤ b → b < a → ∃ g, IsLift f c e b g) : ∃ g, IsLift f c e a g := by
  classical
  have : Nonempty E := ⟨e⟩
  choose! g hg using h
  -- the lifts agree on their common domain
  set G : ℝ → E := fun u => g ((u + a) / 2) u with hG
  have hGb {u b : ℝ} (hu : 0 ≤ u) (hub : u ≤ b) (hb : b < a) : G u = g b u := by
    have h1 := hg ((u + a) / 2) (by linarith) (by linarith)
    have h2 := hg b (by linarith) hb
    rcases le_total b ((u + a) / 2) with h | h
    · have h1 := h1.mono h
      exact hf.eqOn_lift (hu.trans hub) (continuousOn_of_dist_le h1.2.2)
        (continuousOn_of_dist_le h2.2.2) (fun v hv => by rw [h1.2.1 v hv, h2.2.1 v hv])
        (h1.1.trans h2.1.symm) ⟨hu, hub⟩
    · have h2 := h2.mono h
      exact hf.eqOn_lift (by linarith) (continuousOn_of_dist_le h1.2.2)
        (continuousOn_of_dist_le h2.2.2) (fun v hv => by rw [h1.2.1 v hv, h2.2.1 v hv])
        (h1.1.trans h2.1.symm) ⟨hu, by linarith⟩
  have hGd : ∀ u ∈ Ico 0 a, ∀ v ∈ Ico 0 a, dist (G u) (G v) ≤ |u - v| := fun u hu v hv => by
    have hm : max u v < a := max_lt hu.2 hv.2
    rw [hGb hu.1 (le_max_left u v) hm, hGb hv.1 (le_max_right u v) hm]
    exact (hg _ (hu.1.trans (le_max_left _ _)) hm).2.2 u ⟨hu.1, le_max_left _ _⟩ v
      ⟨hv.1, le_max_right _ _⟩
  have hGc : ∀ u ∈ Ico 0 a, f (G u) = c u := fun u hu => by
    rw [hGb hu.1 le_rfl hu.2]; exact (hg u hu.1 hu.2).2.1 u ⟨hu.1, le_rfl⟩
  obtain ⟨y, hy⟩ := exists_tendsto_of_dist_le ha hGd
  have hev : ∀ᶠ u in 𝓝[<] a, u ∈ Ico 0 a := Ico_mem_nhdsLT ha
  have hfy : f y = c a := by
    refine tendsto_nhds_unique (((hf.isLocalHomeomorph.continuous.tendsto y).comp hy).congr' ?_)
      (((continuousOn_of_dist_le hc) a ⟨ha.le, haT⟩).mono_left (nhdsWithin_le_of_mem ?_))
    · filter_upwards [hev] with u hu using hGc u hu
    · filter_upwards [hev] with u hu using ⟨hu.1, hu.2.le.trans haT⟩
  have hdy : ∀ u ∈ Ico 0 a, dist (G u) y ≤ |u - a| := fun u hu => by
    refine le_of_tendsto_of_tendsto (tendsto_const_nhds.dist hy) (b := 𝓝[<] a)
      (g := fun v => |u - v|) ?_ (hev.mono fun v hv => hGd u hu v hv)
    exact ((continuous_const.sub continuous_id).abs.tendsto a).mono_left nhdsWithin_le_nhds
  have hlt {u : ℝ} (hu : u ∈ Icc 0 a) (h : u ≠ a) : u ∈ Ico 0 a := ⟨hu.1, hu.2.lt_of_ne h⟩
  refine ⟨Function.update G a y, ?_, fun u hu => ?_, fun u hu v hv => ?_⟩
  · rw [Function.update_of_ne ha.ne, hGb le_rfl le_rfl ha]; exact (hg 0 le_rfl ha).1
  · rcases eq_or_ne u a with rfl | h
    · rw [Function.update_self, hfy]
    · rw [Function.update_of_ne h]; exact hGc u (hlt hu h)
  · rcases eq_or_ne u a with rfl | h <;> rcases eq_or_ne v u with rfl | h'
    · simp
    · rw [Function.update_self, Function.update_of_ne h', dist_comm, abs_sub_comm]
      exact hdy v (hlt hv h')
    · simp
    · rcases eq_or_ne v a with rfl | h''
      · rw [Function.update_self, Function.update_of_ne h]; exact hdy u (hlt hu h)
      · rw [Function.update_of_ne h, Function.update_of_ne h'']
        exact hGd u (hlt hu h) v (hlt hv h'')

/-- **Lifts of curves of speed at most one** through a local isometry of a complete space
(D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Lemma 3.4.17). -/
theorem exists_lift [CompleteSpace E] (hf : IsMetricLocalIsometry f) (hT : 0 ≤ T)
    (hc : ∀ u ∈ Icc 0 T, ∀ v ∈ Icc 0 T, dist (c u) (c v) ≤ |u - v|) (he : f e = c 0) :
    ∃ g : ℝ → E, g 0 = e ∧ (∀ u ∈ Icc 0 T, f (g u) = c u) ∧
      ∀ u ∈ Icc 0 T, ∀ v ∈ Icc 0 T, dist (g u) (g v) ≤ |u - v| := by
  set S : Set ℝ := {a | a ∈ Icc 0 T ∧ ∃ g, IsLift f c e a g} with hS
  have h0 : (0 : ℝ) ∈ S := ⟨⟨le_rfl, hT⟩, fun _ => e, rfl, fun u hu => by
    rw [he, le_antisymm hu.2 hu.1], fun u _ v _ => by rw [dist_self]; exact abs_nonneg _⟩
  have hb : BddAbove S := ⟨T, fun a ha => ha.1.2⟩
  have hs0 : 0 ≤ sSup S := le_csSup hb h0
  have hsT : sSup S ≤ T := csSup_le ⟨0, h0⟩ fun a ha => ha.1.2
  have hs : ∃ g, IsLift f c e (sSup S) g := by
    rcases hs0.eq_or_lt with h | h
    · rw [← h]; exact h0.2
    · refine hf.exists_limit hc h hsT fun b _ hb' => ?_
      obtain ⟨a, ha, hba⟩ := exists_lt_of_lt_csSup ⟨0, h0⟩ hb'
      obtain ⟨g, hg⟩ := ha.2
      exact ⟨g, hg.mono hba.le⟩
  rcases hsT.eq_or_lt with h | h
  · rw [h] at hs; exact hs
  · obtain ⟨g, hg⟩ := hs
    obtain ⟨b, hb1, hb2, hb3⟩ := hf.exists_extend hc hs0 h hg
    exact absurd (le_csSup hb ⟨⟨hs0.trans hb1.le, hb2⟩, hb3⟩) (not_le.2 hb1)

/-! ### Sections over convex regions -/

/-- Over an open convex region there is a continuous section through every point. -/
theorem exists_section [CompleteSpace E] (hf : IsMetricLocalIsometry f) (hU : IsConvexRegion U)
    (e : E) (he : f e ∈ U) : ∃ s : U → E, Continuous s ∧ (∀ y, f (s y) = y) ∧ s ⟨f e, he⟩ = e := by
  choose τ hτ using fun y : U => hU.exists_isGeodesicSegment _ he _ y.2
  -- the lifts of the segments
  have key (y : U) : ∃ g : ℝ → E, g 0 = e ∧ (∀ u ∈ Icc (0 : ℝ) 1, f (g u) = τ y u) ∧
      ContinuousOn g (Icc 0 1) := by
    set L : ℝ := dist (f e) y + 1 with hL
    have hL0 : 0 < L := by positivity
    have hm {u : ℝ} (hu : u ∈ Icc 0 L) : u / L ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hu.1 hL0.le, (div_le_one hL0).2 hu.2⟩
    obtain ⟨g, g0, g1, g2⟩ := hf.exists_lift (c := fun u => τ y (u / L)) (e := e) hL0.le
      (fun u hu v hv => by
        rw [(hτ y).dist_eq _ (hm hu) _ (hm hv), ← sub_div, abs_div, abs_of_pos hL0,
          div_mul_eq_mul_div, div_le_iff₀ hL0]
        exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _))
      (by rw [zero_div, (hτ y).source])
    have hm' {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : u * L ∈ Icc 0 L :=
      ⟨mul_nonneg hu.1 hL0.le, mul_le_of_le_one_left hL0.le hu.2⟩
    refine ⟨fun u => g (u * L), by simp only [zero_mul, g0], fun u hu => ?_, ?_⟩
    · rw [g1 _ (hm' hu), mul_div_cancel_right₀ _ hL0.ne']
    · exact (continuousOn_of_dist_le g2).comp (by fun_prop) fun u hu => hm' hu
  choose g g0 g1 g2 using key
  let H : C(I × U, X) := ⟨fun q => τ q.2 q.1, by
    refine (continuous_prod_of_continuous_lipschitzWith (fun q : U × I => τ q.1 q.2) 1
      (fun y => (hτ y).continuousOn.comp_continuous continuous_subtype_val fun t => t.2)
      fun t => LipschitzWith.of_dist_le_mul fun y z => ?_).comp continuous_swap
    have := hU.dist_le _ he _ y.2 _ he _ z.2 _ _ (hτ y) (hτ z) t t.2
    rw [dist_self, mul_zero, zero_add] at this
    rw [NNReal.coe_one, one_mul]
    exact this.trans (mul_le_of_le_one_left dist_nonneg t.2.2)⟩
  have hcont : Continuous fun q : I × U => g q.2 q.1 :=
    hf.isLocalHomeomorph.continuous_lift (T2Space.isSeparatedMap f) H
      (funext fun q => g1 q.2 q.1 q.1.2)
      (by simp only [Set.Icc.coe_zero, g0, continuous_const])
      fun y => (g2 y).comp_continuous continuous_subtype_val fun t => t.2
  refine ⟨fun y => g y 1, hcont.comp (continuous_const.prodMk continuous_id :
    Continuous fun y : U => ((1 : I), y)),
    fun y => by rw [g1 y 1 ⟨zero_le_one, le_rfl⟩, (hτ y).target], ?_⟩
  have h1 := hf.eqOn_lift zero_le_one (g2 ⟨f e, he⟩) (continuousOn_const (c := e)) (fun u hu => by
    rw [g1 _ u hu]
    exact ((hτ ⟨f e, he⟩).dist_source_apply hu ▸ by simp : dist (f e) (τ ⟨f e, he⟩ u) = 0) |>
      dist_eq_zero.1 |>.symm) (g0 _)
  exact h1 ⟨zero_le_one, le_rfl⟩

/-- **Local isometries of complete spaces are covering maps** (D. Burago, Y. Burago, S. Ivanov,
*A Course in Metric Geometry*, 2001, Theorem 3.4.18, for spaces in which every point has a ball that
is a convex region). -/
theorem isCoveringMap [CompleteSpace E] (hf : IsMetricLocalIsometry f)
    (hloc : ∀ p : X, ∃ r > 0, IsConvexRegion (Metric.ball p r)) : IsCoveringMap f := by
  intro x
  obtain ⟨r, hr, hU⟩ := hloc x
  set V := Metric.ball x r with hV
  have hxV : x ∈ V := Metric.mem_ball_self hr
  have hVo : IsOpen V := Metric.isOpen_ball
  have hlh := hf.isLocalHomeomorph
  have : DiscreteTopology (f ⁻¹' {x}) :=
    (IsDiscrete.of_openPartialHomeomorph f subset_rfl fun e _ => by
      obtain ⟨φ, h1, h2⟩ := hlh e; exact ⟨φ, h1, h2.symm⟩).1
  rcases isEmpty_or_nonempty (f ⁻¹' {x}) with hemp | hne
  · refine .of_preimage_eq_empty _ (hVo.mem_nhds hxV) (eq_empty_iff_forall_notMem.2 fun e he => ?_)
    obtain ⟨s, -, hs, -⟩ := hf.exists_section hU e he
    exact hemp.false ⟨s ⟨x, hxV⟩, hs _⟩
  have hfe (e : f ⁻¹' {x}) : f e ∈ V := by rw [show f e = x from e.2]; exact hxV
  choose s hs hfs hse using fun e : f ⁻¹' {x} => hf.exists_section hU e (hfe e)
  have hsx (e : f ⁻¹' {x}) : s e ⟨x, hxV⟩ = e := by
    rw [← hse e]; congr 1; exact Subtype.ext (e.2 : f e = x).symm
  have hso (e : f ⁻¹' {x}) : IsOpenEmbedding (s e) :=
    hlh.isOpenEmbedding_of_comp (by
      rw [show f ∘ s e = Subtype.val from funext (hfs e)]; exact hVo.isOpenEmbedding_subtypeVal)
      (hs e)
  have hVc : PreconnectedSpace V := by
    refine isPreconnected_iff_preconnectedSpace.1 (isPreconnected_of_forall x fun y hy => ?_)
    obtain ⟨τ, hτ⟩ := hU.exists_isGeodesicSegment x hxV y hy
    refine ⟨τ '' Icc 0 1, ?_, ⟨0, ⟨le_rfl, zero_le_one⟩, hτ.source⟩,
      ⟨1, ⟨zero_le_one, le_rfl⟩, hτ.target⟩, isPreconnected_Icc.image _ hτ.continuousOn⟩
    rintro _ ⟨t, ht, rfl⟩
    exact hU.mem_of_between x hxV y hy _ (hτ.dist_add_dist ht)
  have heq {s₁ s₂ : V → E} (h₁ : Continuous s₁) (h₂ : Continuous s₂) (h₁' : ∀ y, f (s₁ y) = y)
      (h₂' : ∀ y, f (s₂ y) = y) (y : V) (hy : s₁ y = s₂ y) : s₁ = s₂ :=
    (T2Space.isSeparatedMap f).eq_of_comp_eq hlh.isLocallyInjective h₁ h₂
      (funext fun z => (h₁' z).trans (h₂' z).symm) y hy
  have : Nonempty E := ⟨(Classical.arbitrary (f ⁻¹' {x})).1⟩
  refine .of_trivialization (t := hVo.trivializationDiscrete (f := f) (fun e => range (s e)) V
    (fun e W hW => ⟨fun h => (h.preimage hlh.continuous).inter (hso e).isOpen_range, fun h => ?_⟩)
    (fun e => ?_) (fun e y hy => ⟨s e ⟨y, hy⟩, mem_range_self _, hfs e _⟩) (fun e e' h => ?_)
    fun e' he' => ?_) hxV
  · convert hlh.isOpenMap _ h
    refine subset_antisymm (fun y hy => ⟨s e ⟨y, hW hy⟩, ⟨?_, mem_range_self _⟩, hfs e _⟩)
      (by rintro _ ⟨a, ha, rfl⟩; exact ha.1)
    rwa [mem_preimage, hfs]
  · rintro _ ⟨y, rfl⟩ _ ⟨z, rfl⟩ h
    rw [hfs, hfs] at h
    rw [Subtype.ext h]
  · refine disjoint_left.2 ?_
    rintro _ ⟨y, rfl⟩ ⟨z, hz⟩
    have hzy : z = y := Subtype.ext (by rw [← hfs e' z, hz, hfs])
    subst hzy
    refine h (Subtype.ext ?_)
    rw [← hsx e, ← hsx e', heq (hs e') (hs e) (hfs e') (hfs e) z hz]
  · obtain ⟨s', h1, h2, h3⟩ := hf.exists_section hU e' he'
    refine mem_iUnion.2 ⟨⟨s' ⟨x, hxV⟩, h2 _⟩, ⟨f e', he'⟩, ?_⟩
    rw [heq (hs _) h1 (hfs _) h2 ⟨x, hxV⟩ (hsx _), h3]

end IsMetricLocalIsometry

/-- **A covering map from a nonempty path-connected space to a simply connected space is
bijective.** -/
theorem bijective_of_isCoveringMap {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    [PathConnectedSpace E] [SimplyConnectedSpace X] {f : E → X} (hf : IsCoveringMap f) :
    Function.Bijective f := by
  refine ⟨fun a b h => ?_, fun x => ?_⟩
  · let γ : Path a b := PathConnectedSpace.somePath a b
    let γ₀ : Path (f a) (f a) := (γ.map hf.continuous).cast rfl h
    have := hf.liftPath_apply_one_eq_of_homotopicRel (γ₀ := (γ₀ : C(I, X))) (γ₁ := .const I (f a))
      (SimplyConnectedSpace.paths_homotopic γ₀ (Path.refl _)) a γ₀.source rfl
    rw [hf.liftPath_const rfl] at this
    have h2 : (γ : C(I, E)) = hf.liftPath (γ₀ : C(I, X)) a γ₀.source :=
      (hf.eq_liftPath_iff' _).2 ⟨rfl, γ.source⟩
    rw [← h2] at this
    exact this.symm.trans γ.target
  · obtain ⟨a⟩ : Nonempty E := inferInstance
    let γ : Path (f a) x := PathConnectedSpace.somePath _ _
    obtain ⟨Γ, h1, -⟩ := hf.exists_path_lifts (γ : C(I, X)) a γ.source
    exact ⟨Γ 1, (congrFun h1 1).trans γ.target⟩

end TopComb.LengthSpaces
