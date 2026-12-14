module

public import VietorisThickening.Separable

@[expose] public section

/-!
# Local contractibility: Theorem 2 of arXiv:2206.08812

For a uniformly bounded cover `𝒰` of `X` by open sets, the Vietoris thickening `𝒱^m(𝒰)` is
locally contractible in the paper's sense (`theorem_2`): for every `μ` and `s > 0` there is
`0 < s' < s/2` such that the inclusion `B(μ; s') ↪ B(μ; s)` is nullhomotopic.

The proof is the paper's. Let `supp μ = {y₁, …, y_k} ⊆ U ∈ 𝒰`, and let `ε > 0` be so small that
`Y₂ = ⋃ B(yᵢ, 2ε) ⊆ U`; put `Y₁ = ⋃ B(yᵢ, ε)`. A cutoff `φ : X → [0, 1]`, `1/ε`-Lipschitz, equal to
`1` on `Y₁` and to `0` off `Y₂` (`exists_cutoff_of_ball_subset`), pumps every law `ν` near `μ` into
`M_{Y₂}`, and moves it by at most `(1 − ν(Y₁)) D` (`dist_pump_le_mass`), where `D` bounds the
diameters of the sets of the cover. The first homotopy is `(1 − t) ν + t pump(ν)`, the second the
straight line `(1 − t) pump(ν) + t μ` inside `M_U`. The cutoff is `min(1, d(x, X ∖ Y₂)/ε)`; the
paper uses `d(x, X ∖ Y₂)/(d(x, Y₁) + d(x, X ∖ Y₂))`, which has the same properties.
-/

noncomputable section

open Set Metric TopComb TopComb.FiniteProbability unitInterval

namespace VietorisThickening

variable {X : Type*} [MetricSpace X]

/-- Two maps into a set of a thickening `K^m` are homotopic there when their linear homotopy stays
in it. -/
theorem homotopic_of_mix_thickening {S' : Type*} [SetLike S' (Finset X)] {K : S'} {Z : Type*}
    [TopologicalSpace Z] {S : Set (ComplexThickening K)} (f g : C(Z, S))
    (hK : ∀ z (t : I), (mix t (f z).1.1 (g z).1.1).weights.support ∈ K)
    (hS : ∀ z (t : I), (⟨mix t (f z).1.1 (g z).1.1, hK z t⟩ : ComplexThickening K) ∈ S) :
    f.Homotopic g := by
  have hc : Continuous fun q : I × Z => mix q.1 (f q.2).1.1 (g q.2).1.1 := by
    have h1 : Continuous fun q : I × Z => (q.1, (f q.2).1.1, (g q.2).1.1) :=
      continuous_fst.prodMk
        ((continuous_subtype_val.comp (continuous_subtype_val.comp
          (f.continuous.comp continuous_snd))).prodMk
        (continuous_subtype_val.comp (continuous_subtype_val.comp
          (g.continuous.comp continuous_snd))))
    have h2 := (FiniteProbability.continuous_mix (X := X)).comp h1
    exact h2
  exact ⟨{ toFun := fun q => ⟨⟨mix q.1 (f q.2).1.1 (g q.2).1.1, hK q.2 q.1⟩, hS q.2 q.1⟩
           continuous_toFun := (hc.subtype_mk _).subtype_mk _
           map_zero_left := fun z => by
             refine Subtype.ext (Subtype.ext ?_)
             exact mix_zero _ _
           map_one_left := fun z => by
             refine Subtype.ext (Subtype.ext ?_)
             exact mix_one _ _ }⟩

/-- A cutoff `φ : X → [0, 1]` with `φ = 1` on `Y₁`, `φ ≠ 0` only on `Y₂`, `1/ε`-Lipschitz, when the
`ε`-ball around every point of `Y₁` lies in `Y₂`. -/
theorem exists_cutoff_of_ball_subset {Y₁ Y₂ : Set X} {ε : ℝ} (hε : 0 < ε)
    (h : ∀ x ∈ Y₁, ball x ε ⊆ Y₂) :
    ∃ φ : X → ℝ, (∀ x, 0 ≤ φ x) ∧ (∀ x, φ x ≤ 1) ∧ (∀ x y, φ x ≤ φ y + 1 / ε * dist x y) ∧
      (∀ x ∈ Y₁, φ x = 1) ∧ ∀ x, φ x ≠ 0 → x ∈ Y₂ := by
  by_cases hc : (Y₂ᶜ).Nonempty
  · refine ⟨fun x => min 1 (infDist x Y₂ᶜ / ε), fun x => le_min zero_le_one
      (div_nonneg infDist_nonneg hε.le),
      fun x => min_le_left _ _, fun x y => ?_, fun x hx => ?_, fun x hx => ?_⟩
    · have h1 : infDist x Y₂ᶜ / ε ≤ infDist y Y₂ᶜ / ε + 1 / ε * dist x y := by
        calc infDist x Y₂ᶜ / ε ≤ (infDist y Y₂ᶜ + dist x y) / ε := by
              gcongr; exact infDist_le_infDist_add_dist
          _ = infDist y Y₂ᶜ / ε + 1 / ε * dist x y := by ring
      calc min 1 (infDist x Y₂ᶜ / ε) ≤ min (1 + 1 / ε * dist x y)
            (infDist y Y₂ᶜ / ε + 1 / ε * dist x y) :=
          min_le_min (by have : 0 ≤ 1 / ε * dist x y := by positivity
                         linarith) h1
        _ = min 1 (infDist y Y₂ᶜ / ε) + 1 / ε * dist x y := min_add_add_right _ _ _
    · refine min_eq_left ?_
      rw [le_div_iff₀ hε, one_mul]
      exact (le_infDist hc).mpr fun y hy => not_lt.mp fun hlt => hy (h x hx (mem_ball.mpr
        (by rw [dist_comm]; exact hlt)))
    · by_contra hx2
      exact hx (by simp [infDist_zero_of_mem (show x ∈ Y₂ᶜ from hx2)])
  · refine ⟨fun _ => 1, fun _ => zero_le_one, fun _ => le_rfl, fun x y => ?_, fun _ _ => rfl,
      fun x _ => ?_⟩
    · have : 0 ≤ 1 / ε * dist x y := by positivity
      linarith
    · by_contra hx
      exact hc ⟨x, hx⟩

namespace FiniteProbability

/-- The diagonal partial plan of a sub-law `w` of both `μ` and `ν`. -/
def PartialCoupling.diagOf {μ ν : FiniteProbability X} (w : X →₀ ℝ) (hw0 : ∀ x, 0 ≤ w x)
    (hμ : ∀ x, w x ≤ μ.weights x) (hν : ∀ x, w x ≤ ν.weights x) : PartialCoupling μ ν where
  weights := w.mapDomain fun x => (x, x)
  nonneg p := by
    by_cases hp : p ∈ Set.range fun x : X => (x, x)
    · obtain ⟨x, rfl⟩ := hp
      rw [Finsupp.mapDomain_apply_of_injective (fun a b h => congrArg Prod.fst h)]
      exact hw0 x
    · simp [Finsupp.mapDomain_of_notMem_range _ _ hp]
  fst_le x := by
    have : (w.mapDomain fun x => (x, x)).mapDomain Prod.fst = w := by
      rw [← Finsupp.mapDomain_comp]; exact Finsupp.mapDomain_id
    rw [this]; exact hμ x
  snd_le x := by
    have : (w.mapDomain fun x => (x, x)).mapDomain Prod.snd = w := by
      rw [← Finsupp.mapDomain_comp]; exact Finsupp.mapDomain_id
    rw [this]; exact hν x

omit [MetricSpace X] in
theorem PartialCoupling.mass_diagOf {μ ν : FiniteProbability X} (w : X →₀ ℝ) (hw0 hμ hν) :
    (PartialCoupling.diagOf (μ := μ) (ν := ν) w hw0 hμ hν).mass = w.sum fun _ t => t := by
  simp [PartialCoupling.mass, PartialCoupling.diagOf, Finsupp.sum_mapDomain_index]

theorem PartialCoupling.cost_diagOf {μ ν : FiniteProbability X} (w : X →₀ ℝ) (hw0 hμ hν) :
    (PartialCoupling.diagOf (μ := μ) (ν := ν) w hw0 hμ hν).cost = 0 := by
  simp [PartialCoupling.cost, PartialCoupling.diagOf, Finsupp.sum_mapDomain_index, add_mul]

/-- Pumping along a cutoff equal to `1` on `Y` moves a law by at most `(1 − ν(Y)) D`, where `D`
bounds the distances within its support. -/
theorem dist_pump_le_mass {φ : X → ℝ} (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1) {Y : Set X}
    (hφY : ∀ x ∈ Y, φ x = 1) {ν : FiniteProbability X} (ha : 0 < linearExt φ ν) {D : ℝ}
    (hD0 : 0 ≤ D) (hD : ∀ x ∈ ν.weights.support, ∀ y ∈ ν.weights.support, dist x y ≤ D) :
    dist (pump φ hφ0 ν) ν ≤ (1 - mass ν Y) * D := by
  classical
  set a := linearExt φ ν
  have ha1 : a ≤ 1 := by
    calc a ≤ linearExt (fun _ => (1 : ℝ)) ν := linearExt_mono ν fun x _ => hφ1 x
      _ = 1 := linearExt_const 1 ν
  let w : X →₀ ℝ := Finsupp.onFinset ν.weights.support (fun x => ν.weights x * min (φ x / a) 1)
    (fun x hx => Finsupp.mem_support_iff.mpr fun h0 => hx (by simp [h0]))
  have hw : ∀ x, w x = ν.weights x * min (φ x / a) 1 := fun x => rfl
  have hw0 : ∀ x, 0 ≤ w x := fun x => by
    rw [hw]; exact mul_nonneg (ν.nonneg x) (le_min (div_nonneg (hφ0 x) ha.le) zero_le_one)
  have hwf : ∀ x, w x ≤ (pump φ hφ0 ν).weights x := fun x => by
    rw [hw, pump_weights ha, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) (ν.nonneg x)
  have hwν : ∀ x, w x ≤ ν.weights x := fun x => by
    rw [hw]
    exact mul_le_of_le_one_right (ν.nonneg x) (min_le_right _ _)
  set c := PartialCoupling.diagOf w hw0 hwf hwν
  have hmass : mass ν Y ≤ c.mass := by
    rw [PartialCoupling.mass_diagOf, mass, linearExt_eq_sum,
      Finsupp.onFinset_sum _ (fun _ => rfl)]
    refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (ν.nonneg x)
    by_cases hx : x ∈ Y
    · rw [indicator_of_mem hx, Pi.one_apply, hφY x hx]
      exact le_min ((le_div_iff₀ ha).mpr (by linarith)) le_rfl
    · rw [indicator_of_notMem hx]
      exact le_min (div_nonneg (hφ0 x) ha.le) zero_le_one
  have hD' : ∀ x ∈ (pump φ hφ0 ν).weights.support, ∀ y ∈ ν.weights.support, dist x y ≤ D :=
    fun x hx y hy => hD x (support_pump_subset ν hx) y hy
  have h := dist_le_cost_add_mul c hD'
  rw [PartialCoupling.cost_diagOf, zero_add] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith) hD0)

end FiniteProbability

open FiniteProbability

variable {ι : Type*} {U : ι → Set X} {hU : ⋃ i, U i = univ}

/-- **Theorem 2.** For a uniformly bounded cover `𝒰` of `X` by open sets, `𝒱^m(𝒰)` is locally
contractible: for every `μ` and `s > 0` there is `0 < s' < s/2` such that the inclusion of the ball
`B(μ; s')` into `B(μ; s)` is nullhomotopic. -/
theorem theorem_2 (hUo : ∀ i, IsOpen (U i)) (hb : UniformlyBounded U) (μ : Thickening U hU)
    {s : ℝ} (hs : 0 < s) :
    ∃ s' : ℝ, 0 < s' ∧ s' < s / 2 ∧ ∃ h : ball μ s' ⊆ ball μ s,
      (ContinuousMap.inclusion h).Nullhomotopic := by
  obtain ⟨-, j, hj⟩ := μ.2
  obtain ⟨D, hD⟩ := hb
  set S := μ.1.weights.support
  obtain ⟨ε₀, hε₀, hsep⟩ := exists_pos_sep S (hUo j)
  set ε := ε₀ / 3 with hεdef
  have hε : 0 < ε := by positivity
  set Y₁ := ⋃ x ∈ S, ball x ε
  set Y₂ := ⋃ x ∈ S, ball x (2 * ε)
  have hY₂ : Y₂ ⊆ U j := fun z hz => by
    obtain ⟨x, hx, hz⟩ := mem_iUnion₂.mp hz
    by_contra hzU
    have := hsep x hx (hj hx) z hzU
    rw [mem_ball, dist_comm] at hz
    linarith [hεdef]
  have hball : ∀ x ∈ Y₁, ball x ε ⊆ Y₂ := fun x hx z hz => by
    obtain ⟨y, hy, hx⟩ := mem_iUnion₂.mp hx
    refine mem_iUnion₂.mpr ⟨y, hy, ?_⟩
    rw [mem_ball] at hx hz ⊢
    linarith [dist_triangle z x y]
  obtain ⟨φ, hφ0, hφ1, hφL, hφY₁, hφY₂⟩ := exists_cutoff_of_ball_subset hε hball
  obtain ⟨x₀, hx₀⟩ := μ.1.support_nonempty
  have hD0 : 0 ≤ D := dist_nonneg.trans (hD j x₀ (hj hx₀) x₀ (hj hx₀))
  -- the parameters
  set D' := D + 1
  have hD' : 0 < D' := by positivity
  set δ := min (1 / 2) (s / (4 * D'))
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδD : δ * D ≤ s / 4 := by
    calc δ * D ≤ s / (4 * D') * D' := mul_le_mul (min_le_right _ _) (by linarith) hD0
          (by positivity)
      _ = s / 4 := by field_simp
  set s' := min (s / 4) (δ * ε / 2)
  have hs'0 : 0 < s' := lt_min (by positivity) (by positivity)
  have hs's : s' < s / 2 := (min_le_left _ _).trans_lt (by linarith)
  have hs'δ : s' < δ * ε := (min_le_right _ _).trans_lt (by nlinarith)
  have hsub : ball μ s' ⊆ ball μ s := ball_subset_ball (by linarith)
  refine ⟨s', hs'0, hs's, hsub, ?_⟩
  -- every law near `μ` gives `Y₁` mass more than `1 − δ`
  have hμY₁ : mass μ.1 Y₁ = 1 :=
    mass_of_subset fun x hx => mem_iUnion₂.mpr ⟨x, hx, mem_ball_self hε⟩
  have hsepY₁ : ∀ x ∈ μ.1.weights.support, x ∈ Y₁ → ∀ y ∉ Y₁, ε ≤ dist x y :=
    fun x hx _ y hy => not_lt.mp fun hlt => hy (mem_iUnion₂.mpr ⟨x, hx, by
      rw [mem_ball, dist_comm]; exact hlt⟩)
  have hmass : ∀ ν : ball μ s', 1 - δ < mass ν.1.1 Y₁ := fun ν => by
    refine lt_mass_of_dist_lt hε hsepY₁ ?_
    rw [hμY₁, sub_sub_cancel, dist_comm]
    exact (mem_ball.mp ν.2).trans hs'δ
  have hpos : ∀ ν : ball μ s', 0 < linearExt φ ν.1.1 := fun ν => by
    have h1 : mass ν.1.1 Y₁ ≤ linearExt φ ν.1.1 := linearExt_mono _ fun x _ => by
      by_cases hx : x ∈ Y₁
      · rw [indicator_of_mem hx, Pi.one_apply, hφY₁ x hx]
      · rw [indicator_of_notMem hx]; exact hφ0 x
    have := hmass ν
    have : δ ≤ 1 / 2 := min_le_left _ _
    linarith
  -- the supports of laws of the thickening lie in a set of the cover
  have hDν : ∀ ν : Thickening U hU, ∀ x ∈ ν.1.weights.support, ∀ y ∈ ν.1.weights.support,
      dist x y ≤ D := fun ν x hx y hy => by
    obtain ⟨-, k, hk⟩ := ν.2
    exact hD k x (hk hx) y (hk hy)
  have hφD : ∀ x y, φ x ≠ 0 → φ y ≠ 0 → dist x y ≤ D := fun x y hx hy =>
    hD j x (hY₂ (hφY₂ x hx)) y (hY₂ (hφY₂ y hy))
  have hcont := continuousOn_pump (hφ := hφ0) hφ1 hφL (by positivity) hφD hD0
  -- the pump moves laws near `μ` by at most `δ D ≤ s/4`
  have hmove : ∀ ν : ball μ s', dist (pump φ hφ0 ν.1.1) ν.1.1 ≤ s / 4 := fun ν =>
    (dist_pump_le_mass hφ0 hφ1 hφY₁ (hpos ν) hD0 (hDν ν.1)).trans
      ((mul_le_mul_of_nonneg_right (by linarith [hmass ν]) hD0).trans hδD)
  have hface : ∀ ν : ball μ s', (pump φ hφ0 ν.1.1).weights.support ∈ vietorisComplex U hU :=
    fun ν => mem_thick_of_support_subset (hU := hU) ν.1.2 (support_pump_subset ν.1.1)
  have hpumpball : ∀ ν : ball μ s',
      (⟨pump φ hφ0 ν.1.1, hface ν⟩ : Thickening U hU) ∈ ball μ s := fun ν => by
    rw [mem_ball]
    change dist (pump φ hφ0 ν.1.1) μ.1 < s
    calc dist (pump φ hφ0 ν.1.1) μ.1 ≤ dist (pump φ hφ0 ν.1.1) ν.1.1 + dist ν.1.1 μ.1 :=
          dist_triangle _ _ _
      _ < s / 4 + s / 4 := add_lt_add_of_le_of_lt (hmove ν)
          ((mem_ball.mp ν.2).trans_le (min_le_left _ _))
      _ < s := by linarith
  have hgc : Continuous fun ν : ball μ s' =>
      (⟨⟨pump φ hφ0 ν.1.1, hface ν⟩, hpumpball ν⟩ : ball μ s) := by
    refine (Continuous.subtype_mk ?_ _).subtype_mk _
    exact hcont.comp_continuous (continuous_subtype_val.comp continuous_subtype_val) hpos
  let g : C(ball μ s', ball μ s) := ⟨_, hgc⟩
  have h1 : (ContinuousMap.inclusion hsub).Homotopic g := by
    refine homotopic_of_mix_thickening _ _ (fun ν t => mem_thick_of_support_subset (hU := hU) ν.1.2
      (support_mix_pump_subset (U := univ) (μ := ν.1.1) (ν := pump φ hφ0 ν.1.1)
        (fun x hx => ⟨support_pump_subset (hφ := hφ0) _ hx, mem_univ _⟩) t)) fun ν t => ?_
    rw [mem_ball]
    change dist (mix t ν.1.1 (pump φ hφ0 ν.1.1)) μ.1 < s
    calc dist (mix t ν.1.1 (pump φ hφ0 ν.1.1)) μ.1
        ≤ dist (mix t ν.1.1 (pump φ hφ0 ν.1.1)) ν.1.1 + dist ν.1.1 μ.1 := dist_triangle _ _ _
      _ ≤ dist ν.1.1 (pump φ hφ0 ν.1.1) + s' := by
          refine add_le_add ?_ (mem_ball.mp ν.2).le
          have := dist_mix_le_abs_sub t 0 ν.1.1 (pump φ hφ0 ν.1.1)
          rw [mix_zero, Set.Icc.coe_zero, sub_zero, abs_of_nonneg t.2.1] at this
          exact this.trans (mul_le_of_le_one_left dist_nonneg t.2.2)
      _ ≤ s / 4 + s / 4 := by
          rw [dist_comm]; exact add_le_add (hmove ν) (min_le_left _ _)
      _ < s := by linarith
  have hμball : μ ∈ ball μ s := mem_ball_self hs
  have h2 : g.Homotopic (ContinuousMap.const _ ⟨μ, hμball⟩) := by
    refine homotopic_of_mix_thickening _ _ (fun ν t => ⟨(mix t _ _).support_nonempty, j,
      (support_mix_subset t _ _).trans (union_subset
        (fun x hx => hY₂ (hφY₂ x (ne_zero_of_mem_support_pump (hφ := hφ0) (hpos ν) hx)))
        hj)⟩) fun ν t => ?_
    rw [mem_ball]
    change dist (mix t (pump φ hφ0 ν.1.1) μ.1) μ.1 < s
    have h := dist_mix_le_abs_sub t 1 (pump φ hφ0 ν.1.1) μ.1
    rw [mix_one] at h
    have ht : |(t : ℝ) - ((1 : I) : ℝ)| ≤ 1 := by
      rw [Set.Icc.coe_one, abs_le]; constructor <;> linarith [t.2.1, t.2.2]
    have hd : dist (pump φ hφ0 ν.1.1) μ.1 < s := hpumpball ν
    calc dist (mix t (pump φ hφ0 ν.1.1) μ.1) μ.1
        ≤ |(t : ℝ) - ((1 : I) : ℝ)| * dist (pump φ hφ0 ν.1.1) μ.1 := h
      _ ≤ 1 * dist (pump φ hφ0 ν.1.1) μ.1 := mul_le_mul_of_nonneg_right ht dist_nonneg
      _ < s := by rw [one_mul]; exact hd
  exact ⟨_, h1.trans h2⟩

end VietorisThickening
