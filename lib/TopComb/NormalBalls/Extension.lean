module

public import TopComb.NormalBalls.Geodesics
import Mathlib.Order.Zorn
import Mathlib.Tactic.Linarith

/-!
# Extension of geodesics

A geodesic is a curve that is locally a shortest path; geodesics are parametrized by arc length.

* `IsExtendibleBeyond γ a`: the geodesic `γ` on `[0, a]` is the restriction of a geodesic on
  `[0, b]` for some `b > a`.
* `IsGeodesicallyComplete X`: the space is complete and every geodesic is extendible beyond its end.
* `IsLocalGeodesicOn.exists_extend_Icc`: in a complete space of curvature bounded above every
  geodesic on `[0, a)` has an extension to `[0, a]`.
* `exists_isLocalGeodesicOn_univ`: **in a geodesically complete space of curvature bounded above
  every geodesic is the restriction of a geodesic that is defined on `ℝ`.**
* `IsNormalBall.exists_isShortestOn_extension`: in such a space every geodesic that starts at `p`
  extends to a shortest path that reaches the boundary of a given normal ball around `p`.
* `eventually_contractibleSpace_ball_diff`: **if some geodesic that ends in `p` is not extendible
  beyond `p`, then all sufficiently small punctured balls around `p` are contractible.**

The source is D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001),
Definitions 9.1.24 and 9.1.29, Propositions 9.1.25 and 9.1.28 and Corollary 9.1.30.
-/

@[expose] public section

open Real Set Filter Metric TauCeti TopComb.LengthSpaces
open scoped Topology

namespace TopComb.NormalBalls

variable {X : Type*} [MetricSpace X] {κ : ℝ} {p : X} {γ σ : ℝ → X} {a : ℝ} {s : Set ℝ}

/-! ### Definitions -/

/-- The geodesic `γ` on `[0, a]` is **extendible beyond `γ a`**: it is the restriction of a geodesic
on `[0, b]` for some `b > a` (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001,
Definition 9.1.24). -/
def IsExtendibleBeyond (γ : ℝ → X) (a : ℝ) : Prop :=
  ∃ b > a, ∃ σ : ℝ → X, IsLocalGeodesicOn σ (Icc 0 b) ∧ EqOn σ γ (Icc 0 a)

/-- A **geodesically complete space**: a complete metric space in which every geodesic on an
interval `[0, a]`, `a > 0`, is extendible beyond its end (D. Burago, Y. Burago, S. Ivanov, *A Course
in Metric Geometry*, 2001, Definition 9.1.29). Reversing the parameter gives extensions beyond the
beginning. -/
class IsGeodesicallyComplete (X : Type*) [MetricSpace X] : Prop extends CompleteSpace X where
  /-- Every geodesic is extendible beyond its end. -/
  isExtendibleBeyond {γ : ℝ → X} {a : ℝ} (ha : 0 < a) (hγ : IsLocalGeodesicOn γ (Icc 0 a)) :
    IsExtendibleBeyond γ a

/-! ### Geodesics that are defined piece by piece -/

/-- A curve that agrees near each parameter with a geodesic is a geodesic. -/
theorem IsLocalGeodesicOn.of_locally (h : ∀ t ∈ s, ∃ (τ : ℝ → X) (s' : Set ℝ),
    IsLocalGeodesicOn τ s' ∧ ∃ V ∈ 𝓝 t, s ∩ V ⊆ s' ∧ EqOn γ τ (s ∩ V)) :
    IsLocalGeodesicOn γ s := by
  intro t ht
  obtain ⟨τ, s', hτ, V, hV, hVs, hE⟩ := h t ht
  obtain ⟨ε, hε, h1⟩ := hτ t (hVs ⟨ht, mem_of_mem_nhds hV⟩)
  obtain ⟨δ, hδ, h2⟩ := Metric.mem_nhds_iff.1 hV
  have key {u : ℝ} (hu : u ∈ s ∩ ball t (min ε δ)) : u ∈ s' ∩ ball t ε ∧ γ u = τ u := by
    have hu' : u ∈ s ∩ V := ⟨hu.1, h2 (ball_subset_ball (min_le_right _ _) hu.2)⟩
    exact ⟨⟨hVs hu', ball_subset_ball (min_le_left _ _) hu.2⟩, hE hu'⟩
  refine ⟨min ε δ, lt_min hε hδ, fun u hu v hv => ?_⟩
  rw [(key hu).2, (key hv).2]
  exact h1 u (key hu).1 v (key hv).1

/-- A geodesic with the reversed parameter is a geodesic. -/
theorem IsLocalGeodesicOn.comp_sub_left (h : IsLocalGeodesicOn γ s) (u : ℝ) {t : Set ℝ}
    (ht : ∀ w ∈ t, u - w ∈ s) : IsLocalGeodesicOn (fun w => γ (u - w)) t := by
  intro w hw
  obtain ⟨ε, hε, h'⟩ := h _ (ht w hw)
  refine ⟨ε, hε, fun a ha b hb => ?_⟩
  have hb' {c : ℝ} (hc : c ∈ t ∩ ball w ε) : u - c ∈ s ∩ ball (u - w) ε :=
    ⟨ht c hc.1, by rw [mem_ball, dist_sub_left]; exact hc.2⟩
  rw [h' _ (hb' ha) _ (hb' hb), sub_sub_sub_cancel_left, abs_sub_comm]

/-! ### The end point of a geodesic -/

/-- A curve that is shortest on `[c, a)` and continuous at `a` is shortest on `[c, a]`. -/
theorem IsShortestOn.of_tendsto {c : ℝ} (hγ : IsShortestOn γ (Ico c a))
    (h : Tendsto γ (𝓝[<] a) (𝓝 (γ a))) : IsShortestOn γ (Icc c a) := by
  have key {u : ℝ} (hu : u ∈ Ico c a) : dist (γ u) (γ a) = |u - a| := by
    have h1 : Tendsto (fun v => dist (γ u) (γ v)) (𝓝[<] a) (𝓝 (dist (γ u) (γ a))) :=
      tendsto_const_nhds.dist h
    have h2 : Tendsto (fun v => |u - v|) (𝓝[<] a) (𝓝 |u - a|) :=
      ((tendsto_const_nhds.sub tendsto_id).abs).mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique (h1.congr' ?_) h2
    filter_upwards [Ico_mem_nhdsLT (hu.1.trans_lt hu.2)] with v hv using hγ u hu v hv
  intro u hu v hv
  rcases hu.2.eq_or_lt with rfl | hu'
  · rcases hv.2.eq_or_lt with rfl | hv'
    · simp
    · rw [dist_comm, abs_sub_comm]; exact key ⟨hv.1, hv'⟩
  · rcases hv.2.eq_or_lt with rfl | hv'
    · exact key ⟨hu.1, hu'⟩
    · exact hγ u ⟨hu.1, hu'⟩ v ⟨hv.1, hv'⟩

/-- **Geodesics on `[0, a)` extend to `[0, a]`** in a complete space of curvature bounded above. -/
theorem IsLocalGeodesicOn.exists_extend_Icc [CompleteSpace X] [CurvatureBoundedAbove X]
    (ha : 0 < a) (hγ : IsLocalGeodesicOn γ (Ico 0 a)) :
    ∃ σ : ℝ → X, IsLocalGeodesicOn σ (Icc 0 a) ∧ EqOn σ γ (Ico 0 a) := by
  obtain ⟨y, hy⟩ := exists_tendsto_of_dist_le ha
    (fun u hu v hv => IsLocalGeodesicOn.dist_le hγ ordConnected_Ico hu hv)
  have hE : EqOn (Function.update γ a y) γ (Iio a) := fun t ht =>
    Function.update_of_ne (ne_of_lt ht) _ _
  refine ⟨Function.update γ a y, IsLocalGeodesicOn.of_locally fun t ht => ?_,
    hE.mono fun t ht => ht.2⟩
  rcases ht.2.lt_or_eq with hta | rfl
  · exact ⟨γ, _, hγ, Iio a, Iio_mem_nhds hta, fun u hu => ⟨hu.1.1, hu.2⟩, fun u hu => hE hu.2⟩
  · obtain ⟨κ, r, hr, -⟩ := CurvatureBoundedAbove.exists_isNormalBall y univ_mem
    obtain ⟨c, hc, hcV⟩ : ∃ c ∈ Ico 0 t, Ico c t ⊆ γ ⁻¹' ball y r := by
      obtain ⟨c, hc, hcV⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 (hy (ball_mem_nhds y hr.pos))
      refine ⟨max 0 ((c + t) / 2), ⟨le_max_left _ _, max_lt ha (by linarith [mem_Iio.1 hc])⟩,
        fun u hu => hcV ⟨?_, hu.2⟩⟩
      linarith [mem_Iio.1 hc, (le_max_right 0 ((c + t) / 2)).trans hu.1]
    have h1 : IsShortestOn γ (Ico c t) := hr.isNormalRegion.isShortestOn_of_isLocalGeodesicOn
      ordConnected_Ico (hγ.mono (Ico_subset_Ico_left hc.1)) hcV
    have h2 : IsShortestOn (Function.update γ t y) (Icc c t) := by
      refine IsShortestOn.of_tendsto (fun u hu v hv => ?_) ?_
      · rw [hE hu.2, hE hv.2]; exact h1 u hu v hv
      · rw [Function.update_self]
        refine hy.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with u hu using (hE hu).symm
    exact ⟨_, _, h2.isLocalGeodesicOn, Ioi c, Ioi_mem_nhds hc.2,
      fun u hu => ⟨(mem_Ioi.1 hu.2).le, hu.1.2⟩, fun _ _ => rfl⟩

/-! ### Extension to a ray and to a line -/

section Complete

variable [IsGeodesicallyComplete X] [CurvatureBoundedAbove X]

/-- The extensions of a geodesic on `[0, a]` to intervals `[0, b)` with `a < b ≤ ∞`. -/
private structure Ext (γ : ℝ → X) (a : ℝ) where
  dom : Set ℝ
  toFun : ℝ → X
  subset : dom ⊆ Ici 0
  isOpen : ∀ t ∈ dom, ∃ ε > 0, Icc 0 (t + ε) ⊆ dom
  isGeod : IsLocalGeodesicOn toFun dom
  Icc_subset : Icc 0 a ⊆ dom
  eqOn : EqOn toFun γ (Icc 0 a)

private theorem exists_ray (ha : 0 < a) (hγ : IsLocalGeodesicOn γ (Icc 0 a)) :
    ∃ σ : ℝ → X, IsLocalGeodesicOn σ (Ici 0) ∧ EqOn σ γ (Icc 0 a) := by
  classical
  -- an extension to `[0, b]` gives an extension to `[0, b)`
  have ofIcc {b : ℝ} {τ : ℝ → X} (hb : a < b) (hτ : IsLocalGeodesicOn τ (Icc 0 b))
      (hE : EqOn τ γ (Icc 0 a)) : ∃ e : Ext γ a, e.dom = Ico 0 b ∧ e.toFun = τ :=
    ⟨⟨Ico 0 b, τ, fun t ht => ht.1, fun t ht => ⟨(b - t) / 2, by linarith [ht.2], fun u hu =>
      ⟨hu.1, by linarith [hu.2, ht.2]⟩⟩, hτ.mono Ico_subset_Icc_self,
      fun t ht => ⟨ht.1, ht.2.trans_lt hb⟩, hE⟩, rfl, rfl⟩
  let r : Ext γ a → Ext γ a → Prop := fun e f => e.dom ⊆ f.dom ∧ EqOn f.toFun e.toFun e.dom
  have hrefl : ∀ e, r e e := fun e => ⟨subset_rfl, eqOn_refl _ _⟩
  obtain ⟨m, hm⟩ : ∃ m, ∀ e, r m e → r e m := by
    refine exists_maximal_of_chains_bounded (fun c hc => ?_)
      fun h1 h2 => ⟨h1.1.trans h2.1, (h2.2.mono h1.1).trans h1.2⟩
    rcases c.eq_empty_or_nonempty with rfl | ⟨e₀, he₀⟩
    · obtain ⟨b, hb, τ, hτ, hE⟩ := IsGeodesicallyComplete.isExtendibleBeyond ha hγ
      obtain ⟨e, -⟩ := ofIcc hb hτ hE
      exact ⟨e, fun _ h => absurd h (notMem_empty _)⟩
    let S : Set ℝ := ⋃ e ∈ c, e.dom
    let τ : ℝ → X := fun t => if h : ∃ e ∈ c, t ∈ e.dom then h.choose.toFun t else γ 0
    have hτ {e : Ext γ a} (he : e ∈ c) : EqOn τ e.toFun e.dom := fun t ht => by
      have h : ∃ e ∈ c, t ∈ e.dom := ⟨e, he, ht⟩
      have h1 : τ t = h.choose.toFun t := dite_eq_left h
      rw [h1]
      rcases eq_or_ne h.choose e with h2 | h2
      · rw [h2]
      rcases hc h.choose_spec.1 he h2 with h3 | h3
      · exact (h3.2 h.choose_spec.2).symm
      · exact h3.2 ht
    refine ⟨⟨S, τ, ?_, ?_, IsLocalGeodesicOn.of_locally fun t ht => ?_, ?_, ?_⟩, fun e he =>
      ⟨fun t ht => mem_iUnion₂.2 ⟨e, he, ht⟩, hτ he⟩⟩
    · exact iUnion₂_subset fun e _ => e.subset
    · intro t ht
      obtain ⟨e, he, hte⟩ := mem_iUnion₂.1 ht
      obtain ⟨ε, hε, h⟩ := e.isOpen t hte
      exact ⟨ε, hε, h.trans fun u hu => mem_iUnion₂.2 ⟨e, he, hu⟩⟩
    · obtain ⟨e, he, hte⟩ := mem_iUnion₂.1 ht
      obtain ⟨ε, hε, h⟩ := e.isOpen t hte
      have hsub : S ∩ Iio (t + ε) ⊆ e.dom := fun u hu => h ⟨by
        obtain ⟨f, -, hf⟩ := mem_iUnion₂.1 hu.1
        exact f.subset hf, (mem_Iio.1 hu.2).le⟩
      exact ⟨e.toFun, e.dom, e.isGeod, Iio (t + ε), Iio_mem_nhds (by linarith), hsub,
        (hτ he).mono hsub⟩
    · exact fun t ht => mem_iUnion₂.2 ⟨e₀, he₀, e₀.Icc_subset ht⟩
    · exact ((hτ he₀).mono e₀.Icc_subset).trans e₀.eqOn
  have down {t u : ℝ} (ht : t ∈ m.dom) (hu : 0 ≤ u) (hut : u ≤ t) : u ∈ m.dom := by
    obtain ⟨ε, hε, h⟩ := m.isOpen t ht
    exact h ⟨hu, by linarith⟩
  by_cases hB : BddAbove m.dom
  · exfalso
    have hne : a ∈ m.dom := m.Icc_subset ⟨ha.le, le_rfl⟩
    have hdom : m.dom = Ico 0 (sSup m.dom) := by
      ext t
      constructor
      · intro ht
        obtain ⟨ε, hε, h⟩ := m.isOpen t ht
        have ht0 := m.subset ht
        have := le_csSup hB (h ⟨by linarith [mem_Ici.1 ht0], le_rfl⟩)
        exact ⟨ht0, by linarith⟩
      · rintro ⟨h0, h1⟩
        obtain ⟨u, hu, htu⟩ := exists_lt_of_lt_csSup ⟨a, hne⟩ h1
        exact down hu h0 htu.le
    set b := sSup m.dom
    have hab : a < b := by rw [hdom] at hne; exact hne.2
    obtain ⟨τ, h1, h2⟩ := IsLocalGeodesicOn.exists_extend_Icc (ha.trans hab) (hdom ▸ m.isGeod)
    obtain ⟨b', hb', ρ, h3, h4⟩ := IsGeodesicallyComplete.isExtendibleBeyond (ha.trans hab) h1
    have h5 : EqOn ρ m.toFun (Ico 0 b) := (h4.mono Ico_subset_Icc_self).trans h2
    obtain ⟨e, he1, he2⟩ := ofIcc (hab.trans hb') h3
      ((h5.mono fun t (ht : t ∈ Icc 0 a) => (⟨ht.1, ht.2.trans_lt hab⟩ : t ∈ Ico 0 b)).trans
        m.eqOn)
    have h6 := hm e ⟨by rw [hdom, he1]; exact Ico_subset_Ico_right hb'.le, by
      rw [he2, hdom]; exact h5⟩
    have h7 : b ∈ m.dom := h6.1 (by rw [he1]; exact (⟨(ha.trans hab).le, hb'⟩ : b ∈ Ico 0 b'))
    rw [hdom] at h7
    exact lt_irrefl _ h7.2
  · refine ⟨m.toFun, m.isGeod.mono fun t ht => ?_, m.eqOn⟩
    obtain ⟨u, hu, htu⟩ := not_bddAbove_iff.1 hB t
    exact down hu ht htu.le

/-- Extension of a geodesic to an interval that is unbounded above. -/
private theorem exists_extend_right (hs : s.OrdConnected) (hs' : s.Nontrivial)
    (hγ : IsLocalGeodesicOn γ s) : ∃ (S : Set ℝ) (σ : ℝ → X), S.OrdConnected ∧ s ⊆ S ∧
      (∃ u, Ici u ⊆ S) ∧ IsLocalGeodesicOn σ S ∧ EqOn σ γ s := by
  classical
  obtain ⟨u, hu, v, hv, huv⟩ := hs'.exists_lt
  by_cases hB : BddAbove s
  swap
  · refine ⟨s, γ, hs, subset_rfl, ⟨u, fun t ht => ?_⟩, hγ, eqOn_refl _ _⟩
    obtain ⟨w, hw, htw⟩ := not_bddAbove_iff.1 hB t
    exact hs.out hu hw ⟨ht, htw.le⟩
  set b := sSup s with hb
  have hub : u < b := huv.trans_le (le_csSup hB hv)
  have hL : 0 < b - u := sub_pos.2 hub
  have hIco : Ico u b ⊆ s := fun t ht => by
    obtain ⟨w, hw, htw⟩ := exists_lt_of_lt_csSup ⟨u, hu⟩ ht.2
    exact hs.out hu hw ⟨ht.1, htw.le⟩
  obtain ⟨τ, h1, h2⟩ : ∃ τ : ℝ → X, IsLocalGeodesicOn τ (Icc 0 (b - u)) ∧
      ∀ t ∈ s, u ≤ t → τ (t - u) = γ t := by
    by_cases hbs : b ∈ s
    · refine ⟨fun w => γ (w + u), IsLocalGeodesicOn.comp_add hγ u fun w hw => ?_, fun t _ _ => ?_⟩
      · exact hs.out hu hbs ⟨by linarith [hw.1], by linarith [hw.2]⟩
      · simp only [sub_add_cancel]
    · have h3 : IsLocalGeodesicOn (fun w => γ (w + u)) (Ico 0 (b - u)) :=
        IsLocalGeodesicOn.comp_add hγ u fun w hw => hIco ⟨by linarith [hw.1], by linarith [hw.2]⟩
      obtain ⟨τ, h4, h5⟩ := IsLocalGeodesicOn.exists_extend_Icc hL h3
      refine ⟨τ, h4, fun t ht hut => ?_⟩
      have htb : t < b := (le_csSup hB ht).lt_of_ne fun e => hbs (by rw [hb, ← e]; exact ht)
      rw [h5 ⟨sub_nonneg.2 hut, by linarith⟩]
      simp only [sub_add_cancel]
  obtain ⟨ρ, h3, h4⟩ := exists_ray hL h1
  have h5 {t : ℝ} (ht : t ∈ s) (hut : u ≤ t) : ρ (t - u) = γ t := by
    rw [h4 ⟨sub_nonneg.2 hut, by linarith [le_csSup hB ht]⟩, h2 t ht hut]
  let f : ℝ → X := fun t => if t ≤ u then γ t else ρ (t - u)
  have f1 : EqOn f γ s := fun t ht => by
    rcases le_or_gt t u with h | h
    · exact ite_eq_left h
    · exact (ite_eq_right (not_le.2 h)).trans (h5 ht h.le)
  have f2 {t : ℝ} (ht : u < t) : f t = ρ (t - u) := ite_eq_right (not_le.2 ht)
  refine ⟨s ∪ Ici u, f, ⟨fun x hx y hy z hz => ?_⟩, subset_union_left, ⟨u, subset_union_right⟩,
    IsLocalGeodesicOn.of_locally fun t ht => ?_, f1⟩
  · rcases le_or_gt u z with h | h
    · exact Or.inr h
    · rcases hx with hx | hx
      · exact Or.inl (hs.out hx hu ⟨hz.1, h.le⟩)
      · exact absurd (hz.1.trans_lt h) (not_lt.2 hx)
  · rcases lt_or_ge t b with htb | htb
    · have hsub : (s ∪ Ici u) ∩ Iio b ⊆ s := by
        rintro w ⟨hw | hw, hwb⟩
        · exact hw
        · exact hIco ⟨hw, hwb⟩
      exact ⟨γ, s, hγ, Iio b, Iio_mem_nhds htb, hsub, f1.mono hsub⟩
    · refine ⟨fun w => ρ (w - u), Ici u, ?_, Ioi u, Ioi_mem_nhds (hub.trans_le htb),
        fun w hw => (mem_Ioi.1 hw.2).le, fun w hw => f2 hw.2⟩
      simp only [sub_eq_add_neg]
      exact IsLocalGeodesicOn.comp_add h3 (-u) fun w hw => by
        rw [mem_Ici] at hw ⊢; linarith

/-- **In a geodesically complete space of curvature bounded above every geodesic is the restriction
of a geodesic that is defined on `ℝ`** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Proposition 9.1.28). The geodesic can be given on an interval of any kind with more
than one point. The curvature bound may depend on the point. -/
theorem exists_isLocalGeodesicOn_univ (hs : s.OrdConnected) (hs' : s.Nontrivial)
    (hγ : IsLocalGeodesicOn γ s) :
    ∃ σ : ℝ → X, IsLocalGeodesicOn σ univ ∧ EqOn σ γ s := by
  obtain ⟨S, σ, h1, h2, ⟨u, hu⟩, h3, h4⟩ := exists_extend_right hs hs' hγ
  -- extension of the reversed geodesic
  have h5 : IsLocalGeodesicOn (fun w => σ (0 - w)) (Neg.neg ⁻¹' S) :=
    IsLocalGeodesicOn.comp_sub_left h3 0 fun w hw => by rw [zero_sub]; exact hw
  have h6 : (Neg.neg ⁻¹' S).OrdConnected := ⟨fun x hx y hy z hz =>
    h1.out hy hx ⟨neg_le_neg hz.2, neg_le_neg hz.1⟩⟩
  have h7 : (Neg.neg ⁻¹' S).Nontrivial := by
    refine ⟨-u, ?_, -(u + 1), ?_, by simp⟩
    · simpa using hu (mem_Ici.2 le_rfl)
    · simpa using hu (mem_Ici.2 (by linarith : u ≤ u + 1))
  obtain ⟨T, τ, k1, k2, ⟨v, hv⟩, k3, k4⟩ := exists_extend_right h6 h7 h5
  have hT : T = univ := by
    refine eq_univ_of_forall fun t => ?_
    rcases le_total v t with h | h
    · exact hv h
    · refine k1.out (k2 (show -(min t (-u)) ∈ S from ?_)) (hv (mem_Ici.2 le_rfl))
        ⟨min_le_left _ _, h⟩
      exact hu (mem_Ici.2 (by linarith [min_le_right t (-u)]))
  rw [hT] at k3
  refine ⟨fun w => τ (0 - w), IsLocalGeodesicOn.comp_sub_left k3 0 fun _ _ => mem_univ _,
    fun w hw => ?_⟩
  have h8 : (0 : ℝ) - w ∈ Neg.neg ⁻¹' S := by
    rw [mem_preimage, zero_sub, neg_neg]; exact h2 hw
  simp only [k4 h8, sub_sub_cancel, h4 hw]

/-- **Extension of geodesics up to the boundary of a normal ball** (D. Burago, Y. Burago, S. Ivanov,
*A Course in Metric Geometry*, 2001, Corollary 9.1.30): let `X` be a geodesically complete space of
  curvature bounded above and let the ball of radius `r` around `p` be normal. Then every geodesic
  that starts at `p` has an extension that is a shortest path of length `r` from `p` to a point at
  the distance `r`, on the common part of the intervals. -/
theorem IsNormalBall.exists_isShortestOn_extension {r : ℝ} (h : IsNormalBall κ p r) (ha : 0 < a)
    (hγ : IsLocalGeodesicOn γ (Icc 0 a)) (h0 : γ 0 = p) :
    ∃ σ : ℝ → X, IsLocalGeodesicOn σ univ ∧ EqOn σ γ (Icc 0 a) ∧ IsShortestOn σ (Icc 0 r) ∧
      dist p (σ r) = r := by
  obtain ⟨σ, h1, h2⟩ := exists_isLocalGeodesicOn_univ ordConnected_Icc
    ⟨0, ⟨le_rfl, ha.le⟩, a, ⟨ha.le, le_rfl⟩, ha.ne⟩ hγ
  have hσ0 : σ 0 = p := by rw [h2 ⟨le_rfl, ha.le⟩, h0]
  have h3 : IsShortestOn σ (Ico 0 r) :=
    h.isNormalRegion.isShortestOn_of_isLocalGeodesicOn ordConnected_Ico
      (h1.mono (subset_univ _)) fun t ht => by
        rw [mem_ball', ← hσ0]
        refine (IsLocalGeodesicOn.dist_le h1 ordConnected_univ (mem_univ _)
          (mem_univ _)).trans_lt ?_
        rw [zero_sub, abs_neg, abs_of_nonneg ht.1]; exact ht.2
  have h4 : IsShortestOn σ (Icc 0 r) := IsShortestOn.of_tendsto h3
    (((h1.continuousOn).continuousAt univ_mem).mono_left nhdsWithin_le_nhds)
  exact ⟨σ, h1, h2, h4, by rw [← hσ0]; exact h4.dist_zero ⟨h.pos.le, le_rfl⟩⟩

/-- For every point `p` of a geodesically complete space of curvature bounded above there is a
number `r > 0` such that all geodesics that start at `p` extend to shortest paths of length `r` (D.
Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Corollary 9.1.30). -/
theorem exists_forall_isShortestOn_extension (p : X) : ∃ r > 0, ∀ (γ : ℝ → X) (a : ℝ), 0 < a →
    IsLocalGeodesicOn γ (Icc 0 a) → γ 0 = p →
    ∃ σ : ℝ → X, IsLocalGeodesicOn σ univ ∧ EqOn σ γ (Icc 0 a) ∧ IsShortestOn σ (Icc 0 r) ∧
      dist p (σ r) = r := by
  obtain ⟨κ, r, h, -⟩ := CurvatureBoundedAbove.exists_isNormalBall p univ_mem
  exact ⟨r, h.pos, fun γ a ha hγ h0 => h.exists_isShortestOn_extension ha hγ h0⟩

/-- Every point `x ≠ p` of a normal ball around `p` is on a shortest path from `p` of length `r`. -/
theorem IsNormalBall.exists_isShortestOn_through {r : ℝ} (h : IsNormalBall κ p r) {x : X}
    (hx : x ∈ ball p r) (hxp : x ≠ p) :
    ∃ σ : ℝ → X, IsShortestOn σ (Icc 0 r) ∧ σ 0 = p ∧ σ (dist p x) = x := by
  obtain ⟨γ, hγ⟩ := h.isNormalRegion.exists_isGeodesicSegment (mem_ball_self h.pos) hx
  obtain ⟨γ, h1, h2, h3, -⟩ := exists_isShortestOn hγ
  have hd := dist_pos.2 hxp.symm
  obtain ⟨σ, -, h5, h6, -⟩ := h.exists_isShortestOn_extension hd h1.isLocalGeodesicOn h2
  exact ⟨σ, h6, by rw [h5 ⟨le_rfl, hd.le⟩, h2], by rw [h5 ⟨hd.le, le_rfl⟩, h3]⟩

end Complete

/-! ### Punctured balls at the end of a geodesic that is not extendible -/

/-- If `p = γ a` is the end of a geodesic that is not extendible beyond `p`, then `p` is not between
points `x ≠ p` and `γ (a - δ)`, where `γ` is shortest on `[a - δ, a]`. -/
theorem not_between_of_not_isExtendibleBeyond (hγ : IsLocalGeodesicOn γ (Icc 0 a))
    (hext : ¬IsExtendibleBeyond γ a) {δ : ℝ} (hδ : 0 < δ)
    (hs : IsShortestOn γ (Icc (a - δ) a)) {x : X} (hx : x ≠ γ a) {τ : ℝ → X}
    (hτ : IsGeodesicSegment τ (γ a) x) :
    dist (γ (a - δ)) (γ a) + dist (γ a) x ≠ dist (γ (a - δ)) x := by
  classical
  intro hd
  refine hext ?_
  obtain ⟨σ, h1, h2, h3, -⟩ := exists_isShortestOn hτ
  have hL : 0 < dist (γ a) x := dist_pos.2 hx.symm
  have h4 : IsShortestOn (fun w => γ (w + (a - δ))) (Icc 0 δ) := fun u hu v hv => by
    rw [hs _ ⟨by linarith [hu.1], by linarith [hu.2]⟩ _ ⟨by linarith [hv.1], by linarith [hv.2]⟩,
      add_sub_add_right_eq_sub]
  have h5 : dist (γ (a - δ)) (γ a) = δ := by
    rw [hs _ ⟨le_rfl, by linarith⟩ _ ⟨by linarith, le_rfl⟩, abs_sub_comm,
      abs_of_nonneg (by linarith)]
    ring
  have h6 := IsShortestOn.append hδ.le hL.le h4 h1 (by rw [h2]; congr 1; ring)
    (by rw [h3, zero_add, ← hd, h5])
  refine ⟨a + dist (γ a) x, by linarith, fun t => if t ≤ a then γ t else σ (t - a),
    IsLocalGeodesicOn.of_locally fun t ht => ?_, fun t ht => ite_eq_left ht.2⟩
  rcases lt_or_ge t a with hta | hta
  · exact ⟨γ, _, hγ, Iio a, Iio_mem_nhds hta, fun u hu => ⟨hu.1.1, (mem_Iio.1 hu.2).le⟩,
      fun u hu => ite_eq_left (mem_Iio.1 hu.2).le⟩
  · refine ⟨_, Icc (a - δ) (a + dist (γ a) x), IsLocalGeodesicOn.comp_add h6.isLocalGeodesicOn
      (-(a - δ)) fun w hw => ⟨by linarith [hw.1], by linarith [hw.2]⟩, Ioi (a - δ),
      Ioi_mem_nhds (by linarith), fun u hu => ⟨(mem_Ioi.1 hu.2).le, hu.1.2⟩, fun u hu => ?_⟩
    by_cases hua : u ≤ a
    · simp only [ite_eq_left hua, ite_eq_left (show u + -(a - δ) ≤ δ by linarith)]
      congr 1; ring
    · simp only [ite_eq_right hua, ite_eq_right (show ¬u + -(a - δ) ≤ δ by linarith [not_le.1 hua])]
      congr 1; ring

/-- **Punctured balls at the end of a geodesic that is not extendible** (D. Burago, Y. Burago,
S. Ivanov, *A Course in Metric Geometry*, 2001, Proposition 9.1.25), in a normal ball: if a geodesic
that ends in `p` is not extendible beyond `p`, then the punctured normal ball around `p` is
contractible. -/
theorem IsNormalBall.contractibleSpace_diff_singleton {r : ℝ} (h : IsNormalBall κ p r) (ha : 0 < a)
    (hγ : IsLocalGeodesicOn γ (Icc 0 a)) (hp : γ a = p) (hext : ¬IsExtendibleBeyond γ a) :
    ContractibleSpace (ball p r \ {p} : Set X) := by
  have hU := h.isNormalRegion
  -- a point `q` of the geodesic near `p`
  set δ := min a (r / 2) with hδ
  have hδ0 : 0 < δ := lt_min ha (half_pos h.pos)
  have hδa : δ ≤ a := min_le_left _ _
  have hδr : δ ≤ r / 2 := min_le_right _ _
  have hsub : Icc (a - δ) a ⊆ Icc 0 a := Icc_subset_Icc_left (by linarith)
  have hs : IsShortestOn γ (Icc (a - δ) a) := hU.isShortestOn_of_isLocalGeodesicOn ordConnected_Icc
    (hγ.mono hsub) fun t ht => by
      rw [mem_ball, ← hp]
      refine (IsLocalGeodesicOn.dist_le hγ ordConnected_Icc (hsub ht) ⟨ha.le, le_rfl⟩).trans_lt ?_
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 ht.2)]
      linarith [ht.1, h.pos]
  have hqp : dist (γ (a - δ)) p = δ := by
    rw [← hp, hs _ ⟨le_rfl, by linarith⟩ _ ⟨by linarith, le_rfl⟩, abs_sub_comm,
      abs_of_nonneg (by linarith)]
    ring
  have hq : γ (a - δ) ∈ ball p r := by rw [mem_ball, hqp]; linarith [h.pos]
  have hqne : γ (a - δ) ≠ p := dist_pos.1 (hqp.symm ▸ hδ0)
  obtain ⟨H, hH⟩ := hU.exists_contraction hq
  -- the contraction does not meet `p`
  have hne (t : unitInterval) (x : ball p r) (hx : (x : X) ≠ p) : (H (t, x) : X) ≠ p := by
    intro e
    obtain ⟨τ, hτ, hτt⟩ := hH x
    have h1 := hτ.dist_add_dist t.2
    rw [← hτt, e] at h1
    obtain ⟨ρ, hρ⟩ := hU.exists_isGeodesicSegment (mem_ball_self h.pos) x.2
    refine not_between_of_not_isExtendibleBeyond hγ hext hδ0 hs (x := x) (by rwa [hp])
      (by rw [hp]; exact hρ) ?_
    rw [hp, dist_comm _ p, dist_comm p (x : X), dist_comm _ (x : X), add_comm, h1]
  have hneq : Nonempty (ball p r \ {p} : Set X) := ⟨⟨_, hq, hqne⟩⟩
  refine (contractible_iff_id_nullhomotopic _).2 ⟨⟨γ (a - δ), hq, hqne⟩, ⟨⟨⟨fun z =>
    ⟨H (z.1, ⟨z.2, z.2.2.1⟩), (H _).2, hne _ _ z.2.2.2⟩, ?_⟩, fun x => Subtype.ext ?_,
    fun x => Subtype.ext ?_⟩⟩⟩
  · fun_prop
  · have := H.map_zero_left ⟨x, x.2.1⟩
    exact congrArg (fun z : ball p r => (z : X)) this
  · have := H.map_one_left ⟨x, x.2.1⟩
    exact congrArg (fun z : ball p r => (z : X)) this

/-- **Punctured balls at the end of a geodesic that is not extendible** (D. Burago, Y. Burago, S.
Ivanov, *A Course in Metric Geometry*, 2001, Proposition 9.1.25). Let `X` be a space of curvature
bounded above. If a geodesic on `[0, a]`, `a > 0`, is not extendible beyond the point `p = γ a`,
then the punctured ball of radius `ε` around `p` is contractible for all sufficiently small `ε > 0`.
-/
theorem eventually_contractibleSpace_ball_diff [CurvatureBoundedAbove X] (ha : 0 < a)
    (hγ : IsLocalGeodesicOn γ (Icc 0 a)) (hext : ¬IsExtendibleBeyond γ a) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ContractibleSpace (ball (γ a) ε \ {γ a} : Set X) := by
  obtain ⟨κ, r, h, -⟩ := CurvatureBoundedAbove.exists_isNormalBall (γ a) univ_mem
  filter_upwards [Ioc_mem_nhdsGT h.pos] with ε hε
  exact (h.mono hε.1 hε.2).contractibleSpace_diff_singleton ha hγ rfl hext

end TopComb.NormalBalls
