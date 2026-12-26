module

public import TopComb.MetricCurves.ShortestPaths
import TauCeti.Topology.EMetricSpace.VariationOnFromTo
import Mathlib.Tactic.Linarith

/-!
# Geodesics

A path on an interval is a **geodesic** if every parameter has a neighbourhood `[c, d]` on which the
path is a shortest path (`IsGeodesicOn`). For paths parametrized by arc length this is the notion
`TopComb.LengthSpaces.IsLocalGeodesicOn` (`isGeodesicOn_iff_isLocalGeodesicOn`).

A geodesic that is never locally constant has a natural parametrization, which is a geodesic
(`IsGeodesicOn.exists_isLocalGeodesicOn`). The assumption is needed: a path that stops for some time
and then returns is a geodesic for this definition, but its natural parametrization is not
(`isGeodesicOn_stopAndReturn`, `not_isLocalGeodesicOn_of_isReparam_stopAndReturn`).

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Section 2.5.3.
-/

@[expose] public section

open Set Filter TauCeti Metric TopComb.LengthSpaces
open scoped Topology ENNReal NNReal

namespace TopComb.MetricCurves

/-! ### Compact neighbourhoods in an interval -/

/-- The interval `[c, d] ⊆ I` is a neighbourhood of `t` in `I` if and only if `c < t` or `t` is the
least element of `I`, and `t < d` or `t` is the greatest element of `I`. -/
theorem Icc_mem_nhdsWithin_iff {I : Set ℝ} (hI : I.OrdConnected) {c d t : ℝ} (ht : t ∈ I)
    (hct : c ≤ t) (htd : t ≤ d) : Icc c d ∈ 𝓝[I] t ↔
      (c < t ∨ ∀ s ∈ I, t ≤ s) ∧ (t < d ∨ ∀ s ∈ I, s ≤ t) := by
  constructor
  · intro h
    rw [mem_nhdsWithin_iff] at h
    obtain ⟨ε, hε, h⟩ := h
    refine ⟨or_iff_not_imp_left.2 fun h1 s hs => ?_, or_iff_not_imp_left.2 fun h1 s hs => ?_⟩
    · by_contra hst
      push Not at hst
      have hm : max s (t - ε / 2) < t := max_lt hst (by linarith)
      have h2 := h ⟨mem_ball.2 (by
        rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.2 hm)]
        linarith [le_max_right s (t - ε / 2)]), hI.out hs ht ⟨le_max_left _ _, hm.le⟩⟩
      exact h1 (h2.1.trans_lt hm)
    · by_contra hst
      push Not at hst
      have hm : t < min s (t + ε / 2) := lt_min hst (by linarith)
      have h2 := h ⟨mem_ball.2 (by
        rw [Real.dist_eq, abs_of_pos (sub_pos.2 hm)]
        linarith [min_le_right s (t + ε / 2)]), hI.out ht hs ⟨hm.le, min_le_left _ _⟩⟩
      exact h1 (hm.trans_le h2.2)
  · rintro ⟨h1, h2⟩
    have h3 : Ici c ∈ 𝓝[I] t := by
      rcases h1 with h1 | h1
      · exact mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds h1)
      · exact mem_of_superset self_mem_nhdsWithin fun s hs => hct.trans (h1 s hs)
    have h4 : Iic d ∈ 𝓝[I] t := by
      rcases h2 with h2 | h2
      · exact mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds h2)
      · exact mem_of_superset self_mem_nhdsWithin fun s hs => (h2 s hs).trans htd
    exact inter_mem h3 h4

/-- Every point of an interval `I` has arbitrarily small neighbourhoods `[c, d]` in `I`. -/
theorem exists_Icc_mem_nhdsWithin {I : Set ℝ} (hI : I.OrdConnected) {t : ℝ} (ht : t ∈ I) {ε : ℝ}
    (hε : 0 < ε) : ∃ c d, c ≤ t ∧ t ≤ d ∧ Icc c d ⊆ I ∩ ball t ε ∧ Icc c d ∈ 𝓝[I] t := by
  have h1 : ∃ c ∈ I, c ≤ t ∧ t - ε < c ∧ (c < t ∨ ∀ s ∈ I, t ≤ s) := by
    by_cases h : ∀ s ∈ I, t ≤ s
    · exact ⟨t, ht, le_rfl, by linarith, .inr h⟩
    · push Not at h
      obtain ⟨s, hs, hst⟩ := h
      have hm : max s (t - ε / 2) < t := max_lt hst (by linarith)
      exact ⟨_, hI.out hs ht ⟨le_max_left _ _, hm.le⟩, hm.le,
        by linarith [le_max_right s (t - ε / 2)], .inl hm⟩
  have h2 : ∃ d ∈ I, t ≤ d ∧ d < t + ε ∧ (t < d ∨ ∀ s ∈ I, s ≤ t) := by
    by_cases h : ∀ s ∈ I, s ≤ t
    · exact ⟨t, ht, le_rfl, by linarith, .inr h⟩
    · push Not at h
      obtain ⟨s, hs, hst⟩ := h
      have hm : t < min s (t + ε / 2) := lt_min hst (by linarith)
      exact ⟨_, hI.out ht hs ⟨hm.le, min_le_left _ _⟩, hm.le,
        by linarith [min_le_right s (t + ε / 2)], .inl hm⟩
  obtain ⟨c, hc, hct, hcε, hc'⟩ := h1
  obtain ⟨d, hd, htd, hdε, hd'⟩ := h2
  refine ⟨c, d, hct, htd, fun s hs => ⟨hI.out hc hd hs, ?_⟩,
    (Icc_mem_nhdsWithin_iff hI ht hct htd).2 ⟨hc', hd'⟩⟩
  rw [mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [hs.1, hs.2]

/-- **Relations of parameters that can be composed and hold locally hold globally.** Let `P` satisfy
`P p q → P q r → P p r` for `p ≤ q ≤ r`. If each `x ∈ [a, b]` has a neighbourhood `U` in `[a, b]`
with `P u v` for all `u ≤ v` in `U`, then `P a b`. -/
theorem of_forall_exists_mem_nhdsWithin {P : ℝ → ℝ → Prop} {a b : ℝ} (hab : a ≤ b)
    (htrans : ∀ p q r, p ≤ q → q ≤ r → P p q → P q r → P p r)
    (h : ∀ x ∈ Icc a b, ∃ U ∈ 𝓝[Icc a b] x, ∀ u ∈ U, ∀ v ∈ U, u ≤ v → P u v) : P a b := by
  choose! U hU hP using h
  have hcov (x : Icc a b) : ∃ V : Set (Icc a b), IsOpen V ∧ x ∈ V ∧ ∀ y ∈ V, (y : ℝ) ∈ U x := by
    obtain ⟨V, hVU, hV, hxV⟩ := _root_.mem_nhds_iff.1
      (preimage_coe_mem_nhds_subtype.2 (hU x x.2))
    exact ⟨V, hV, hxV, fun y hy => hVU hy⟩
  choose V hV hxV hVU using hcov
  obtain ⟨t, h0, hm, ⟨m, hmb⟩, ht⟩ := exists_monotone_Icc_subset_open_cover_Icc hab hV
    fun x _ => mem_iUnion.2 ⟨x, hxV x⟩
  have key (n : ℕ) : P a (t n) := by
    induction n with
    | zero =>
      obtain ⟨x, hx⟩ := ht 0
      have h1 : (t 0 : ℝ) ∈ U x := hVU x _ (hx (left_mem_Icc.2 (hm (Nat.le_succ 0))))
      have h2 := hP x x.2 _ h1 _ h1 le_rfl
      rw [h0] at h2 ⊢
      exact h2
    | succ n ih =>
      obtain ⟨x, hx⟩ := ht n
      have hle : t n ≤ t (n + 1) := hm (Nat.le_succ n)
      exact htrans _ _ _ (t n).2.1 hle ih
        (hP x x.2 _ (hVU x _ (hx (left_mem_Icc.2 hle))) _ (hVU x _ (hx (right_mem_Icc.2 hle))) hle)
  have h1 := key m
  rwa [hmb m le_rfl] at h1

theorem eVariationOn_Icc_add_Icc {X : Type*} [PseudoEMetricSpace X] (γ : ℝ → X) {p q r : ℝ}
    (hpq : p ≤ q) (hqr : q ≤ r) :
    eVariationOn γ (Icc p q) + eVariationOn γ (Icc q r) = eVariationOn γ (Icc p r) := by
  simpa using eVariationOn.Icc_add_Icc γ hpq hqr (mem_univ q)

/-! ### Geodesics -/

/-- The path `γ` on the interval `I` is a **geodesic**: every `t ∈ I` has a neighbourhood `[c, d]`
in `I` on which `γ` is a shortest path (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Definition 2.5.27). -/
def IsGeodesicOn {X : Type*} [PseudoEMetricSpace X] (γ : ℝ → X) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, ∃ c d, t ∈ Icc c d ∧ Icc c d ⊆ I ∧ Icc c d ∈ 𝓝[I] t ∧ IsShortestPath γ c d

section

variable {X : Type*} [PseudoEMetricSpace X] {γ : ℝ → X} {I : Set ℝ} {a b : ℝ}

/-- A shortest path is a geodesic. -/
theorem IsShortestPath.isGeodesicOn (h : IsShortestPath γ a b) : IsGeodesicOn γ (Icc a b) :=
  fun _ ht => ⟨a, b, ht, Subset.rfl, self_mem_nhdsWithin, h⟩

theorem IsGeodesicOn.continuousOn (h : IsGeodesicOn γ I) : ContinuousOn γ I := fun t ht => by
  obtain ⟨c, d, htc, -, hn, hs⟩ := h t ht
  exact (hs.continuousOn t htc).mono_of_mem_nhdsWithin hn

/-- A geodesic in a length space has finite length on each compact interval. -/
theorem IsGeodesicOn.locallyBoundedVariationOn [IsLengthSpace X] (hI : I.OrdConnected)
    (h : IsGeodesicOn γ I) : LocallyBoundedVariationOn γ I := by
  intro s t hs ht
  rcases lt_or_ge t s with hts | hst
  · rw [Icc_eq_empty (not_le.2 hts), inter_empty]
    simp [BoundedVariationOn]
  have hsub := hI.out hs ht
  rw [inter_eq_right.2 hsub]
  refine of_forall_exists_mem_nhdsWithin (P := fun u v => eVariationOn γ (Icc u v) ≠ ∞) hst
    (fun p q r hpq hqr h1 h2 => ?_) fun x hx => ?_
  · rw [← eVariationOn_Icc_add_Icc γ hpq hqr]
    exact ENNReal.add_ne_top.2 ⟨h1, h2⟩
  · obtain ⟨c, d, -, -, hn, hs⟩ := h x (hsub hx)
    exact ⟨_, nhdsWithin_mono x hsub hn, fun u hu v hv _ =>
      ne_top_of_le_ne_top hs.eVariationOn_ne_top (eVariationOn.mono γ (Icc_subset_Icc hu.1 hv.2))⟩

end

section Natural

variable {X : Type*} [PseudoMetricSpace X] {γ : ℝ → X} {I : Set ℝ}

/-- **Geodesics parametrized by arc length have unit speed.** -/
theorem _root_.TopComb.LengthSpaces.IsLocalGeodesicOn.hasUnitSpeedOn (hI : I.OrdConnected)
    (h : IsLocalGeodesicOn γ I) : HasUnitSpeedOn γ I := by
  refine (hasConstantSpeedOnWith_iff_of_ordConnected hI).2 fun s hs t ht hst => ?_
  have hsub := hI.out hs ht
  rw [NNReal.coe_one, one_mul]
  refine of_forall_exists_mem_nhdsWithin
    (P := fun u v => eVariationOn γ (Icc u v) = ENNReal.ofReal (v - u)) hst
    (fun p q r hpq hqr h1 h2 => ?_) fun x hx => ?_
  · rw [← eVariationOn_Icc_add_Icc γ hpq hqr, h1, h2,
      ← ENNReal.ofReal_add (sub_nonneg.2 hpq) (sub_nonneg.2 hqr)]
    ring_nf
  · obtain ⟨ε, hε, h'⟩ := h x (hsub hx)
    refine ⟨Icc s t ∩ ball x ε, inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hε)), fun u hu v hv huv => ?_⟩
    have hball : Icc u v ⊆ ball x ε := by
      have : (ball x ε).OrdConnected := by
        rw [Real.ball_eq_Ioo]
        exact ordConnected_Ioo
      exact this.out hu.2 hv.2
    have hI' : Icc u v ⊆ I := hI.out (hsub hu.1) (hsub hv.1)
    refine le_antisymm ?_ ?_
    · have h1 : LipschitzOnWith 1 γ (Icc u v) := .of_dist_le_mul fun p hp q hq => by
        rw [h' p ⟨hI' hp, hball hp⟩ q ⟨hI' hq, hball hq⟩, NNReal.coe_one, one_mul, Real.dist_eq]
      refine (h1.comp_eVariationOn_le (g := id) (mapsTo_id _)).trans ?_
      rw [eVariationOn_id_Icc, ENNReal.coe_one, one_mul]
    · have h1 := eVariationOn.edist_le γ (left_mem_Icc.2 huv) (right_mem_Icc.2 huv)
      rwa [edist_dist, h' u ⟨hsub hu.1, hu.2⟩ v ⟨hsub hv.1, hv.2⟩, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.2 huv)] at h1

/-- **The two notions of geodesics agree for natural parametrizations.** In a length space let `γ`
be parametrized by arc length on the interval `I`. Then `γ` is a geodesic if and only if every
`t ∈ I` has a neighbourhood in `I` on which `dist (γ u) (γ v) = |u - v|`. -/
theorem isGeodesicOn_iff_isLocalGeodesicOn [IsLengthSpace X] (hI : I.OrdConnected)
    (hγ : HasUnitSpeedOn γ I) : IsGeodesicOn γ I ↔ IsLocalGeodesicOn γ I := by
  have hlen := (hasConstantSpeedOnWith_iff_of_ordConnected hI).1 hγ
  simp only [NNReal.coe_one, one_mul] at hlen
  constructor
  · intro h t ht
    obtain ⟨c, d, htc, hcd, hn, hs⟩ := h t ht
    obtain ⟨ε, hε, hball⟩ := mem_nhdsWithin_iff.1 hn
    refine ⟨ε, hε, fun u hu v hv => ?_⟩
    wlog huv : u ≤ v generalizing u v
    · rw [dist_comm, abs_sub_comm]
      exact this v hv u hu (le_of_not_ge huv)
    have hu' := hball ⟨hu.2, hu.1⟩
    have hv' := hball ⟨hv.2, hv.1⟩
    have h1 := hs.mono hs.eVariationOn_ne_top hu'.1 huv hv'.2
    have h2 := (isShortestPath_iff_eq_edist huv h1.continuousOn).1 h1
    rw [hlen u hu.1 v hv.1 huv, edist_dist,
      ENNReal.ofReal_eq_ofReal_iff (sub_nonneg.2 huv) dist_nonneg] at h2
    rw [← h2, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 huv)]
  · intro h t ht
    obtain ⟨ε, hε, h'⟩ := h t ht
    obtain ⟨c, d, hct, htd, hcd, hn⟩ := exists_Icc_mem_nhdsWithin hI ht hε
    have hle := hct.trans htd
    have hc := hcd (left_mem_Icc.2 hle)
    have hd := hcd (right_mem_Icc.2 hle)
    refine ⟨c, d, ⟨hct, htd⟩, fun s hs => (hcd hs).1, hn, ?_⟩
    rw [isShortestPath_iff_eq_edist hle (h.continuousOn.mono fun s hs => (hcd hs).1),
      hlen c hc.1 d hd.1 hle, edist_dist, h' c hc d hd, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.2 hle)]

/-- A strictly increasing change of variable preserves geodesics. -/
theorem isGeodesicOn_image_of_comp {X : Type*} [PseudoEMetricSpace X] {γ δ : ℝ → X} {φ : ℝ → ℝ}
    {I : Set ℝ} (hI : I.OrdConnected) (h : IsGeodesicOn γ I) (hφ : ContinuousOn φ I)
    (hm : StrictMonoOn φ I) (he : EqOn γ (δ ∘ φ) I) (hδ : ContinuousOn δ (φ '' I)) :
    IsGeodesicOn δ (φ '' I) := by
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨c, d, htc, hcd, hn, hs⟩ := h t ht
  have hle := htc.1.trans htc.2
  have hc := hcd (left_mem_Icc.2 hle)
  have hd := hcd (right_mem_Icc.2 hle)
  have hi : φ '' Icc c d = Icc (φ c) (φ d) :=
    (hφ.mono hcd).image_Icc_of_monotoneOn hle (hm.monotoneOn.mono hcd)
  have hsub : Icc (φ c) (φ d) ⊆ φ '' I := hi ▸ image_mono hcd
  refine ⟨φ c, φ d, ⟨hm.monotoneOn hc ht htc.1, hm.monotoneOn ht hd htc.2⟩, hsub, ?_, ?_⟩
  · have h1 := (Icc_mem_nhdsWithin_iff hI ht htc.1 htc.2).1 hn
    refine (Icc_mem_nhdsWithin_iff (hI.isPreconnected.image φ hφ).ordConnected
      (mem_image_of_mem φ ht) (hm.monotoneOn hc ht htc.1) (hm.monotoneOn ht hd htc.2)).2 ⟨?_, ?_⟩
    · refine h1.1.imp (fun h => hm hc ht h) fun h => ?_
      rintro _ ⟨s, hs, rfl⟩
      exact hm.monotoneOn ht hs (h s hs)
    · refine h1.2.imp (fun h => hm ht hd h) fun h => ?_
      rintro _ ⟨s, hs, rfl⟩
      exact hm.monotoneOn hs ht (h s hs)
  · exact (IsReparam.isShortestPath_iff ⟨φ, hφ.mono hcd, hm.monotoneOn.mono hcd, hi, he.mono hcd⟩
      hle hs.continuousOn (hδ.mono hsub)).1 hs

/-- **Geodesics have natural parametrizations.** In a length space let `γ` be a geodesic on the
interval `I` that is never locally constant. Then `γ = δ ∘ φ` for a geodesic `δ` parametrized by arc
length and a strictly increasing change of variable `φ`. -/
theorem IsGeodesicOn.exists_isLocalGeodesicOn {X : Type*} [MetricSpace X] [IsLengthSpace X]
    {γ : ℝ → X} {I : Set ℝ} (hI : I.OrdConnected) (h : IsGeodesicOn γ I)
    (hn : NeverLocallyConstantOn γ I) : ∃ (φ : ℝ → ℝ) (δ : ℝ → X), ContinuousOn φ I ∧
      StrictMonoOn φ I ∧ EqOn γ (δ ∘ φ) I ∧ IsLocalGeodesicOn δ (φ '' I) := by
  rcases I.eq_empty_or_nonempty with rfl | hne
  · exact ⟨id, γ, by simp, by simp [StrictMonoOn], by simp, by simp [IsLocalGeodesicOn]⟩
  let c : ParamCurve X := ⟨γ, I, hne, hI, h.continuousOn⟩
  obtain ⟨d, ⟨φ, h1, h2, h3, h4⟩, hd⟩ :=
    ParamCurve.IsLocallyRectifiable.exists_natural (c := c) (h.locallyBoundedVariationOn hI)
  change ContinuousOn φ I at h1
  change MonotoneOn φ I at h2
  change φ '' I = d.dom at h3
  change EqOn γ (d.toFun ∘ φ) I at h4
  have hinj : StrictMonoOn φ I := by
    refine fun s hs t ht hst => (h2 hs ht hst.le).lt_of_ne fun e => ?_
    obtain ⟨u, hu, hne⟩ := hn s t hst (hI.out hs ht)
    have hu' := hI.out hs ht hu
    have h5 : φ u = φ s := le_antisymm ((h2 hu' ht hu.2).trans e.ge) (h2 hs hu' hu.1)
    exact hne (by rw [h4 hu', h4 hs, Function.comp_apply, Function.comp_apply, h5])
  refine ⟨φ, d.toFun, h1, hinj, h4, ?_⟩
  rw [h3]
  rw [← isGeodesicOn_iff_isLocalGeodesicOn d.ordConnected hd, ← h3]
  exact isGeodesicOn_image_of_comp hI h h1 hinj h4 (h3 ▸ d.continuousOn)

end Natural

/-! ### A path that stops and returns -/

/-- The path in `ℝ` that goes from `-1` to `0` in the time `[-1, 0]`, stops in the time `[0, 1]`,
and returns to `-1` in the time `[1, 2]`. -/
noncomputable def stopAndReturn (t : ℝ) : ℝ := min (min t 0) (1 - t)

theorem isShortestPath_real_of_monotoneOn {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hm : MonotoneOn f (Icc a b)) : IsShortestPath f a b := by
  refine ⟨hab, hf, fun δ c d hcd _ hc hd => ?_⟩
  have h1 := hm.eVariationOn_eq (left_mem_Icc.2 hab) (right_mem_Icc.2 hab)
  rw [inter_self] at h1
  refine h1.trans_le ?_
  have h2 := eVariationOn.edist_le δ (left_mem_Icc.2 hcd) (right_mem_Icc.2 hcd)
  rw [hc, hd, edist_comm, edist_dist, Real.dist_eq, abs_of_nonneg (sub_nonneg.2
    (hm (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab))] at h2
  exact h2

theorem isShortestPath_real_of_antitoneOn {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hm : AntitoneOn f (Icc a b)) : IsShortestPath f a b := by
  have h (g : ℝ → ℝ) (I : Set ℝ) : eVariationOn (fun t => -g t) I = eVariationOn g I :=
    iSup_congr fun p => Finset.sum_congr rfl fun i _ => edist_neg_neg _ _
  have h1 := isShortestPath_real_of_monotoneOn hab hf.neg hm.neg
  refine ⟨hab, hf, fun δ c d hcd hδ hc hd => ?_⟩
  have h2 := h1.eVariationOn_le (fun t => -δ t) c d hcd hδ.neg (by simp [hc]) (by simp [hd])
  rw [show (-f) = fun t => -f t from rfl, h, h] at h2
  exact h2

/-- The path that stops and returns is a geodesic: near each parameter it is monotone. -/
theorem isGeodesicOn_stopAndReturn : IsGeodesicOn stopAndReturn (Icc (-1) 2) := by
  have hc : Continuous stopAndReturn := by unfold stopAndReturn; fun_prop
  have hI : (Icc (-1 : ℝ) 2).OrdConnected := ordConnected_Icc
  intro t ht
  rcases lt_or_ge t (3 / 4) with h | h
  · refine ⟨-1, 1, ⟨ht.1, by linarith⟩, Icc_subset_Icc_right (by norm_num),
      (Icc_mem_nhdsWithin_iff hI ht ht.1 (by linarith)).2 ⟨?_, .inl (by linarith)⟩,
      isShortestPath_real_of_monotoneOn (by norm_num) hc.continuousOn fun s hs t ht hst => ?_⟩
    · rcases ht.1.eq_or_lt with h | h
      · exact .inr fun s hs => h ▸ hs.1
      · exact .inl h
    · have h1 (u : ℝ) (hu : u ≤ 1) : stopAndReturn u = min u 0 :=
        min_eq_left ((min_le_right _ _).trans (by linarith))
      rw [h1 s hs.2, h1 t ht.2]
      exact min_le_min_right 0 hst
  · refine ⟨1 / 2, 2, ⟨by linarith, ht.2⟩, Icc_subset_Icc_left (by norm_num),
      (Icc_mem_nhdsWithin_iff hI ht (by linarith) ht.2).2 ⟨.inl (by linarith), ?_⟩,
      isShortestPath_real_of_antitoneOn (by norm_num) hc.continuousOn fun s hs t ht hst => ?_⟩
    · rcases ht.2.eq_or_lt with h | h
      · exact .inr fun s hs => h ▸ hs.2
      · exact .inl h
    · have h1 (u : ℝ) (hu : 1 / 2 ≤ u) : stopAndReturn u = min 0 (1 - u) := by
        unfold stopAndReturn
        rw [min_eq_right (show (0 : ℝ) ≤ u by linarith)]
      rw [h1 s hs.1, h1 t ht.1]
      exact min_le_min_left 0 (by linarith)

/-- **The natural parametrization of the path that stops and returns is not a geodesic**: it has a
turning point. -/
theorem not_isLocalGeodesicOn_of_isReparam_stopAndReturn {δ : ℝ → ℝ} {J : Set ℝ}
    (h : IsReparam stopAndReturn (Icc (-1) 2) δ J) : ¬ IsLocalGeodesicOn δ J := by
  intro hg
  obtain ⟨φ, hφ, hm, rfl, he⟩ := h
  have hI : (Icc (-1 : ℝ) 2).OrdConnected := ordConnected_Icc
  have hJ := (hI.isPreconnected.image φ hφ).ordConnected
  have hn := HasConstantSpeedOnWith.neverLocallyConstantOn (hg.hasUnitSpeedOn hJ) one_ne_zero
  have m0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 2 := by constructor <;> norm_num
  have m1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 2 := by constructor <;> norm_num
  have h01 : φ 0 = φ 1 := hn.eq_of_forall_eq hI hφ hm he m0 m1 zero_le_one fun u hu => by
    unfold stopAndReturn
    rw [min_eq_right hu.1, min_eq_left (sub_nonneg.2 hu.2)]
    simp
  obtain ⟨ε, hε, h'⟩ := hg _ (mem_image_of_mem φ m0)
  -- For small `r` the parameters `-r` and `1 + r` have the same value `-r`.
  obtain ⟨r0, hr0, hb0⟩ := Metric.continuousOn_iff.1 hφ 0 m0 ε hε
  obtain ⟨r1, hr1, hb1⟩ := Metric.continuousOn_iff.1 hφ 1 m1 ε hε
  obtain ⟨r, hr, hr'⟩ := exists_between (lt_min (lt_min hr0 hr1) one_pos)
  simp only [lt_min_iff] at hr'
  have mr : -r ∈ Icc (-1 : ℝ) 2 := by constructor <;> linarith
  have mr' : 1 + r ∈ Icc (-1 : ℝ) 2 := by constructor <;> linarith
  have b0 := hb0 (-r) mr (by rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hr]; exact hr'.1.1)
  have b1 := hb1 (1 + r) mr' (by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hr]; exact hr'.1.2)
  have h2 := h' _ ⟨mem_image_of_mem φ mr, b0⟩ _ ⟨mem_image_of_mem φ mr', h01 ▸ b1⟩
  have e0 : δ (φ (-r)) = -r := by
    rw [← Function.comp_apply (f := δ), ← he mr]
    unfold stopAndReturn
    rw [min_eq_left (show -r ≤ 0 by linarith), min_eq_left (by linarith)]
  have e1 : δ (φ (1 + r)) = -r := by
    rw [← Function.comp_apply (f := δ), ← he mr']
    unfold stopAndReturn
    rw [min_eq_right (show 0 ≤ 1 + r by linarith), min_eq_right (by linarith)]
    ring
  rw [e0, e1, dist_self] at h2
  have h3 : φ (-r) = φ (1 + r) := sub_eq_zero.1 (abs_eq_zero.1 h2.symm)
  have h4 : φ 0 = φ (-r) :=
    le_antisymm ((hm m0 mr' (by linarith)).trans h3.ge) (hm mr m0 (by linarith))
  have h5 : stopAndReturn 0 = -r := by
    rw [he m0, Function.comp_apply, h4, e0]
  unfold stopAndReturn at h5
  simp at h5
  linarith

end TopComb.MetricCurves
