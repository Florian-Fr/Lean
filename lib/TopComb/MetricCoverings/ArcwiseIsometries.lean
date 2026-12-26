module

public import TopComb.LengthStructures.Constructions
public import TopComb.LengthStructures.LocalProperties
public import Mathlib.Analysis.ConstantSpeed
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-!
# Arcwise isometries

An **arcwise isometry** (`IsArcwiseIsometry`) is a map between extended metric spaces that preserves
the length of every curve. Such a map can fold the space, so it need not be injective, and it need
not preserve distances locally.

* `IsArcwiseIsometry.lipschitzWith`: on a length space an arcwise isometry does not increase
  distances; in particular it is continuous.
* `isArcwiseIsometry_of_locally`: the property is local.
* `IsArcwiseIsometry.edist_eq_pathEDist_comap`: the distance of the source is determined by the map.
* `IsArcwiseIsometry.isometry_of_continuous_inverse`, `IsArcwiseIsometry.isometry_of_compactSpace`:
  an arcwise isometry with a continuous inverse is an isometry. The inverse is continuous if the
  source is compact.
* `isArcwiseIsometry_restrict_of_hasUnitSpeedOn`: a curve parametrized by arc length is an arcwise
  isometry of the interval into the space.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Section 3.5.
-/

@[expose] public section

open Set Filter TauCeti TopComb.LengthStructures
open scoped ENNReal NNReal Topology

namespace TopComb.MetricCoverings

/-! ### Curves with the same length near each time -/

section Local

variable {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]

/-- Let every time `t ∈ [a, b]` have a neighbourhood such that on the subintervals of this
neighbourhood the length of `g` is at most the length of `h`. Then this holds on `[a, b]`. -/
theorem eVariationOn_le_of_locally {g : ℝ → X} {h : ℝ → Y} {a b : ℝ}
    (H : ∀ t ∈ Icc a b, ∃ U ∈ 𝓝 t, ∀ c d, Icc c d ⊆ U → a ≤ c → c ≤ d → d ≤ b →
      eVariationOn g (Icc c d) ≤ eVariationOn h (Icc c d)) :
    eVariationOn g (Icc a b) ≤ eVariationOn h (Icc a b) := by
  rcases lt_or_ge b a with hab | hab
  · rw [Icc_eq_empty (not_le.2 hab), eVariationOn.subsingleton g subsingleton_empty]
    exact bot_le
  choose! U hU hUf using H
  let c : Icc a b → Set (Icc a b) := fun t => interior ((↑) ⁻¹' U t)
  obtain ⟨t, ht0, htmono, ⟨m, hm⟩, htc⟩ := exists_monotone_Icc_subset_open_cover_Icc hab
    (c := c) (fun _ => isOpen_interior) fun s _ => mem_iUnion.2 ⟨s, mem_interior_iff_mem_nhds.2 <|
      continuous_subtype_val.continuousAt.preimage_mem_nhds (hU s s.2)⟩
  have hmono : Monotone fun i => (t i : ℝ) := fun _ _ h => htmono h
  have hg := eVariationOn.sum' g hmono (n := m)
  have hh := eVariationOn.sum' h hmono (n := m)
  simp only [ht0, hm m le_rfl] at hg hh
  rw [← hg, ← hh]
  refine Finset.sum_le_sum fun i _ => ?_
  obtain ⟨s, hs⟩ := htc i
  refine hUf s s.2 _ _ (fun u hu => ?_) (t i).2.1 (hmono i.le_succ) (t (i + 1)).2.2
  let v : Icc a b := ⟨u, (t i).2.1.trans hu.1, hu.2.trans (t (i + 1)).2.2⟩
  have hv : v ∈ interior ((↑) ⁻¹' U s : Set (Icc a b)) :=
    hs (show v ∈ Icc (t i) (t (i + 1)) from hu)
  have hv' : v ∈ ((↑) ⁻¹' U s : Set (Icc a b)) := interior_subset hv
  exact hv'

/-- If the lengths of `g` and `h` agree on small intervals, then they agree on `[a, b]`. -/
theorem eVariationOn_eq_of_locally {g : ℝ → X} {h : ℝ → Y} {a b : ℝ}
    (H : ∀ t ∈ Icc a b, ∃ U ∈ 𝓝 t, ∀ c d, Icc c d ⊆ U → a ≤ c → c ≤ d → d ≤ b →
      eVariationOn g (Icc c d) = eVariationOn h (Icc c d)) :
    eVariationOn g (Icc a b) = eVariationOn h (Icc a b) :=
  le_antisymm
    (eVariationOn_le_of_locally fun t ht => (H t ht).imp fun _ h =>
      ⟨h.1, fun c d h1 h2 h3 h4 => (h.2 c d h1 h2 h3 h4).le⟩)
    (eVariationOn_le_of_locally fun t ht => (H t ht).imp fun _ h =>
      ⟨h.1, fun c d h1 h2 h3 h4 => (h.2 c d h1 h2 h3 h4).ge⟩)

end Local

/-! ### Arcwise isometries -/

section Arcwise

variable {X Y Z : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y] [PseudoEMetricSpace Z]
  {f : X → Y} {g : Y → Z}

/-- A map is an **arcwise isometry** if it preserves the length of every curve (D. Burago,
Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Definition 3.5.1). -/
def IsArcwiseIsometry (f : X → Y) : Prop :=
  ∀ (γ : ℝ → X) (a b : ℝ), ContinuousOn γ (Icc a b) →
    eVariationOn (f ∘ γ) (Icc a b) = eVariationOn γ (Icc a b)

theorem _root_.Isometry.isArcwiseIsometry (hf : Isometry f) : IsArcwiseIsometry f :=
  fun γ _ _ _ => eVariationOn_comp_isometry hf γ _

/-- **Arcwise isometries are defined locally**: if every point has a neighbourhood such that `f`
preserves the length of the curves in this neighbourhood, then `f` is an arcwise isometry. -/
theorem isArcwiseIsometry_of_locally (h : ∀ x, ∃ U ∈ 𝓝 x, ∀ (γ : ℝ → X) (a b : ℝ),
      ContinuousOn γ (Icc a b) → MapsTo γ (Icc a b) U →
        eVariationOn (f ∘ γ) (Icc a b) = eVariationOn γ (Icc a b)) : IsArcwiseIsometry f := by
  intro γ a b hγ
  refine eVariationOn_eq_of_locally fun t ht => ?_
  obtain ⟨U, hU, h⟩ := h (γ t)
  obtain ⟨V, hV, hVU⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (hγ t ht hU)
  exact ⟨V, hV, fun c d hcd hac _ hdb => h γ c d (hγ.mono (Icc_subset_Icc hac hdb))
    fun u hu => hVU ⟨hcd hu, hac.trans hu.1, hu.2.trans hdb⟩⟩

namespace IsArcwiseIsometry

/-- **Arcwise isometries do not increase distances** on a length space. -/
theorem lipschitzWith [IsLengthSpace X] (hf : IsArcwiseIsometry f) : LipschitzWith 1 f := by
  intro x y
  rw [ENNReal.coe_one, one_mul, IsLengthSpace.edist_eq_iInf x y]
  refine le_iInf₂ fun γ hγ => ?_
  rw [← hf γ 0 1 hγ.continuousOn, ← hγ.source, ← hγ.target]
  exact eVariationOn.edist_le (f ∘ γ) (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)

theorem continuous [IsLengthSpace X] (hf : IsArcwiseIsometry f) : Continuous f :=
  hf.lipschitzWith.continuous

theorem comp (hg : IsArcwiseIsometry g) (hf : IsArcwiseIsometry f) (hc : Continuous f) :
    IsArcwiseIsometry (g ∘ f) := fun γ a b hγ =>
  (hg (f ∘ γ) a b (hc.comp_continuousOn hγ)).trans (hf γ a b hγ)

/-- If `g ∘ f` and `g` are arcwise isometries and `f` is continuous, then `f` is an arcwise
isometry. -/
theorem of_comp (hg : IsArcwiseIsometry g) (hgf : IsArcwiseIsometry (g ∘ f)) (hc : Continuous f) :
    IsArcwiseIsometry f := fun γ a b hγ =>
  (hg (f ∘ γ) a b (hc.comp_continuousOn hγ)).symm.trans (hgf γ a b hγ)

/-- The distance of a length space is determined by an arcwise isometry: it is the distance of the
length structure that is induced by the map. -/
theorem edist_eq_pathEDist_comap [IsLengthSpace X] (hf : IsArcwiseIsometry f) (x y : X) :
    edist x y = ((ofMetric Y).comap f).pathEDist x y := by
  refine le_antisymm (LengthStructure.le_pathEDist_iff.2 ?_) (le_of_forall_gt fun c hc => ?_)
  · rintro γ a b hγ rfl rfl
    rw [LengthStructure.comap_len, ofMetric_len, hf γ a b hγ.1]
    exact eVariationOn.edist_le γ (left_mem_Icc.2 hγ.2.1) (right_mem_Icc.2 hγ.2.1)
  · obtain ⟨γ, hγ, hlen⟩ := IsLengthSpace.exists_eVariationOn_lt hc
    refine LengthStructure.pathEDist_lt_iff.2 ⟨γ, 0, 1, ⟨hγ.continuousOn, zero_le_one,
      hf.continuous.comp_continuousOn hγ.continuousOn⟩, hγ.source, hγ.target, ?_⟩
    rwa [LengthStructure.comap_len, ofMetric_len, hf γ 0 1 hγ.continuousOn]

/-- **An arcwise isometry with a continuous right inverse** does not decrease distances along the
inverse. -/
theorem edist_le_of_rightInverse [IsLengthSpace Y] (hf : IsArcwiseIsometry f) {s : Y → X}
    (hs : Continuous s) (hfs : ∀ y, f (s y) = y) : LipschitzWith 1 s := by
  refine IsArcwiseIsometry.lipschitzWith fun γ a b hγ => ?_
  rw [← hf (s ∘ γ) a b (hs.comp_continuousOn hγ)]
  exact congrArg (eVariationOn · _) (funext fun t => hfs (γ t))

/-- **An arcwise isometry with a continuous inverse is an isometry** (D. Burago, Y. Burago,
S. Ivanov, *A Course in Metric Geometry*, 2001, Exercise 3.5.2). Bijectivity alone is not enough:
the map from `[0, 1)` to the circle of length `1` is a bijective arcwise isometry. -/
theorem isometry_of_continuous_inverse [IsLengthSpace X] [IsLengthSpace Y]
    (hf : IsArcwiseIsometry f) {s : Y → X} (hs : Continuous s) (hfs : ∀ y, f (s y) = y)
    (hsf : ∀ x, s (f x) = x) : Isometry f := fun x y => by
  refine le_antisymm (by simpa using hf.lipschitzWith x y) ?_
  simpa [hsf] using hf.edist_le_of_rightInverse hs hfs (f x) (f y)

/-- An arcwise isometry that is a homeomorphism is an isometry. -/
theorem isometry_homeomorph [IsLengthSpace X] [IsLengthSpace Y] {e : X ≃ₜ Y}
    (he : IsArcwiseIsometry e) : Isometry e :=
  he.isometry_of_continuous_inverse e.symm.continuous e.apply_symm_apply e.symm_apply_apply

/-- A bijective map such that it and its inverse are arcwise isometries is an isometry. -/
theorem isometry_equiv [IsLengthSpace X] [IsLengthSpace Y] {e : X ≃ Y}
    (he : IsArcwiseIsometry e) (he' : IsArcwiseIsometry e.symm) : Isometry e :=
  he.isometry_of_continuous_inverse he'.continuous e.apply_symm_apply e.symm_apply_apply

end IsArcwiseIsometry

/-- **A bijective arcwise isometry of a compact length space is an isometry.** -/
theorem IsArcwiseIsometry.isometry_of_compactSpace {X Y : Type*} [PseudoEMetricSpace X]
    [EMetricSpace Y] [IsLengthSpace X] [IsLengthSpace Y] [CompactSpace X] {f : X → Y}
    (hf : IsArcwiseIsometry f) (hb : Function.Bijective f) : Isometry f :=
  IsArcwiseIsometry.isometry_homeomorph
    (e := (isHomeomorph_iff_continuous_bijective.2 ⟨hf.continuous, hb⟩).homeomorph f) hf

end Arcwise

/-! ### Curves parametrized by arc length -/

section UnitSpeed

variable {X : Type*} [PseudoEMetricSpace X]

private theorem eVariationOn_Icc_le_comp_of_le (c : ℝ → X) {σ : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t)
    (hσ : ContinuousOn σ (Icc s t)) :
    eVariationOn c (Icc (σ s) (σ t)) ≤ eVariationOn (c ∘ σ) (Icc s t) := by
  -- the first time at which `σ` is at least `p`
  let S : ℝ → Set ℝ := fun p => {x ∈ Icc s t | p ≤ σ x}
  have hSb (p : ℝ) : BddBelow (S p) := ⟨s, fun x hx => hx.1.1⟩
  have hSn {p : ℝ} (hp : p ∈ Icc (σ s) (σ t)) : (S p).Nonempty := ⟨t, right_mem_Icc.2 hst, hp.2⟩
  have hmem {p : ℝ} (hp : p ∈ Icc (σ s) (σ t)) : sInf (S p) ∈ S p := by
    refine IsClosed.csInf_mem ?_ (hSn hp) (hSb p)
    exact isClosed_Icc.isClosed_le continuousOn_const hσ
  have hval {p : ℝ} (hp : p ∈ Icc (σ s) (σ t)) : σ (sInf (S p)) = p := by
    obtain ⟨h1, h2⟩ := hmem hp
    obtain ⟨x, hx, hxp⟩ := intermediate_value_Icc h1.1
      (hσ.mono (Icc_subset_Icc_right h1.2)) ⟨hp.1, h2⟩
    have h3 : sInf (S p) ≤ x := csInf_le (hSb p) ⟨⟨hx.1, hx.2.trans h1.2⟩, hxp.ge⟩
    rw [← le_antisymm hx.2 h3, hxp]
  refine iSup_le ?_
  rintro ⟨n, u, hu, hus⟩
  refine le_trans (le_of_eq ?_) (eVariationOn.sum_le (f := c ∘ σ) (n := n)
    (u := fun i => sInf (S (u i))) (fun i j hij => ?_) fun i => (hmem (hus i)).1)
  · simp only [Function.comp_apply, hval (hus _)]
  · exact csInf_le_csInf (hSb _) (hSn (hus j)) fun x hx => ⟨hx.1, (hu hij).trans hx.2⟩

/-- A curve `c` that is run through with the continuous time `σ`, on the way from `σ s` to `σ t`, is
at least as long as its part between `σ s` and `σ t`. -/
theorem eVariationOn_uIcc_le_comp (c : ℝ → X) {σ : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t)
    (hσ : ContinuousOn σ (Icc s t)) :
    eVariationOn c (uIcc (σ s) (σ t)) ≤ eVariationOn (c ∘ σ) (Icc s t) := by
  rcases le_total (σ s) (σ t) with h | h
  · rw [uIcc_of_le h]
    exact eVariationOn_Icc_le_comp_of_le c hst hσ
  · have h1 := eVariationOn_Icc_le_comp_of_le (fun x => c (-x)) hst hσ.neg
    have h2 : eVariationOn (fun x => c (-x)) (Icc (-σ s) (-σ t)) =
        eVariationOn c (uIcc (σ s) (σ t)) := by
      have h3 := eVariationOn.comp_eq_of_antitoneOn c (fun x : ℝ => -x) (t := Icc (-σ s) (-σ t))
        fun x _ y _ hxy => neg_le_neg hxy
      rwa [image_neg_eq_neg, neg_Icc, neg_neg, neg_neg, ← uIcc_of_ge h] at h3
    rw [← h2]
    simpa [Function.comp_def] using h1

/-- **Curves parametrized by arc length are arcwise isometries**: if `c` has unit speed on the
interval `s`, then `c`, as a map from `s` to `X`, preserves the length of all curves. -/
theorem isArcwiseIsometry_restrict_of_hasUnitSpeedOn {c : ℝ → X} {s : Set ℝ} (hs : s.OrdConnected)
    (hc : HasUnitSpeedOn c s) : IsArcwiseIsometry (fun t : s => c t) := by
  have hcs {u v : ℝ} (hu : u ∈ s) (hv : v ∈ s) : eVariationOn c (uIcc u v) = edist u v := by
    wlog huv : u ≤ v generalizing u v
    · rw [uIcc_comm, edist_comm]
      exact this hv hu (le_of_not_ge huv)
    have h := hc hu hv
    rw [inter_eq_self_of_subset_right (hs.out hu hv), NNReal.coe_one, one_mul] at h
    rw [uIcc_of_le huv, h, edist_dist, dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 huv)]
  have hL : LipschitzWith 1 (fun t : s => c t) := fun u v => by
    rw [ENNReal.coe_one, one_mul, Subtype.edist_eq, ← hcs u.2 v.2]
    exact eVariationOn.edist_le c left_mem_uIcc right_mem_uIcc
  intro γ a b hγ
  refine le_antisymm ?_ (iSup_le ?_)
  · simpa using (hL.lipschitzOnWith (s := univ)).comp_eVariationOn_le (g := γ) (s := Icc a b)
      (mapsTo_univ _ _)
  rintro ⟨n, u, hu, hus⟩
  have hσ : ContinuousOn (fun t => (γ t : ℝ)) (Icc a b) :=
    continuous_subtype_val.comp_continuousOn hγ
  calc ∑ i ∈ Finset.range n, edist (γ (u (i + 1))) (γ (u i))
      ≤ ∑ i ∈ Finset.range n, eVariationOn ((fun t : s => c t) ∘ γ) (Icc (u i) (u (i + 1))) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [edist_comm, Subtype.edist_eq, ← hcs (γ (u i)).2 (γ (u (i + 1))).2]
        exact eVariationOn_uIcc_le_comp c (σ := fun t => (γ t : ℝ)) (hu i.le_succ)
          (hσ.mono (Icc_subset_Icc (hus i).1 (hus (i + 1)).2))
    _ = eVariationOn ((fun t : s => c t) ∘ γ) (Icc (u 0) (u n)) := eVariationOn.sum' _ hu
    _ ≤ _ := eVariationOn.mono _ (Icc_subset_Icc (hus 0).1 (hus n).2)

end UnitSpeed

end TopComb.MetricCoverings
