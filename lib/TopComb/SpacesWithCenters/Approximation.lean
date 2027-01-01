module

public import TopComb.SpacesWithCenters.RealizingSimplices
public import TopComb.Nerve.PartitionNerve
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.Topology.EMetricSpace.Paracompact
public import Mathlib.Topology.Homotopy.Basic

/-!
# Approximation relative to a closed set, and close maps

Let `X` be a complete metric space with `λ`-centers below `D₀`. Statement numbers refer to
R. Komendarczyk, *Homotopy stability and Vietoris–Rips reconstruction for spaces with centers*,
arXiv:2612.46767.

* `TopComb.SpacesWithCenters.EpsDeltaContinuous ε δ h` (Definition 5.2): `d(z, z') < δ` implies
  `d(h(z), h(z')) < ε`.
* `HasCenters.exists_continuous_approximation` (Lemma 5.3): for `0 < ε ≤ D₀`, an
  `(ε, δ)`-continuous function `h : Z → X` on a metric space whose restriction to a closed set `A`
  is continuous is within `ε / (1 - λ)` of a continuous map that agrees with `h` on `A`.
* `HasCenters.exists_homotopy_of_dist_le`, `HasCenters.homotopic_of_dist_le` (Corollary 5.4):
  continuous maps `f₁, f₂ : Y → X` on a metrizable space with `d(f₁(y), f₂(y)) ≤ η` and `2η < D₀`
  are homotopic, by a homotopy within `ε / (1 - λ) + η` of `f₁`, for every `2η < ε ≤ D₀`.
-/

@[expose] public section

noncomputable section

open Metric AbstractSimplicialComplex Filter Topology TauCeti.SetLike

namespace TopComb.SpacesWithCenters

universe u v

attribute [local instance] Classical.decEq

variable {X : Type u} [MetricSpace X] {lam D₀ : ℝ}

/-- A function `h : Z → X` is **`(ε, δ)`-continuous** if `d(z, z') < δ` implies
`d(h(z), h(z')) < ε` (Definition 5.2 of arXiv:2612.46767). -/
def EpsDeltaContinuous {Z : Type*} [MetricSpace Z] (ε δ : ℝ) (h : Z → X) : Prop :=
  ∀ z z', dist z z' < δ → dist (h z) (h z') < ε

/-- Finitely many points at pairwise distances `< ε` have pairwise distances `≤ e` for some
`0 ≤ e < ε`. -/
theorem exists_lt_forall_dist_le {V : Type*} (s : Finset V) (f : V → X) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ u ∈ s, ∀ w ∈ s, dist (f u) (f w) < ε) :
    ∃ e, 0 ≤ e ∧ e < ε ∧ ∀ u ∈ s, ∀ w ∈ s, dist (f u) (f w) ≤ e := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact ⟨0, le_rfl, hε, by simp⟩
  obtain ⟨p, hp, hmax⟩ := (s ×ˢ s).exists_max_image (fun p => dist (f p.1) (f p.2))
    (hs.product hs)
  rw [Finset.mem_product] at hp
  exact ⟨_, dist_nonneg, h p.1 hp.1 p.2 hp.2, fun u hu w hw =>
    hmax (u, w) (Finset.mem_product.2 ⟨hu, hw⟩)⟩

theorem diam_image_lt {V : Type*} (s : Finset V) (f : V → X) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ u ∈ s, ∀ w ∈ s, dist (f u) (f w) < ε) : diam (f '' (s : Set V)) < ε := by
  obtain ⟨e, he0, he, hle⟩ := exists_lt_forall_dist_le s f hε h
  refine (diam_le_of_forall_dist_le he0 ?_).trans_lt he
  rintro _ ⟨u, hu, rfl⟩ _ ⟨w, hw, rfl⟩
  exact hle u hu w hw

/-! ### The cover and the base points -/

/-- The radius `r(z)` and the base point of the ball `B(z, r(z))` in the proof of Lemma 5.3 of
arXiv:2612.46767. -/
theorem exists_radius_basePoint {Z : Type*} [MetricSpace Z] {A : Set Z} (hA : IsClosed A) {δ : ℝ}
    (hδ : 0 < δ) {j : Z} (hj : j ∉ A) : ∃ r > 0, ∃ p : Z, ∀ z, dist z j < r → dist z p < δ / 2 ∧
      ∀ a ∈ A, dist z a < 3 / 32 * δ → p ∈ A ∧ dist z p ≤ 3 * dist z a := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · exact ⟨δ / 2, by positivity, j, fun z hz => ⟨hz, by simp⟩⟩
  have hD : 0 < infDist j A := (hA.notMem_iff_infDist_pos hne).1 hj
  have hbound : ∀ z, dist z j < min (infDist j A / 4) (δ / 8) → ∀ a ∈ A,
      infDist j A ≤ 4 / 3 * dist z a := by
    intro z hz a ha
    have h1 := infDist_le_dist_of_mem ha (x := j)
    have h2 := dist_triangle_left j a z
    have h3 := hz.trans_le (min_le_left _ _)
    linarith
  refine ⟨min (infDist j A / 4) (δ / 8), lt_min (by positivity) (by positivity), ?_⟩
  rcases lt_or_ge (infDist j A) (δ / 8) with h | h
  · obtain ⟨p, hp, hjp⟩ := (infDist_lt_iff hne).1 (show infDist j A < 2 * infDist j A by linarith)
    refine ⟨p, fun z hz => ?_⟩
    have h1 := dist_triangle z j p
    have h2 := hz.trans_le (min_le_left _ _)
    refine ⟨by linarith, fun a ha _ => ⟨hp, ?_⟩⟩
    have h3 := hbound z hz a ha
    linarith
  · refine ⟨j, fun z hz => ⟨by linarith [hz.trans_le (min_le_right _ _)], fun a ha haz => ?_⟩⟩
    have h3 := hbound z hz a ha
    exfalso
    linarith

/-! ### Lemma 5.3 -/

/-- **Lemma 5.3 of arXiv:2612.46767 (approximation relative to a closed set).** Let `X` be complete
with `λ`-centers below `D₀`. Let `Z` be a metric space, `A ⊆ Z` a closed subset, possibly empty,
and `h : Z → X` a function that is `(ε, δ)`-continuous for some `0 < ε ≤ D₀` and `δ > 0`, and whose
restriction to `A` is continuous. Then there is a continuous map `h' : Z → X` with `h' = h` on `A`
and `d(h'(z), h(z)) < ε / (1 - λ)` for all `z ∈ Z`. -/
theorem HasCenters.exists_continuous_approximation [CompleteSpace X] (hX : HasCenters X lam D₀)
    {Z : Type v} [MetricSpace Z] {A : Set Z} (hA : IsClosed A) {h : Z → X} {ε δ : ℝ} (hε : 0 < ε)
    (hεD : ε ≤ D₀) (hδ : 0 < δ) (hh : EpsDeltaContinuous ε δ h) (hhA : ContinuousOn h A) :
    ∃ h' : C(Z, X), (∀ z ∈ A, h' z = h z) ∧ ∀ z, dist (h' z) (h z) < ε / (1 - lam) := by
  classical
  obtain ⟨c⟩ := hX
  have hl := c.one_sub_pos
  have hl0 : 0 ≤ lam / (1 - lam) := div_nonneg c.lam_nonneg hl.le
  -- the partition of unity on the complement of `A`
  choose! r hr p hp using fun (j : Z) (hj : j ∉ A) => exists_radius_basePoint hA hδ hj
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate (X := (Aᶜ : Set Z)) isClosed_univ
    (fun j : (Aᶜ : Set Z) => ball j (r j)) (fun _ => isOpen_ball)
    fun z _ => Set.mem_iUnion.2 ⟨z, mem_ball_self (hr z z.2)⟩
  have hball : ∀ (z j : (Aᶜ : Set Z)), j ∈ ρ.finsupport z → dist (z : Z) j < r j := fun z j hj =>
    Nerve.mem_of_isSubordinate ρ hρ ((ρ.mem_finsupport z).1 hj)
  -- the values at the vertices of the nerve
  let f : (Aᶜ : Set Z) → X := fun j => h (p j)
  have hclose : ∀ z : (Aᶜ : Set Z), ∀ j ∈ ρ.finsupport z, ∀ k ∈ ρ.finsupport z,
      dist (f j) (f k) < ε := fun z j hj k hk => by
    refine hh _ _ ?_
    have h1 := (hp j j.2 z (hball z j hj)).1
    have h2 := (hp k k.2 z (hball z k hk)).1
    have h3 := dist_triangle_left (p j) (p k) (z : Z)
    linarith
  have hf : CenterMap.IsAdmissible D₀ (Nerve.partitionNerve ρ) f := by
    intro σ hσ
    rcases hσ.2 with ⟨a, -, ha⟩ | ⟨i, rfl⟩
    · exact (diam_image_lt σ f hε fun j hj k hk => hclose a j (ha hj) k (ha hk)).trans_le hεD
    · simpa using c.pos
  let E := (c.realize (Nerve.partitionNerve ρ) f hf).comp (Nerve.partitionNerveMap ρ)
  have hE : ∀ (z : (Aᶜ : Set Z)) {e : ℝ}, e < D₀ →
      (∀ j ∈ ρ.finsupport z, ∀ k ∈ ρ.finsupport z, dist (f j) (f k) ≤ e) →
      ∀ j ∈ ρ.finsupport z, dist (E z) (f j) ≤ lam / (1 - lam) * e := by
    intro z e he h1 j hj
    exact c.dist_realize_le hf _ he (by simpa using h1) (by simpa using hj)
  have hne : ∀ z : (Aᶜ : Set Z), (ρ.finsupport z).Nonempty := fun z => by
    simpa using support_nonempty _ (Nerve.partitionNerveMap ρ z)
  let g : Z → X := fun z => if hz : z ∈ A then h z else E ⟨z, hz⟩
  have hgA : ∀ z ∈ A, g z = h z := fun z hz => dite_eq_left hz
  have hgE : ∀ z : (Aᶜ : Set Z), g z = E z := fun z => dite_eq_right z.2
  have hgc : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro a
    by_cases ha : a ∈ A
    · -- continuity at a point of `A`
      rw [Metric.continuousAt_iff]
      intro ε' hε'
      set M := 2 * (lam / (1 - lam)) + 1 with hM
      have hMpos : 0 < M := by positivity
      obtain ⟨ε₁, hε₁, hε₁D, hε₁'⟩ : ∃ ε₁ > 0, 2 * ε₁ ≤ D₀ ∧ M * ε₁ ≤ ε' := by
        refine ⟨min (D₀ / 2) (ε' / M), lt_min (half_pos c.pos) (div_pos hε' hMpos), ?_, ?_⟩
        · linarith [min_le_left (D₀ / 2) (ε' / M)]
        · calc M * min (D₀ / 2) (ε' / M) ≤ M * (ε' / M) :=
                mul_le_mul_of_nonneg_left (min_le_right _ _) hMpos.le
            _ = ε' := mul_div_cancel₀ _ hMpos.ne'
      obtain ⟨θ, hθ, hhθ⟩ := Metric.continuousOn_iff.1 hhA a ha ε₁ hε₁
      refine ⟨min (θ / 4) (3 / 32 * δ), lt_min (by positivity) (by positivity), fun z hz => ?_⟩
      have hz1 := hz.trans_le (min_le_left _ _)
      have hz2 := hz.trans_le (min_le_right _ _)
      have hM1 : ε₁ ≤ M * ε₁ := le_mul_of_one_le_left hε₁.le (by linarith)
      rw [hgA a ha]
      by_cases hzA : z ∈ A
      · rw [hgA z hzA]
        exact ((hhθ z hzA (by linarith)).trans_le hM1).trans_le hε₁'
      · have hval : ∀ j ∈ ρ.finsupport (⟨z, hzA⟩ : (Aᶜ : Set Z)), dist (f j) (h a) < ε₁ := by
          intro j hj
          obtain ⟨h1, h2⟩ := (hp j j.2 z (hball ⟨z, hzA⟩ j hj)).2 a ha hz2
          refine hhθ _ h1 ?_
          have h3 := dist_triangle_left (p j) a z
          linarith
        obtain ⟨j, hj⟩ := hne ⟨z, hzA⟩
        obtain ⟨e, he0, he, hle⟩ := exists_lt_forall_dist_le
          (ρ.finsupport (⟨z, hzA⟩ : (Aᶜ : Set Z))) f
          (show 0 < 2 * ε₁ by linarith) fun u hu w hw => by
            have := dist_triangle_right (f u) (f w) (h a)
            linarith [hval u hu, hval w hw]
        have h1 := hE ⟨z, hzA⟩ (he.trans_le hε₁D) hle j hj
        have h2 := hval j hj
        have h3 := dist_triangle (E ⟨z, hzA⟩) (f j) (h a)
        have h4 : lam / (1 - lam) * e ≤ lam / (1 - lam) * (2 * ε₁) :=
          mul_le_mul_of_nonneg_left he.le hl0
        rw [hgE ⟨z, hzA⟩]
        refine lt_of_lt_of_le ?_ hε₁'
        rw [hM]
        linarith
    · -- continuity on the complement of `A`
      have h1 : ContinuousOn g (Aᶜ : Set Z) := by
        rw [continuousOn_iff_continuous_domRestrict]
        exact E.continuous.congr fun z => (hgE z).symm
      exact h1.continuousAt (hA.isOpen_compl.mem_nhds ha)
  refine ⟨⟨g, hgc⟩, hgA, fun z => ?_⟩
  change dist (g z) (h z) < _
  by_cases hz : z ∈ A
  · rw [hgA z hz, dist_self]
    positivity
  · obtain ⟨j, hj⟩ := hne ⟨z, hz⟩
    obtain ⟨e, he0, he, hle⟩ := exists_lt_forall_dist_le _ f hε (hclose ⟨z, hz⟩)
    have h1 := hE ⟨z, hz⟩ (he.trans_le hεD) hle j hj
    have h2 : dist (f j) (h z) < ε := hh _ _ (by
      have := (hp j j.2 z (hball ⟨z, hz⟩ j hj)).1
      rw [dist_comm]
      linarith)
    have h3 := dist_triangle (E ⟨z, hz⟩) (f j) (h z)
    have h4 : lam / (1 - lam) * e ≤ lam / (1 - lam) * ε := mul_le_mul_of_nonneg_left he.le hl0
    rw [hgE ⟨z, hz⟩]
    calc _ < lam / (1 - lam) * ε + ε := by linarith
      _ = ε / (1 - lam) := by field_simp; ring

/-! ### Corollary 5.4 -/

/-- Corollary 5.4 of arXiv:2612.46767 for a metric on `Y` with
`d(f₁(y), f₁(y')) ≤ d(y, y')`. -/
theorem HasCenters.exists_homotopy_of_dist_le_of_metricSpace [CompleteSpace X]
    (hX : HasCenters X lam D₀) {Y : Type v} [MetricSpace Y] {f₁ f₂ : C(Y, X)}
    (hf₁ : ∀ y y', dist (f₁ y) (f₁ y') ≤ dist y y') {η : ℝ} (hη0 : 0 ≤ η)
    (hη : ∀ y, dist (f₁ y) (f₂ y) ≤ η) {ε : ℝ} (hηε : 2 * η < ε) (hε : ε ≤ D₀) :
    ∃ H : f₁.Homotopy f₂, ∀ (y : Y) (t : unitInterval),
      dist (H (t, y)) (f₁ y) < ε / (1 - lam) + η := by
  let h : unitInterval × Y → X := fun p => if (p.1 : ℝ) < 1 / 2 then f₁ p.2 else f₂ p.2
  have hh : ∀ p, dist (h p) (f₁ p.2) ≤ η := fun p => by
    by_cases hp : (p.1 : ℝ) < 1 / 2
    · rw [show h p = f₁ p.2 from ite_eq_left hp, dist_self]
      exact hη0
    · rw [show h p = f₂ p.2 from ite_eq_right hp, dist_comm]
      exact hη p.2
  have h0 : ∀ y, h (0, y) = f₁ y := fun y => by simp [h]
  have h1 : ∀ y, h (1, y) = f₂ y := fun y => ite_eq_right (by norm_num)
  let A : Set (unitInterval × Y) := ({0} ×ˢ Set.univ) ∪ ({1} ×ˢ Set.univ)
  have hA0 : IsClosed (({0} : Set unitInterval) ×ˢ (Set.univ : Set Y)) :=
    isClosed_singleton.prod isClosed_univ
  have hA1 : IsClosed (({1} : Set unitInterval) ×ˢ (Set.univ : Set Y)) :=
    isClosed_singleton.prod isClosed_univ
  have hcont : ContinuousOn h A := by
    refine ContinuousOn.union_of_isClosed ?_ ?_ hA0 hA1
    · refine (f₁.continuous.comp continuous_snd).continuousOn.congr ?_
      rintro ⟨t, y⟩ ⟨rfl, -⟩
      exact h0 y
    · refine (f₂.continuous.comp continuous_snd).continuousOn.congr ?_
      rintro ⟨t, y⟩ ⟨rfl, -⟩
      exact h1 y
  obtain ⟨H, hHA, hH⟩ := hX.exists_continuous_approximation (hA0.union hA1) (h := h) (ε := ε)
    (δ := ε - 2 * η) (by linarith) hε (by linarith) (fun p q hpq => by
      have h2 := dist_triangle4 (h p) (f₁ p.2) (f₁ q.2) (h q)
      have h3 := hh p
      have h4 := hh q
      rw [dist_comm] at h4
      have h5 := (hf₁ p.2 q.2).trans (le_max_right (dist p.1 q.1) _)
      have h6 : dist (f₁ p.2) (f₁ q.2) ≤ dist p q := h5
      linarith) hcont
  refine ⟨⟨H, fun y => ?_, fun y => ?_⟩, fun y t => ?_⟩
  · exact (hHA (0, y) (Or.inl ⟨rfl, trivial⟩)).trans (h0 y)
  · exact (hHA (1, y) (Or.inr ⟨rfl, trivial⟩)).trans (h1 y)
  · change dist (H (t, y)) (f₁ y) < _
    have h2 := dist_triangle (H (t, y)) (h (t, y)) (f₁ y)
    have h3 := hH (t, y)
    have h4 : dist (h (t, y)) (f₁ y) ≤ η := hh (t, y)
    linarith

/-- **Corollary 5.4 of arXiv:2612.46767 (close maps are homotopic), with the bound.** Let `X` be
complete with `λ`-centers below `D₀`, let `Y` be a metrizable space and let `f₁, f₂ : Y → X` be
continuous maps with `d(f₁(y), f₂(y)) ≤ η` for all `y`. For every `ε` with `2η < ε ≤ D₀` there is a
homotopy `H` from `f₁` to `f₂` with `d(H(y, t), f₁(y)) < ε / (1 - λ) + η` for all `(y, t)`. -/
theorem HasCenters.exists_homotopy_of_dist_le [CompleteSpace X] (hX : HasCenters X lam D₀)
    {Y : Type v} [TopologicalSpace Y] [TopologicalSpace.MetrizableSpace Y] {f₁ f₂ : C(Y, X)}
    {η : ℝ} (hη : ∀ y, dist (f₁ y) (f₂ y) ≤ η) {ε : ℝ} (hηε : 2 * η < ε) (hε : ε ≤ D₀) :
    ∃ H : f₁.Homotopy f₂, ∀ (y : Y) (t : unitInterval),
      dist (H (t, y)) (f₁ y) < ε / (1 - lam) + η := by
  rcases isEmpty_or_nonempty Y with hY | ⟨⟨y₀⟩⟩
  · obtain rfl : f₁ = f₂ := ContinuousMap.ext fun y => (hY.false y).elim
    exact ⟨ContinuousMap.Homotopy.refl f₁, fun y => (hY.false y).elim⟩
  -- the metric `max (d_Y(y, y')) (d(f₁(y), f₁(y')))`
  let m₀ := TopologicalSpace.metrizableSpaceMetric Y
  have hemb : IsEmbedding fun y : Y => (y, f₁ y) :=
    IsEmbedding.of_comp (by fun_prop) continuous_fst IsEmbedding.id
  let m := hemb.comapMetricSpace
  exact hX.exists_homotopy_of_dist_le_of_metricSpace (fun y y' => le_max_right _ _)
    (dist_nonneg.trans (hη y₀)) hη hηε hε

/-- **Corollary 5.4 of arXiv:2612.46767 (close maps are homotopic).** Let `X` be complete with
`λ`-centers below `D₀`, let `Y` be a metrizable space and let `f₁, f₂ : Y → X` be continuous maps
with `d(f₁(y), f₂(y)) ≤ η` for all `y`, where `2η < D₀`. Then `f₁ ≃ f₂`. -/
theorem HasCenters.homotopic_of_dist_le [CompleteSpace X] (hX : HasCenters X lam D₀)
    {Y : Type v} [TopologicalSpace Y] [TopologicalSpace.MetrizableSpace Y] {f₁ f₂ : C(Y, X)}
    {η : ℝ} (hη : ∀ y, dist (f₁ y) (f₂ y) ≤ η) (hηD : 2 * η < D₀) : f₁.Homotopic f₂ := by
  obtain ⟨H, -⟩ := hX.exists_homotopy_of_dist_le hη hηD le_rfl
  exact ⟨H⟩

end TopComb.SpacesWithCenters
