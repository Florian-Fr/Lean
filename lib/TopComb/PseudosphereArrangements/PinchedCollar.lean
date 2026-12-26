module

public import TopComb.PseudosphereArrangements.BallPairs
import Mathlib.Analysis.Convex.GaugeRescale

/-!
# Pushing along a pinched collar

Let `Q` be a normed space of finite dimension. The unit ball of `Q × ℝ` for the maximum norm is the
cylinder over the unit ball of `Q`. Let `P` be a closed subset of the cylinder that contains the
lower half `t ≤ 0` and a neighborhood of every point `(a, 0)` with `‖a‖ < 1`. Then `P` is
homeomorphic to its upper part `t ≥ 0` (`nonempty_homeomorph_inter_upper`).

For the proof let `δ` be a continuous function on the unit ball of `Q` that is zero on the sphere
and positive inside, such that `P` contains the points `(a, t)` with `t ≤ δ a`. These points form a
ball. The points with `0 ≤ t ≤ δ a` also form a ball, and there is a homeomorphism of the two balls
that is the identity on the graph of `δ`.
-/

@[expose] public section

open Set Metric Filter Topology

namespace TopComb.PseudosphereArrangements

variable {Q : Type*} [NormedAddCommGroup Q]

/-- The points `(a, t)` with `‖a‖ ≤ 1` and `c ≤ t ≤ δ a`. -/
def belowGraph (c : ℝ) (δ : Q → ℝ) : Set (Q × ℝ) := {x | ‖x.1‖ ≤ 1 ∧ c ≤ x.2 ∧ x.2 ≤ δ x.1}

theorem isClosed_belowGraph (c : ℝ) {δ : Q → ℝ} (hδ : Continuous δ) :
    IsClosed (belowGraph c δ) := by
  have h1 : IsClosed {x : Q × ℝ | ‖x.1‖ ≤ 1} := isClosed_le (by fun_prop) continuous_const
  have h2 : IsClosed {x : Q × ℝ | c ≤ x.2} := isClosed_le continuous_const continuous_snd
  have h3 : IsClosed {x : Q × ℝ | x.2 ≤ δ x.1} := isClosed_le continuous_snd (by fun_prop)
  exact h1.inter (h2.inter h3)

private theorem isCompact_cone [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] (c : ℝ) :
    IsCompact (belowGraph c fun a : Q => 1 - ‖a‖) := by
  refine isCompact_of_isClosed_isBounded (isClosed_belowGraph c (by fun_prop))
    (isBounded_iff_forall_norm_le.2 ⟨1 + |c|, fun x hx => ?_⟩)
  obtain ⟨h1, h2, h3⟩ := hx
  have h4 := norm_nonneg x.1
  have h5 := neg_abs_le c
  have h6 := abs_nonneg c
  refine max_le (by linarith) (abs_le.2 ⟨by linarith, by linarith⟩)

variable [NormedSpace ℝ Q]

private theorem convex_cone (c : ℝ) : Convex ℝ (belowGraph c fun a : Q => 1 - ‖a‖) := by
  rintro x ⟨h1, h2, h3⟩ y ⟨k1, k2, k3⟩ a b ha hb hab
  have h4 : ‖a • x.1 + b • y.1‖ ≤ a * ‖x.1‖ + b * ‖y.1‖ :=
    (norm_add_le _ _).trans_eq (by rw [norm_smul_of_nonneg ha, norm_smul_of_nonneg hb])
  refine ⟨?_, ?_, ?_⟩
  · change ‖a • x.1 + b • y.1‖ ≤ 1
    nlinarith
  · change c ≤ a * x.2 + b * y.2
    have : c = a * c + b * c := by rw [← add_mul, hab, one_mul]
    nlinarith
  · change a * x.2 + b * y.2 ≤ 1 - ‖a • x.1 + b • y.1‖
    dsimp only at h3 k3
    nlinarith

omit [NormedSpace ℝ Q] in
private theorem mem_interior_cone {c : ℝ} (hc : c ≤ 0) :
    ((0, 1 / 2) : Q × ℝ) ∈ interior (belowGraph c fun a : Q => 1 - ‖a‖) := by
  refine mem_interior.2 ⟨ball (0, 1 / 2) (1 / 4), fun x hx => ?_, isOpen_ball,
    mem_ball_self (by norm_num)⟩
  rw [mem_ball, Prod.dist_eq, max_lt_iff, dist_zero_right, Real.dist_eq, abs_lt] at hx
  obtain ⟨h1, h2, h3⟩ := hx
  dsimp only at h1 h2 h3
  exact ⟨by linarith, by linarith, by linarith⟩

omit [NormedSpace ℝ Q] in
private theorem mem_frontier_cone {c : ℝ} (hc : c ≤ 0) {a : Q} (ha : ‖a‖ ≤ 1) :
    ((a, 1 - ‖a‖) : Q × ℝ) ∈ frontier (belowGraph c fun a : Q => 1 - ‖a‖) := by
  have h1 : ((a, 1 - ‖a‖) : Q × ℝ) ∈ belowGraph c fun a : Q => 1 - ‖a‖ :=
    ⟨ha, by dsimp only; linarith, le_rfl⟩
  refine ⟨subset_closure h1, fun h => ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 h)
  have h2 : ((a, 1 - ‖a‖ + ε / 2) : Q × ℝ) ∈ ball ((a, 1 - ‖a‖) : Q × ℝ) ε := by
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨by simpa using hε, ?_⟩
    rw [Real.dist_eq, show 1 - ‖a‖ + ε / 2 - (1 - ‖a‖) = ε / 2 by ring, abs_of_pos (by linarith)]
    linarith
  have h3 := (hball h2).2.2
  dsimp only at h3
  linarith

variable [FiniteDimensional ℝ Q]

/-- A homeomorphism that carries the ball `-1 ≤ t ≤ 1 - ‖a‖` to the ball `0 ≤ t ≤ 1 - ‖a‖` and is
the identity on the common part `t = 1 - ‖a‖` of their boundaries. -/
private theorem exists_homeomorph_cone :
    ∃ α : Q × ℝ ≃ₜ Q × ℝ, BijOn α (belowGraph (-1) fun a : Q => 1 - ‖a‖)
      (belowGraph 0 fun a : Q => 1 - ‖a‖) ∧ ∀ a : Q, ‖a‖ ≤ 1 → α (a, 1 - ‖a‖) = (a, 1 - ‖a‖) := by
  set o : Q × ℝ := (0, 1 / 2)
  set s : ℝ → Set (Q × ℝ) := fun c => (fun x => x + o) ⁻¹' belowGraph c fun a : Q => 1 - ‖a‖
  have hsc : ∀ c, Convex ℝ (s c) := fun c => (convex_cone c).translate_preimage_left o
  have hs0 : ∀ c ≤ 0, s c ∈ 𝓝 0 := fun c hc => by
    have h1 := mem_interior_iff_mem_nhds.1 (mem_interior_cone (Q := Q) hc)
    exact (Homeomorph.addRight o).continuous.continuousAt.preimage_mem_nhds
      (by simpa [o] using h1)
  have hscl : ∀ c, IsClosed (s c) := fun c =>
    (isClosed_belowGraph c (by fun_prop)).preimage (by fun_prop)
  have hsb : ∀ c, Bornology.IsVonNBounded ℝ (s c) := fun c => by
    have h1 : IsCompact (s c) := (Homeomorph.addRight o).isCompact_preimage.2 (isCompact_cone c)
    exact NormedSpace.isVonNBounded_of_isBounded _ h1.isBounded
  let β := gaugeRescaleHomeomorph (s (-1)) (s 0) (hsc _) (hs0 _ (by norm_num)) (hsb _) (hsc _)
    (hs0 _ le_rfl) (hsb _)
  have hβ : β '' s (-1) = s 0 := by
    have h1 := image_gaugeRescaleHomeomorph_closure (hsc (-1)) (hs0 _ (by norm_num)) (hsb _)
      (hsc 0) (hs0 _ le_rfl) (hsb _)
    rwa [(hscl _).closure_eq, (hscl _).closure_eq] at h1
  refine ⟨((Homeomorph.addRight (-o)).trans β).trans (Homeomorph.addRight o), ?_, fun a ha => ?_⟩
  · refine ⟨fun x hx => ?_, (Homeomorph.injective _).injOn, fun y hy => ?_⟩
    · have h1 : x + -o ∈ s (-1) := by simpa [s] using hx
      exact (hβ.subset ⟨_, h1, rfl⟩ : β (x + -o) ∈ s 0)
    · have h1 : y + -o ∈ s 0 := by simpa [s] using hy
      obtain ⟨z, hz, hzy⟩ := hβ.superset h1
      refine ⟨z + o, hz, ?_⟩
      simp only [Homeomorph.trans_apply, Homeomorph.coe_addRight, add_neg_cancel_right, hzy,
        neg_add_cancel_right]
  · -- both gauges are `1` on the common part of the boundaries
    have h1 : ∀ c ≤ 0, gauge (s c) ((a, 1 - ‖a‖) + -o) = 1 := by
      intro c hc
      rw [gauge_eq_one_iff_mem_frontier (hsc c) (hs0 c hc)]
      have h2 : frontier (s c) = (Homeomorph.addRight o) ⁻¹' frontier
          (belowGraph c fun a : Q => 1 - ‖a‖) := ((Homeomorph.addRight o).preimage_frontier _).symm
      rw [h2]
      simpa using mem_frontier_cone hc ha
    have h3 : β ((a, 1 - ‖a‖) + -o) = (a, 1 - ‖a‖) + -o := by
      change gaugeRescale _ _ _ = _
      rw [gaugeRescale, h1 _ (by norm_num), h1 _ le_rfl, div_one, one_smul]
    simp only [Homeomorph.trans_apply, Homeomorph.coe_addRight, h3, neg_add_cancel_right]

omit [FiniteDimensional ℝ Q] [NormedSpace ℝ Q] in
/-- Rescaling of the part above zero. -/
private theorem exists_rescale {δ : Q → ℝ} (hδ : Continuous δ) (h0 : ∀ a, ‖a‖ = 1 → δ a = 0)
    (h1 : ∀ a, ‖a‖ < 1 → 0 < δ a) (h2 : ∀ a, ‖a‖ ≤ 1 → δ a ≤ 1 - ‖a‖) :
    ∃ γ : Q × ℝ → Q × ℝ, ContinuousOn γ (belowGraph (-1) fun a : Q => 1 - ‖a‖) ∧
      (∀ c ≤ 0, BijOn γ (belowGraph c fun a : Q => 1 - ‖a‖) (belowGraph c δ)) ∧
      ∀ a, ‖a‖ ≤ 1 → γ (a, 1 - ‖a‖) = (a, δ a) := by
  let r : Q → ℝ := fun a => δ a / (1 - ‖a‖)
  let γ : Q × ℝ → Q × ℝ := fun x => (x.1, min x.2 0 + max x.2 0 * r x.1)
  have hr0 : ∀ a, ‖a‖ < 1 → 0 < r a := fun a ha => div_pos (h1 a ha) (by linarith)
  have hrδ : ∀ a, ‖a‖ < 1 → (1 - ‖a‖) * r a = δ a := fun a ha =>
    mul_div_cancel₀ _ (by linarith : 1 - ‖a‖ ≠ 0)
  have hrn : ∀ a, ‖a‖ ≤ 1 → 0 ≤ r a ∧ r a ≤ 1 := by
    intro a ha
    rcases ha.eq_or_lt with h | h
    · simp [r, h]
    · exact ⟨(hr0 a h).le, (div_le_one (by linarith)).2 (h2 a ha)⟩
  have hneg : ∀ a t, t ≤ 0 → γ (a, t) = (a, t) := fun a t ht => by
    simp [γ, min_eq_left ht, max_eq_right ht]
  have hpos : ∀ a t, 0 ≤ t → γ (a, t) = (a, t * r a) := fun a t ht => by
    simp [γ, min_eq_right ht, max_eq_left ht]
  refine ⟨γ, ?_, fun c hc => ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x hx
    refine ContinuousWithinAt.prodMk continuous_fst.continuousWithinAt ?_
    have h3 : ContinuousWithinAt (fun x : Q × ℝ => min x.2 0)
      (belowGraph (-1) fun a : Q => 1 - ‖a‖) x := by fun_prop
    refine h3.add ?_
    rcases hx.1.lt_or_eq with h | h
    · have h4 : ContinuousAt (fun x : Q × ℝ => r x.1) x :=
        (hδ.comp continuous_fst).continuousAt.div (by fun_prop) (by linarith : 1 - ‖x.1‖ ≠ 0)
      exact ((by fun_prop : ContinuousAt (fun x : Q × ℝ => max x.2 0) x).mul h4).continuousWithinAt
    · have h4 : max x.2 0 = 0 := max_eq_right (hx.2.2.trans (by dsimp only; linarith))
      have h5 : Tendsto (fun x : Q × ℝ => max x.2 0)
          (𝓝[belowGraph (-1) fun a : Q => 1 - ‖a‖] x) (𝓝 0) := by
        have : ContinuousWithinAt (fun x : Q × ℝ => max x.2 0)
          (belowGraph (-1) fun a : Q => 1 - ‖a‖) x := by fun_prop
        rw [ContinuousWithinAt, h4] at this
        exact this
      rw [ContinuousWithinAt, h4, zero_mul]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h5 ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with y hy
        exact mul_nonneg (le_max_right _ _) (hrn _ hy.1).1
      · filter_upwards [self_mem_nhdsWithin] with y hy
        exact mul_le_of_le_one_right (le_max_right _ _) (hrn _ hy.1).2
  · rintro ⟨a, t⟩ ⟨ha, hct, ht⟩
    dsimp only at ha hct ht
    rcases le_total t 0 with h | h
    · rw [hneg a t h]
      refine ⟨ha, hct, h.trans ?_⟩
      rcases ha.eq_or_lt with h' | h'
      · exact (h0 a h').ge
      · exact (h1 a h').le
    · rw [hpos a t h]
      refine ⟨ha, hc.trans (mul_nonneg h (hrn a ha).1), ?_⟩
      change t * r a ≤ δ a
      rcases ha.eq_or_lt with h' | h'
      · rw [show t = 0 by linarith, zero_mul, h0 a h']
      · rw [← hrδ a h']
        exact mul_le_mul_of_nonneg_right ht (hr0 a h').le
  · rintro ⟨a, t⟩ ⟨ha, -, ht⟩ ⟨a', t'⟩ ⟨-, -, ht'⟩ h
    obtain rfl : a = a' := congrArg Prod.fst h
    dsimp only at ha ht ht'
    refine Prod.ext rfl ?_
    change t = t'
    rcases ha.eq_or_lt with h' | h'
    · have k1 : t ≤ 0 := by linarith
      have k2 : t' ≤ 0 := by linarith
      rw [hneg a t k1, hneg a t' k2] at h
      exact congrArg Prod.snd h
    · have h5 := hr0 a h'
      rcases le_total t 0 with k1 | k1 <;> rcases le_total t' 0 with k2 | k2
      · rw [hneg a t k1, hneg a t' k2] at h
        exact congrArg Prod.snd h
      · rw [hneg a t k1, hpos a t' k2] at h
        have h6 : t = t' * r a := congrArg Prod.snd h
        have h7 : t' * r a = 0 := le_antisymm (h6 ▸ k1) (mul_nonneg k2 h5.le)
        have h8 : t' = 0 := (mul_eq_zero.1 h7).resolve_right h5.ne'
        rw [h6, h7, h8]
      · rw [hpos a t k1, hneg a t' k2] at h
        have h6 : t * r a = t' := congrArg Prod.snd h
        have h7 : t * r a = 0 := le_antisymm (h6 ▸ k2) (mul_nonneg k1 h5.le)
        have h8 : t = 0 := (mul_eq_zero.1 h7).resolve_right h5.ne'
        rw [← h6, h7, h8]
      · rw [hpos a t k1, hpos a t' k2] at h
        exact mul_right_cancel₀ h5.ne' (congrArg Prod.snd h)
  · rintro ⟨a, t⟩ ⟨ha, hct, ht⟩
    dsimp only at ha hct ht
    rcases le_total t 0 with h | h
    · exact ⟨(a, t), ⟨ha, hct, h.trans (by dsimp only; linarith)⟩, hneg a t h⟩
    · rcases ha.eq_or_lt with h' | h'
      · have : t = 0 := le_antisymm (ht.trans (h0 a h').le) h
        exact ⟨(a, t), ⟨ha, hct, by dsimp only; linarith⟩, hneg a t this.le⟩
      · have h5 := hr0 a h'
        refine ⟨(a, t / r a), ⟨ha, hc.trans (div_nonneg h h5.le), ?_⟩, ?_⟩
        · change t / r a ≤ 1 - ‖a‖
          rw [div_le_iff₀ h5, hrδ a h']
          exact ht
        · rw [hpos _ _ (div_nonneg h h5.le), div_mul_cancel₀ _ h5.ne']
  · intro a ha
    rw [hpos _ _ (by linarith)]
    rcases ha.eq_or_lt with h' | h'
    · simp [h', h0 a h']
    · rw [hrδ a h']

/-- **Pushing along a pinched collar.** Let `P` be a closed subset of the cylinder
`‖a‖ ≤ 1`, `|t| ≤ 1` that contains the lower half and a neighborhood of every point `(a, 0)` with
`‖a‖ < 1`. Then `P` is homeomorphic to its upper part. -/
theorem nonempty_homeomorph_inter_upper {P : Set (Q × ℝ)} (hP : IsClosed P)
    (h1 : ∀ x ∈ P, ‖x.1‖ ≤ 1 ∧ -1 ≤ x.2 ∧ x.2 ≤ 1)
    (h2 : ∀ x : Q × ℝ, ‖x.1‖ ≤ 1 → -1 ≤ x.2 → x.2 ≤ 0 → x ∈ P)
    (h3 : ∀ a : Q, ‖a‖ < 1 → (a, 0) ∈ interior P) : Nonempty (P ≃ₜ {x ∈ P | 0 ≤ x.2}) := by
  have hne : ((interior P)ᶜ : Set (Q × ℝ)).Nonempty := ⟨(0, 2), fun h => by
    have := (h1 _ (interior_subset h)).2.2
    norm_num at this⟩
  -- the height of the collar
  let δ : Q → ℝ := fun a => min (infDist ((a, 0) : Q × ℝ) (interior P)ᶜ / 2) (1 - ‖a‖)
  have hδ : Continuous δ :=
    (((continuous_infDist_pt _).comp (by fun_prop)).div_const 2).min (by fun_prop)
  have hδ0 : ∀ a, ‖a‖ = 1 → δ a = 0 := fun a ha => by
    simp only [δ, ha, sub_self]
    exact min_eq_right (div_nonneg infDist_nonneg zero_le_two)
  have hδ1 : ∀ a, ‖a‖ < 1 → 0 < δ a := fun a ha => by
    refine lt_min (half_pos ?_) (by linarith)
    exact (isOpen_interior.isClosed_compl.notMem_iff_infDist_pos hne).1 fun h => h (h3 a ha)
  have hδ2 : ∀ a, ‖a‖ ≤ 1 → δ a ≤ 1 - ‖a‖ := fun a _ => min_le_right _ _
  have hδn : ∀ a, ‖a‖ ≤ 1 → 0 ≤ δ a := fun a ha =>
    ha.eq_or_lt.elim (fun h => (hδ0 a h).ge) fun h => (hδ1 a h).le
  have hsub : belowGraph (-1) δ ⊆ P := by
    rintro ⟨a, t⟩ ⟨ha, ht, htδ⟩
    dsimp only at ha ht htδ
    rcases le_or_gt t 0 with h | h
    · exact h2 _ ha ht h
    · by_contra hcon
      have h5 := infDist_le_dist_of_mem (x := ((a, 0) : Q × ℝ))
        (show ((a, t) : Q × ℝ) ∈ (interior P)ᶜ from fun h => hcon (interior_subset h))
      rw [Prod.dist_eq, dist_self, Real.dist_eq, zero_sub, abs_neg, abs_of_pos h,
        max_eq_right h.le] at h5
      have h6 := htδ.trans (min_le_left _ _)
      linarith
  obtain ⟨α, hα, hα1⟩ := exists_homeomorph_cone (Q := Q)
  obtain ⟨γ, hγ, hγb, hγ1⟩ := exists_rescale hδ hδ0 hδ1 hδ2
  have htop : ∀ c ≤ 0, ∀ a : Q, ‖a‖ ≤ 1 →
      ((a, 1 - ‖a‖) : Q × ℝ) ∈ belowGraph c fun a : Q => 1 - ‖a‖ := fun c hc a ha =>
    ⟨ha, by dsimp only; linarith, le_rfl⟩
  -- the inverse of `γ`
  obtain ⟨e, he⟩ := exists_homeomorph_of_bijOn (isCompact_cone (Q := Q) (-1)) hγ
    (hγb (-1) (by norm_num))
  obtain ⟨g, hg, hgb, hge⟩ := exists_bijOn_of_homeomorph e.symm ⟨_, htop (-1) (by norm_num) 0
    (by simp)⟩
  have hγg : ∀ x ∈ belowGraph (-1) δ, γ (g x) = x := fun x hx => by
    rw [hge ⟨x, hx⟩, ← he, e.apply_symm_apply]
  have hgtop : ∀ a : Q, ‖a‖ ≤ 1 → g (a, δ a) = (a, 1 - ‖a‖) := fun a ha => by
    have h5 : ((a, δ a) : Q × ℝ) ∈ belowGraph (-1) δ :=
      ⟨ha, by dsimp only; linarith [hδn a ha], le_rfl⟩
    refine (hγb (-1) (by norm_num)).injOn (hgb.mapsTo h5) (htop _ (by norm_num) a ha) ?_
    rw [hγg _ h5, hγ1 a ha]
  have hsub0 : belowGraph 0 (fun a : Q => 1 - ‖a‖) ⊆ belowGraph (-1) fun a : Q => 1 - ‖a‖ :=
    fun x hx => ⟨hx.1, by linarith [hx.2.1], hx.2.2⟩
  let f₁ : Q × ℝ → Q × ℝ := fun x => γ (α (g x))
  have hf₁top : ∀ a : Q, ‖a‖ ≤ 1 → f₁ (a, δ a) = (a, δ a) := fun a ha => by
    simp only [f₁, hgtop a ha, hα1 a ha, hγ1 a ha]
  have hf₁c : ContinuousOn f₁ (belowGraph (-1) δ) :=
    (hγ.mono hsub0).comp (α.continuous.comp_continuousOn hg) fun x hx => hα.mapsTo (hgb.mapsTo hx)
  have hf₁b : BijOn f₁ (belowGraph (-1) δ) (belowGraph 0 δ) :=
    (hγb 0 le_rfl).comp (hα.comp hgb)
  let U : Set (Q × ℝ) := {x ∈ P | δ x.1 ≤ x.2}
  have hU : IsClosed U := hP.inter (isClosed_le (by fun_prop) continuous_snd)
  obtain ⟨f, hf, hfb, -, -⟩ := exists_union (isClosed_belowGraph (-1) hδ) hU hf₁c continuousOn_id
    hf₁b (bijOn_id U) (fun x hx => by
      obtain ⟨a, t⟩ := x
      obtain rfl : t = δ a := le_antisymm hx.1.2.2 hx.2.2
      exact hf₁top a hx.1.1) (fun x hx hxU => by
      have h5 := hf₁b.mapsTo hx
      have h6 : (f₁ x).2 = δ (f₁ x).1 := le_antisymm h5.2.2 hxU.2
      have h7 : f₁ (f₁ x) = f₁ x := by
        have h8 := hf₁top (f₁ x).1 h5.1
        rwa [← h6] at h8
      have h9 : f₁ x ∈ belowGraph (-1) δ := ⟨h5.1, by linarith [h5.2.1], h5.2.2⟩
      rwa [hf₁b.injOn h9 hx h7] at hxU)
  have e1 : belowGraph (-1) δ ∪ U = P := by
    refine Subset.antisymm (union_subset hsub fun x hx => hx.1) fun x hx => ?_
    obtain ⟨h5, h6, -⟩ := h1 x hx
    exact (le_total x.2 (δ x.1)).imp (fun h => ⟨h5, h6, h⟩) fun h => ⟨hx, h⟩
  have e2 : belowGraph 0 δ ∪ U = {x ∈ P | 0 ≤ x.2} := by
    refine Subset.antisymm (union_subset (fun x hx => ?_) fun x hx => ⟨hx.1, ?_⟩) fun x hx => ?_
    · exact ⟨hsub ⟨hx.1, by linarith [hx.2.1], hx.2.2⟩, hx.2.1⟩
    · exact (hδn _ (h1 x hx.1).1).trans hx.2
    · exact (le_total x.2 (δ x.1)).imp (fun h => ⟨(h1 x hx.1).1, hx.2, h⟩) fun h => ⟨hx.1, h⟩
  rw [e1] at hf hfb
  rw [e2] at hfb
  have hPc : IsCompact P := isCompact_of_isClosed_isBounded hP
    (isBounded_iff_forall_norm_le.2 ⟨1, fun x hx => max_le (h1 x hx).1 (abs_le.2 (h1 x hx).2)⟩)
  exact ⟨(exists_homeomorph_of_bijOn hPc hf hfb).choose⟩

end TopComb.PseudosphereArrangements
