import SphericalRips.RipsJoinDecApprox
import SphericalRips.RipsJoinDecWeq
import TopComb.MetricThickening.LinearHomotopy
import TopComb.MetricThickening.CommonSupport
import TopComb.MetricThickening.FewAtoms
import TopComb.MetricThickening.Continuity

/-!
# The law spaces `B_N(b)` (manuscript, §`subsec:compare`)

`lawSpace n N b` is the space `B_N(b)` of balanced probability measures on `S^n` with at most `N`
atoms and support of diameter at most `b`, with the `1`-Wasserstein metric. It is compact
(`isCompact_lawSpace`). The law of a point of the zero slice with support in a finite set is a
continuous function of the point (`continuous_lawOf`), and straight segments of laws stay in a law
space (`mix_mem_lawSpace`).
-/

noncomputable section

open Set Topology Filter Real AbstractSimplicialComplex TopComb TopComb.Nerve TopComb.Rips
open TopComb.FiniteProbability
open scoped RealInnerProductSpace unitInterval

namespace SphericalRips.JoinDec

open Law

variable {n : ℕ}

/-- **The law space `B_N(b)`.** -/
def lawSpace (n N : ℕ) (b : ℝ) : Set (FiniteProbability (GeoSphere n)) :=
  {q | q.weights.support.card ≤ N ∧ lawMean q = 0 ∧
    ∀ x ∈ q.weights.support, ∀ y ∈ q.weights.support, dist x y ≤ b}

theorem inner_lawMean (v : Eu (n + 1)) (q : FiniteProbability (GeoSphere n)) :
    ⟪v, lawMean q⟫ = linearExt (fun x => ⟪v, Eg x⟫) q := by
  simp only [lawMean, linearExt, Finsupp.sum, inner_sum, inner_smul_right]

theorem isClosed_lawMean_eq_zero :
    IsClosed {q : FiniteProbability (GeoSphere n) | lawMean q = 0} := by
  have : {q : FiniteProbability (GeoSphere n) | lawMean q = 0} =
      ⋂ v : Eu (n + 1), {q | linearExt (fun x => ⟪v, Eg x⟫) q = 0} := by
    ext q
    simp only [mem_ofPred_eq, mem_iInter, ← inner_lawMean]
    constructor
    · intro h v; rw [h, inner_zero_right]
    · intro h
      have := h (lawMean q)
      rwa [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at this
  rw [this]
  refine isClosed_iInter fun v => isClosed_eq (continuous_linearExt ?_ ?_) continuous_const
  · exact continuous_const.inner (continuous_subtype_val.comp
      (GeoSphere.homeomorph n).continuous)
  · refine ⟨‖v‖, fun x => ?_⟩
    have := abs_real_inner_le_norm v (Eg x)
    rwa [norm_Eg, mul_one] at this

/-- Atoms of a law persist in nearby laws (a restatement of `eventually_atoms_near`). -/
theorem eventually_atoms_near' (q : FiniteProbability (GeoSphere n)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q' in 𝓝 q, ∀ x ∈ q.weights.support, ∃ x' ∈ q'.weights.support, dist x x' < ε :=
  eventually_atoms_near continuous_id q hε

theorem isClosed_card_le (N : ℕ) :
    IsClosed {q : FiniteProbability (GeoSphere n) | q.weights.support.card ≤ N} := by
  classical
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro q hq
  simp only [mem_compl_iff, mem_ofPred_eq, not_le] at hq
  set S := q.weights.support
  obtain ⟨δ, hδ, hsep⟩ : ∃ δ > 0, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2 * δ ≤ dist x y := by
    set T := (S ×ˢ S).filter (fun p => p.1 ≠ p.2)
    by_cases hT : T.Nonempty
    · have hpos : 0 < T.inf' hT (fun p => dist p.1 p.2) := by
        rw [Finset.lt_inf'_iff]
        exact fun p hp => dist_pos.2 (Finset.mem_filter.1 hp).2
      refine ⟨T.inf' hT (fun p => dist p.1 p.2) / 2, half_pos hpos, fun x hx y hy hxy => ?_⟩
      have := Finset.inf'_le (fun p : GeoSphere n × GeoSphere n => dist p.1 p.2)
        (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hx, hy⟩, hxy⟩ : (x, y) ∈ T)
      simp only at this
      linarith
    · exact ⟨1, one_pos, fun x hx y hy hxy => absurd ⟨(x, y), Finset.mem_filter.2
        ⟨Finset.mem_product.2 ⟨hx, hy⟩, hxy⟩⟩ hT⟩
  filter_upwards [eventually_atoms_near' q hδ] with q' hq'
  simp only [mem_compl_iff, mem_ofPred_eq, not_le]
  choose! φ hφ hφd using hq'
  refine hq.trans_le (Finset.card_le_card_of_injOn φ (fun x hx => hφ x hx) fun x hx y hy hxy => ?_)
  by_contra hne
  have h1 := hφd x hx
  have h2 := hφd y hy
  rw [hxy] at h1
  have := hsep x hx y hy hne
  have := dist_triangle x (φ y) y
  rw [dist_comm (φ y) y] at this
  linarith

theorem isClosed_diam_le (b : ℝ) :
    IsClosed {q : FiniteProbability (GeoSphere n) |
      ∀ x ∈ q.weights.support, ∀ y ∈ q.weights.support, dist x y ≤ b} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro q hq
  simp only [mem_compl_iff, mem_ofPred_eq, not_forall, not_le, exists_prop] at hq
  obtain ⟨x, hx, y, hy, hxy⟩ := hq
  have hδ : 0 < (dist x y - b) / 2 := by linarith
  filter_upwards [eventually_atoms_near' q hδ] with q' hq'
  simp only [mem_compl_iff, mem_ofPred_eq, not_forall, not_le, exists_prop]
  obtain ⟨x', hx', hxx'⟩ := hq' x hx
  obtain ⟨y', hy', hyy'⟩ := hq' y hy
  refine ⟨x', hx', y', hy', ?_⟩
  have := dist_triangle4 x x' y' y
  rw [dist_comm y' y] at this
  linarith

theorem isClosed_lawSpace (N : ℕ) (b : ℝ) : IsClosed (lawSpace n N b) := by
  have h : lawSpace n N b = {q : FiniteProbability (GeoSphere n) | q.weights.support.card ≤ N} ∩
      {q | lawMean q = 0} ∩
      {q | ∀ x ∈ q.weights.support, ∀ y ∈ q.weights.support, dist x y ≤ b} := by
    ext q; simp only [lawSpace, mem_inter_iff, mem_ofPred_eq, and_assoc]
  rw [h]
  exact ((isClosed_card_le N).inter isClosed_lawMean_eq_zero).inter (isClosed_diam_le b)

/-- **`B_N(b)` is compact.** -/
theorem isCompact_lawSpace (N : ℕ) (b : ℝ) : IsCompact (lawSpace n N b) := by
  have : CompactSpace (GeoSphere n) := (GeoSphere.homeomorph n).symm.compactSpace
  set S : Set (MetricThickening (GeoSphere n) b) := {μ | μ.toFiniteProbability ∈ lawSpace n N b}
  have hS : IsClosed S :=
    (isClosed_lawSpace N b).preimage MetricThickening.isometry_toFiniteProbability.continuous
  have hSc := MetricThickening.isCompact_of_isClosed_of_card_support_le hS N fun μ hμ => hμ.1
  convert hSc.image MetricThickening.isometry_toFiniteProbability.continuous using 1
  ext q
  constructor
  · intro hq
    exact ⟨⟨q, hq.2.2⟩, hq, rfl⟩
  · rintro ⟨μ, hμ, rfl⟩
    exact hμ

instance (N : ℕ) (b : ℝ) : CompactSpace (lawSpace n N b) :=
  isCompact_iff_compactSpace.1 (isCompact_lawSpace N b)

/-! ## Mixtures -/

theorem lawMean_mix (s : I) (q q' : FiniteProbability (GeoSphere n)) :
    lawMean (mix s q q') = (1 - (s : ℝ)) • lawMean q + (s : ℝ) • lawMean q' := by
  have hl : ∀ p : FiniteProbability (GeoSphere n), lawMean p =
      Finsupp.linearCombination ℝ Eg p.weights := fun p =>
    (Finsupp.linearCombination_apply ℝ p.weights).symm
  rw [hl, hl, hl, weights_mix, map_add, map_smul, map_smul]

open Classical in
/-- **A straight segment between two laws stays in a law space.** -/
theorem mix_mem_lawSpace {N₁ N₂ : ℕ} {b : ℝ} (s : I) {q q' : FiniteProbability (GeoSphere n)}
    (hq : q.weights.support.card ≤ N₁) (hq' : q'.weights.support.card ≤ N₂)
    (h0 : lawMean q = 0) (h0' : lawMean q' = 0)
    (hd : ∀ x ∈ q.weights.support ∪ q'.weights.support,
      ∀ y ∈ q.weights.support ∪ q'.weights.support, dist x y ≤ b) :
    mix s q q' ∈ lawSpace n (N₁ + N₂) b := by
  classical
  have hsub : (mix s q q').weights.support ⊆ q.weights.support ∪ q'.weights.support := by
    intro x hx
    have := support_mix_subset s q q' (Finset.mem_coe.2 hx)
    simpa using this
  refine ⟨(Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (add_le_add hq hq')), ?_, fun x hx y hy => hd x (hsub hx) y (hsub hy)⟩
  rw [lawMean_mix, h0, h0', smul_zero, smul_zero, add_zero]

end SphericalRips.JoinDec
