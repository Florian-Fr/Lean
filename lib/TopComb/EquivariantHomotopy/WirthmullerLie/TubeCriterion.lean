module

public import TopComb.EquivariantHomotopy.WirthmullerLie.OrbitTube
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Tubular neighbourhoods of orbits from the inverse function theorem

Let `G` be a compact group, `H` a closed subgroup, `L` a representation of `H` with invariant norm
and `σ : L → G` a continuous map with `σ(0) = e`, `σ(h l) = h σ(l) h⁻¹` and `σ(-l) = σ(l)⁻¹` such
that the sets `σ(B) H` are open for small open balls `B` about `0`. Let `V` be a representation of
`G` and `v ∈ V` a point with isotropy group `H`, and let `e : L ⊕ W ≅ V` be an `H`-isomorphism such
that the map `(l, w) ↦ σ(l)(v + e(0, w)) - v` has the derivative `e` at `0`.

`TopComb.exists_orbitTube_of_hasStrictFDerivAt`: for each sufficiently small `r > 0` the map
`l ↦ σ(r l)` is a local section of `G → G/H` (`TopComb.LocalSection`), and the balls of radius `r`
in `W` give a tubular neighbourhood of the orbit of `v` (`TopComb.OrbitTube`). This is the existence
of tubular neighbourhoods of orbits, T. tom Dieck, *Transformation Groups*, de Gruyter, 1987,
p. 148, in the normalized form which is used for the Wirthmüller map. For compact Lie groups `σ` is
given by the exponential map.
-/

@[expose] public section

noncomputable section

open Set Topology Filter

namespace TopComb

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {H : Subgroup G} {L W V : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
  [DistribMulAction H L] [SMulCommClass H ℝ L] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ W] [DistribMulAction H W] [SMulCommClass H ℝ W] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [DistribMulAction G V] [SMulCommClass G ℝ V] [ContinuousSMul G V]

/-- **Tubular neighbourhoods of orbits.** -/
theorem exists_orbitTube_of_hasStrictFDerivAt {σ : L → G} (hσ : Continuous σ) (hσ₀ : σ 0 = 1)
    (hσH : ∀ (h : H) l, σ (h • l) = h * σ l * (h : G)⁻¹) (hσn : ∀ l, σ (-l) = (σ l)⁻¹)
    (hL : ∀ (h : H) (l : L), ‖h • l‖ = ‖l‖) (hW : ∀ (h : H) (w : W), ‖h • w‖ = ‖w‖) {r₁ : ℝ}
    (hr₁ : 0 < r₁)
    (hopen : ∀ r, 0 < r → r ≤ r₁ → IsOpen {g : G | ∃ (l : L) (h : H), ‖l‖ < r ∧ g = σ l * h})
    {v : V} (hv : ∀ g : G, g • v = v ↔ g ∈ H) (e : (L × W) ≃L[ℝ] V)
    (he : ∀ (h : H) (p : L × W), e (h • p) = (h : G) • e p)
    (hF : HasStrictFDerivAt (fun p : L × W ↦ σ p.1 • (v + e (0, p.2)) - v)
      (e : L × W →L[ℝ] V) 0) :
    ∃ r₀ > (0 : ℝ), ∀ r : ℝ, 0 < r → r ≤ r₀ → ∃ s : LocalSection H L, (∀ l, s l = σ (r • l)) ∧
      ∃ T : OrbitTube s V W, T.point = v ∧ ∀ p, T.sum p = r • e p := by
  let F : L × W → V := fun p ↦ σ p.1 • (v + e (0, p.2)) - v
  have hF₀ : F 0 = 0 := by simp [F, hσ₀]
  have heW : ∀ (h : H) (w : W), e (0, h • w) = (h : G) • e (0, w) := fun h w ↦ by
    rw [← he]
    exact congrArg e (Prod.ext (smul_zero h).symm rfl)
  have heS : ∀ (c : ℝ) (w : W), e (0, c • w) = c • e (0, w) := fun c w ↦ by
    rw [← map_smul]
    exact congrArg e (Prod.ext (smul_zero c).symm rfl)
  -- the inverse function theorem
  let Φ := hF.toOpenPartialHomeomorph F
  have hΦ : ∀ p, Φ p = F p := fun _ ↦ rfl
  obtain ⟨δ₁, hδ₁, hδ₁s⟩ := Metric.isOpen_iff.1 Φ.open_source 0
    hF.mem_toOpenPartialHomeomorph_source
  -- the estimate for the derivative
  obtain ⟨K, hK, hKe⟩ : ∃ K > 0, ∀ p, ‖p‖ ≤ K * ‖e p‖ := by
    refine ⟨‖(e.symm : V →L[ℝ] L × W)‖ + 1, by positivity, fun p ↦ ?_⟩
    have h1 := (e.symm : V →L[ℝ] L × W).le_opNorm (e p)
    have h2 : (e.symm : V →L[ℝ] L × W) (e p) = p := e.symm_apply_apply p
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  obtain ⟨δ₂, hδ₂, hδ₂e⟩ : ∃ δ > 0, ∀ p, ‖p‖ < δ → ‖F p - e p‖ ≤ (2 * K)⁻¹ * ‖p‖ := by
    have h1 := (hasFDerivAt_iff_isLittleO.1 hF.hasFDerivAt).bound (c := (2 * K)⁻¹) (by positivity)
    obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 h1
    refine ⟨δ, hδ, fun p hp ↦ ?_⟩
    have h3 := h2 (y := p) (by rwa [dist_zero_right])
    change ‖F p - F 0 - e (p - 0)‖ ≤ (2 * K)⁻¹ * ‖p - 0‖ at h3
    rwa [hF₀, sub_zero, sub_zero] at h3
  let δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hsrc : ∀ p : L × W, ‖p‖ < δ → p ∈ Φ.source := fun p hp ↦
    hδ₁s (by rw [Metric.mem_ball, dist_zero_right]; exact hp.trans_le (min_le_left _ _))
  have hinj : ∀ p p' : L × W, ‖p‖ < δ → ‖p'‖ < δ → F p = F p' → p = p' := fun p p' hp hp' h ↦
    Φ.injOn (hsrc p hp) (hsrc p' hp') h
  have hnorm : ∀ {l : L} {w : W} {a : ℝ}, ‖l‖ < a → ‖w‖ < a → ‖(l, w)‖ < a := fun h1 h2 ↦
    max_lt h1 h2
  -- the neighbourhood `N` of `H` and the estimate on the complement
  let ρ := min δ r₁
  have hρ : 0 < ρ := lt_min hδ hr₁
  let N : Set G := {g : G | ∃ (l : L) (h : H), ‖l‖ < ρ ∧ g = σ l * h}
  have hN : IsOpen N := hopen ρ hρ (min_le_right _ _)
  have hHN : ∀ g ∈ H, g ∈ N := fun g hg ↦ ⟨0, ⟨g, hg⟩, by rwa [norm_zero], by simp [hσ₀]⟩
  obtain ⟨c, hc, hcN⟩ : ∃ c > 0, ∀ g ∉ N, c ≤ ‖g • v - v‖ := by
    refine hN.isClosed_compl.isCompact.exists_forall_le' (f := fun g : G ↦ ‖g • v - v‖) (a := 0)
      (by fun_prop) fun g hg ↦ ?_
    rw [norm_pos_iff, sub_ne_zero]
    exact fun h ↦ hg (hHN g ((hv g).1 h))
  obtain ⟨C, hC⟩ : ∃ C, ∀ (g : G) (w : W), ‖w‖ ≤ 1 → ‖g • e (0, w)‖ ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_univ (X := G × UnitBall W)).exists_bound_of_continuousOn
      (f := fun p ↦ p.1 • e (0, (p.2 : W))) (by fun_prop)
    exact ⟨C, fun g w hw ↦ hC (g, ⟨w, hw⟩) (mem_univ _)⟩
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC 1 0 (by simp))
  refine ⟨min (ρ / 2) (c / (4 * (C + 1))), lt_min (by positivity) (by positivity),
    fun r hr hr₀ ↦ ?_⟩
  have hrρ : r < ρ := (hr₀.trans (min_le_left _ _)).trans_lt (by linarith)
  have hrδ : r < δ := hrρ.trans_le (min_le_left _ _)
  have hrc : 2 * (r * C) < c := by
    have h1 : r * (4 * (C + 1)) ≤ c :=
      (le_div_iff₀ (by positivity)).1 (hr₀.trans (min_le_right _ _))
    nlinarith [mul_nonneg hr.le hC₀]
  have hle : ∀ {a : L}, ‖a‖ ≤ 1 → ‖r • a‖ < δ := fun {a} ha ↦ by
    rw [norm_smul, Real.norm_of_nonneg hr.le]
    exact (mul_le_of_le_one_right hr.le ha).trans_lt hrδ
  have hle' : ∀ {a : W}, ‖a‖ ≤ 1 → ‖r • a‖ < δ := fun {a} ha ↦ by
    rw [norm_smul, Real.norm_of_nonneg hr.le]
    exact (mul_le_of_le_one_right hr.le ha).trans_lt hrδ
  let s : LocalSection H L :=
    { toFun := fun l ↦ σ (r • l)
      continuous_toFun := hσ.comp (continuous_const_smul r)
      map_zero := by rw [smul_zero, hσ₀]
      map_smul := fun h l ↦ by rw [← smul_comm h r l, hσH]
      map_neg := fun l ↦ by rw [smul_neg, hσn]
      norm_smul := hL
      eq_of_mem := fun l l' hl hl' h ↦ by
        have h1 : σ (r • l) • v = σ (r • l') • v := by
          have h2 := (hv _).2 h
          rw [mul_smul, inv_smul_eq_iff] at h2
          exact h2.symm
        have h2 := hinj (r • l, 0) (r • l', 0) (hnorm (hle hl) (by rwa [norm_zero]))
          (hnorm (hle hl') (by rwa [norm_zero])) (by
            simp only [F, Prod.mk_zero_zero, map_zero, add_zero, h1])
        exact smul_right_injective L hr.ne' (congrArg Prod.fst h2)
      isOpen_image := by
        convert hopen r hr (hrρ.le.trans (min_le_right _ _)) using 1
        ext g
        constructor
        · rintro ⟨l, h, hl, rfl⟩
          refine ⟨r • l, h, ?_, rfl⟩
          rw [norm_smul, Real.norm_of_nonneg hr.le]
          exact mul_lt_of_lt_one_right hr hl
        · rintro ⟨l, h, hl, rfl⟩
          refine ⟨r⁻¹ • l, h, ?_, by rw [smul_inv_smul₀ hr.ne']⟩
          rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_lt_iff₀ hr, mul_one]
          exact hl }
  have hFσ : ∀ (l : L) (w : W), σ l • (v + e (0, w)) = v + F (l, w) := fun l w ↦
    (add_sub_cancel _ _).symm
  let sum : (L × W) ≃ₗ[ℝ] V := e.toLinearEquiv.trans (LinearEquiv.smulOfNeZero ℝ V r hr.ne')
  have hsum : ∀ p, sum p = r • e p := fun _ ↦ rfl
  refine ⟨s, fun _ ↦ rfl, ⟨v, fun h ↦ (hv h).2 h.2, sum, fun h p ↦ ?_, hW, fun g w w' hw hw' h ↦ ?_,
    fun O hO ↦ ?_, fun l w hl hw hlw t ht ht' ↦ ?_⟩, rfl, hsum⟩
  · rw [hsum, hsum, he]
    exact (smul_comm (h : G) r _).symm
  · -- the isotropy groups of the tube
    rw [hsum, hsum, ← heS, ← heS] at h
    by_cases hg : g ∈ N
    · obtain ⟨l, k, hl, rfl⟩ := hg
      have h1 : F (l, r • k • w) = F (0, r • w') := by
        refine add_left_cancel (a := v) ?_
        rw [← hFσ, ← hFσ, hσ₀, one_smul, ← h, mul_smul, smul_add (k : G), (hv k).2 k.2, ← heW,
          smul_comm k r w]
      have h2 := hinj _ _ (hnorm (hl.trans_le (min_le_left _ _)) (hle' ((hW k w).trans_le hw)))
        (hnorm (by rwa [norm_zero]) (hle' hw')) h1
      have h3 : l = 0 := congrArg Prod.fst h2
      rw [h3, hσ₀, one_mul]
      exact k.2
    · refine absurd (hcN g hg) (not_le.2 (lt_of_le_of_lt ?_ hrc))
      have h1 : g • v - v = r • e (0, w') - r • g • e (0, w) := by
        rw [smul_add, heS, heS, smul_comm g r] at h
        rw [sub_eq_sub_iff_add_eq_add, h, add_comm]
      rw [h1, ← smul_sub, norm_smul, Real.norm_of_nonneg hr.le, mul_left_comm]
      refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) hr.le
      have h2 := hC 1 w' hw'
      rw [one_smul] at h2
      linarith [hC g w hw]
  · -- the tube is open
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨g, hg, w, hw, rfl⟩
    let P : Set (L × W) := Φ.source ∩ {p | ‖p.2‖ < r ∧ g * σ p.1 ∈ O}
    have hP : IsOpen P := Φ.open_source.inter ((isOpen_lt
      (f := fun p : L × W ↦ ‖p.2‖) (by fun_prop) continuous_const).inter
      (hO.preimage (f := fun p : L × W ↦ g * σ p.1) (by fun_prop)))
    have hFP : IsOpen (F '' P) := Φ.isOpen_image_of_subset_source hP inter_subset_left
    let q : V ≃ₜ V := (Homeomorph.addLeft v).trans (Homeomorph.smul g)
    have hq : ∀ x, q x = g • (v + x) := fun _ ↦ rfl
    refine Filter.mem_of_superset ((q.isOpenMap _ hFP).mem_nhds (x := g • (v + sum (0, w))) ?_) ?_
    · refine ⟨F (0, r • w), ⟨(0, r • w), ⟨hsrc _ (hnorm (by rwa [norm_zero]) (hle' hw.le)), ?_,
        ?_⟩, rfl⟩, ?_⟩
      · change ‖r • w‖ < r
        rw [norm_smul, Real.norm_of_nonneg hr.le]
        exact mul_lt_of_lt_one_right hr hw
      · change g * σ 0 ∈ O
        rwa [hσ₀, mul_one]
      · rw [hq, ← hFσ, hσ₀, one_smul, hsum, heS]
    · rintro _ ⟨_, ⟨⟨l, w'⟩, ⟨-, hw', hl⟩, rfl⟩, rfl⟩
      refine ⟨g * σ l, hl, r⁻¹ • w', ?_, ?_⟩
      · rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_lt_iff₀ hr, mul_one]
        exact hw'
      · rw [hq, ← hFσ, hsum, ← heS, smul_inv_smul₀ hr.ne', mul_smul]
  · -- the segment
    let p : L × W := r • (l, w)
    have hp : p ≠ 0 := smul_ne_zero hr.ne' hlw
    have hpδ : ‖p‖ < δ := hnorm (hle hl) (hle' hw)
    have h1 : (1 - t) • sum (l, w) + t • (s l • (v + sum (0, w)) - v) = e p + t • (F p - e p) := by
      have h2 : s l • (v + sum (0, w)) - v = F p := by
        rw [hsum, ← heS]
        rfl
      have h3 : sum (l, w) = e p := (hsum _).trans (map_smul e r (l, w)).symm
      rw [h2, h3]
      generalize F p = a
      generalize e p = b
      module
    rw [h1]
    intro h2
    have h3 : ‖e p‖ ≤ (2 * K)⁻¹ * ‖p‖ := by
      rw [eq_neg_of_add_eq_zero_left h2, norm_neg, norm_smul, Real.norm_of_nonneg ht]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht').trans
        (hδ₂e p (hpδ.trans_le (min_le_right _ _)))
    have h4 := hKe p
    have h5 : K * ((2 * K)⁻¹ * ‖p‖) = ‖p‖ / 2 := by
      field_simp
    have h6 := mul_le_mul_of_nonneg_left h3 hK.le
    have h7 : 0 < ‖p‖ := norm_pos_iff.2 hp
    rw [h5] at h6
    linarith

end TopComb
