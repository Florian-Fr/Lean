module

public import TopComb.TolerantTverberg.Dimension.Interfaces
public import TopComb.PLApprox.Unconditional

/-!
# One finger move in the hyperplane (proof of Lemma B.3)

The `r`-fold finger move of `TopComb.fingerConstruction` moves the barycenters of the faces
`μ₁, …, μ_r` to a generic point and lets one of them cross it. That theorem states that the homotopy
has one `r`-fold point on `μ`, but not where it is. Here the point is known: it consists of the
barycenters.

* `exists_finger_bary`: the finger move for a cell `μ` of dimension `(r - 1) d - 1`. The proof is
  that of `TopComb.fingerConstruction`. It needs only `#σ + 1 ≤ d` for the faces `σ` of the complex
  in place of `dᵢ + 2 ≤ d`.
* `IsTuple.isCell_ddH`: the `r`-tuples of pairwise disjoint facets of `L` are the cells of dimension
  `(r - 1) e - 1`.
* `fingerStmt`: the statement `FingerStmt`, for `s + 1 ≤ e`; `fingerStmt_of_le` is the
  case `d = r k = e + 1`, `s = (r - 1) k` with `r ≥ 2` and `k ≥ 2`.

The numbering is that of arXiv:2612.30206.
-/

@[expose] public section

noncomputable section

open Finset TopComb

namespace TopComb.TolerantTverberg.Dimension

variable {r N d e s : ℕ}

/-- **The finger move at the barycenters.** Let `f` be in general position, let `μ` be a cell of
dimension `(r - 1) d - 1`, and let `s = ±1`. There is a homotopy to a map in general position
without `r`-fold points on the cells of dimension less than `(r - 1) d` that are not permutations of
`μ`. On `μ` it has exactly one `r`-fold point, a transverse crossing of sign `s` at the
barycenters. -/
theorem exists_finger_bary {dd : Fin r → ℕ} (hr : 2 ≤ r) (hd2 : 2 ≤ d) (hdd : ∀ i, dd i ≤ d)
    {K : Cx N} (hKd : ∀ σ ∈ K.faces, #σ + 1 ≤ d) {f : (Fin (N + 1) → ℝ) → Fin d → ℝ}
    (hf : IsGP K dd f) {μ : Fin r → Finset (Fin (N + 1))} (hμc : IsCell K dd ((r - 1) * d - 1) μ)
    {s : ℤ} (hs : s = 1 ∨ s = -1) :
    ∃ (g : (Fin (N + 1) → ℝ) → Fin d → ℝ) (H : ℝ → (Fin (N + 1) → ℝ) → Fin d → ℝ),
      IsGP K dd g ∧ IsStrongGP K g ∧ IsHomotopyOn K H f g ∧
      (∀ τ, IsPiCell K dd τ → prodDim τ + 1 ≤ (r - 1) * d →
        (∀ π : Equiv.Perm (Fin r), tupAct π μ ≠ τ) → homInterPts H τ = ∅) ∧
      ∃ t : ℝ, homInterPts H μ = {(t, fun i => bary (μ i))} ∧
        IsTransverseCrossing H μ (t, fun i => bary (μ i)) ∧
        crossSign H μ (t, fun i => bary (μ i)) = s := by
  have hr0 : 0 < r := by omega
  have hrd : 2 ≤ (r - 1) * d := by
    have : 1 ≤ r - 1 := by omega
    calc 2 = 1 * 2 := by norm_num
      _ ≤ (r - 1) * d := Nat.mul_le_mul this hd2
  have hlow : prodDim μ < (r - 1) * d := by rw [hμc.2]; omega
  have hμ : ∀ k, (μ k).Nonempty := hμc.1.nonempty
  have hdisj : ∀ k l, k ≠ l → Disjoint (μ k) (μ l) := hμc.1.2.1
  have hμK : ∀ k, μ k ∈ K.faces := hμc.1.1
  have hyK : ∀ k, bary (μ k) ∈ K.space := fun k => by
    rw [K.space_eq_biUnion_face]
    exact Set.mem_biUnion (hμK k) (bary_mem_face (hμ k))
  -- The margin of `f` on the cells of dimension `< (r-1)d`.
  obtain ⟨m, hm, hmarg⟩ := hf.exists_margin
  -- The tip images are not all equal, since `f` has no coincidences on `μ`.
  have hne : ∃ k l, f (bary (μ k)) ≠ f (bary (μ l)) := by
    by_contra hcon
    push Not at hcon
    have hx : (fun k => bary (μ k)) ∈ interPts f μ := ⟨fun k => bary_mem_face (hμ k), hcon⟩
    rw [hf.2.2.1 μ hμc.1 hlow] at hx
    simp at hx
  -- The linear design, with the prescribed crossing sign.
  have hle : ∀ k, #(μ k) ≤ d := fun k => (Nat.le_succ _).trans (hKd _ (hμK k))
  have hsumμ : ∑ k, (#(μ k) - 1) + 1 = (r - 1) * d := by
    have h2 : ∑ k, (#(μ k) - 1) = (r - 1) * d - 1 := hμc.2
    omega
  obtain ⟨D0⟩ := exists_design hr hle hsumμ
  obtain ⟨D1, hD1⟩ := D0.exists_sum_neg hr (fun k => f (bary (μ k))) hne
  let k₀ : Fin r := ⟨0, hr0⟩
  obtain ⟨v₀, hv₀⟩ := D1.exists_γ_eq_one hr k₀
  have hcard : #(crossColSet d μ) = r * d := by
    rw [card_crossColSet, hμc.2]
    have h1 : (r - 1) * d + d = r * d := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
    omega
  obtain ⟨k₁, v₁, hv₁⟩ : ∃ k₁ v₁, v₁ ∈ edges (μ k₁) := by
    by_contra hcon
    push Not at hcon
    have h0 : prodDim μ = 0 := by
      have : prodDim μ = ∑ k, #(edges (μ k)) := by simp only [prodDim, dims, card_edges]
      rw [this]
      exact Finset.sum_eq_zero fun k _ =>
        Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem (hcon k))
    have h2 := hμc.2
    rw [h0] at h2
    omega
  obtain ⟨D, hDγ, hDs⟩ :=
    exists_design_sign D1 k₀ v₀ (by rw [hv₀]; exact one_ne_zero) hcard hv₁ hs
  have hγv : D.γ k₀ v₀ = 1 := by rw [hDγ]; exact hv₀
  have hS : ∑ k, D.γ k (f (bary (μ k))) < 0 := by rw [hDγ]; exact hD1
  -- The target point.
  have hOopen : IsOpen {z : Fin d → ℝ | ∀ k, 0 < D.γ k (z - f (bary (μ k)))} := by
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun k => isOpen_lt continuous_const
      ((D.γ k).continuous.comp (continuous_id.sub continuous_const))
  obtain ⟨zs, hzO, hzoff⟩ :=
    exists_target_off_image hf.1 hKd (fun k => f (bary (μ k))) hOopen (D.exists_pos _ hS)
  -- The constants.
  set Qmax : ℝ := ∑ k, ‖zs - f (bary (μ k))‖ + 1 with hQmax
  have hQpos : 0 < Qmax := by positivity
  have hQ : ∀ k, ‖zs - f (bary (μ k))‖ ≤ Qmax := fun k => by
    have := Finset.single_le_sum (f := fun k => ‖zs - f (bary (μ k))‖)
      (fun k _ => norm_nonneg _) (Finset.mem_univ k)
    linarith
  obtain ⟨kmin, -, hkmin⟩ := Finset.exists_min_image Finset.univ
    (fun k => D.γ k (zs - f (bary (μ k)))) ⟨k₀, Finset.mem_univ _⟩
  have hgpos : 0 < D.γ kmin (zs - f (bary (μ kmin))) := hzO kmin
  have hγQ : ∀ k, D.γ kmin (zs - f (bary (μ kmin))) ≤ D.γ k (zs - f (bary (μ k))) :=
    fun k => hkmin k (Finset.mem_univ k)
  have hSc : IsClosed (f '' K.space) :=
    (K.isCompact_space.image_of_continuousOn hf.2.1).isClosed
  obtain ⟨η, hη, hseg⟩ := exists_pos_dist_segment hSc (fun k => f (bary (μ k))) zs hzoff
    (a := m / (2 * Qmax)) (by positivity)
  obtain ⟨C, hC, hrob⟩ := D.exists_robust
  set β : ℝ := min (m / 4) (η / 2) with hβ
  have hβpos : 0 < β := lt_min (by positivity) (by positivity)
  -- The radius `ρ` of the tents.
  have hnear : ∀ k, ∀ᶠ ρ in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ p ∈ K.space,
      dist p (bary (μ k)) < ρ →
        ‖f p - f (bary (μ k))‖ < β / 2 ∧ ‖D.bmap k (p - bary (μ k))‖ < β / 2 := by
    intro k
    obtain ⟨δ, hδ, hδf⟩ := Metric.continuousOn_iff.1 hf.2.1 _ (hyK k) (β / 2) (by positivity)
    have hδ' : 0 < min δ (β / 2 / (‖D.bmap k‖ + 1)) := lt_min hδ (by positivity)
    filter_upwards [Ioc_mem_nhdsGT hδ'] with ρ hρ p hp hpd
    have hpd' := lt_of_lt_of_le hpd hρ.2
    refine ⟨?_, ?_⟩
    · rw [← dist_eq_norm]
      exact hδf p hp (lt_of_lt_of_le hpd' (min_le_left _ _))
    · calc ‖D.bmap k (p - bary (μ k))‖ ≤ ‖D.bmap k‖ * ‖p - bary (μ k)‖ := (D.bmap k).le_opNorm _
        _ ≤ ‖D.bmap k‖ * (β / 2 / (‖D.bmap k‖ + 1)) := by
          gcongr
          rw [← dist_eq_norm]
          exact (lt_of_lt_of_le hpd' (min_le_right _ _)).le
        _ < β / 2 := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith [norm_nonneg (D.bmap k)]
  have hρev : ∀ᶠ ρ in nhdsWithin (0 : ℝ) (Set.Ioi 0), 2 * ρ < ((N : ℝ) + 1)⁻¹ :=
    eventually_nhdsGT_lt (φ := fun ρ => 2 * ρ) (by fun_prop) (by norm_num) (by positivity)
  obtain ⟨ρ, ⟨hρnear, hρle⟩, hρpos⟩ :=
    (((Filter.eventually_all.2 hnear).and hρev).and eventually_mem_nhdsWithin).exists
  -- The amplitude `s₀` of the crossing.
  have hs1 : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0), s * ‖v₀‖ < m / 4 :=
    eventually_nhdsGT_lt (φ := fun s => s * ‖v₀‖) (by fun_prop) (by simp) (by positivity)
  have hs2 : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0), s * ‖v₀‖ < η / 4 :=
    eventually_nhdsGT_lt (φ := fun s => s * ‖v₀‖) (by fun_prop) (by simp) (by positivity)
  have hs3 : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      C * (s * (Qmax / D.γ kmin (zs - f (bary (μ kmin))) + ‖v₀‖)) < ρ / 4 :=
    eventually_nhdsGT_lt
      (φ := fun s => C * (s * (Qmax / D.γ kmin (zs - f (bary (μ kmin))) + ‖v₀‖)))
      (by fun_prop) (by simp) (by have : (0 : ℝ) < ρ := hρpos; positivity)
  obtain ⟨s₀, ⟨⟨hsm, hsη⟩, hsC⟩, hs₀⟩ :=
    (((hs1.and hs2).and hs3).and eventually_mem_nhdsWithin).exists
  -- The finger move.
  let F : FingerData r N d μ := ⟨D, zs, k₀, v₀, s₀, ρ⟩
  have hG : F.Good f K m η β Qmax (D.γ kmin (zs - f (bary (μ kmin)))) C :=
    { hμ := hμ, hdisj := hdisj, hμK := hμK, hρ := hρpos, hρle := hρle.le, hnear := hρnear,
      hm := hm, hη := hη, hβm := min_le_left _ _, hβη := min_le_right _ _, hs := hs₀,
      hsm := hsm.le, hsη := hsη.le, hQ := hQ, hQpos := hQpos, hseg := hseg, hγv := hγv,
      hg := hgpos, hγQ := hγQ, hC := hrob, hsC := hsC }
  -- The margin of `h = H₀ 1`, and the general-position approximation `g` of `h`.
  have hh : ContinuousOn (F.H₀ f 1) K.space :=
    (F.continuousOn_H₀ f hf.2.1).comp (continuous_const.prodMk continuous_id).continuousOn
      fun p hp => ⟨Set.mem_univ _, hp⟩
  obtain ⟨m', hm', hmarg'⟩ := exists_margin_of_continuousOn hh
    {τ | IsPiCell K dd τ ∧ prodDim τ < (r - 1) * d}
    (fun τ hτ => ⟨hτ.1.1, hG.interPts_H₀_eq_empty hμc hmarg hτ.1 (by have := hτ.2; omega)
      (by norm_num)⟩)
  have hmarg'' : ∀ τ, IsPiCell K dd τ → prodDim τ < (r - 1) * d →
      ∀ x : Fin r → Fin (N + 1) → ℝ, (∀ i, x i ∈ TopComb.face (τ i)) →
        ∀ z : Fin d → ℝ, ∃ k, m' ≤ dist z (F.H₀ f 1 (x k)) :=
    fun τ h1 h2 => hmarg' τ ⟨h1, h2⟩
  obtain ⟨g, hgGP, hgS, hgclose⟩ :=
    exists_isGP_isStrongGP_approx r d dd hr hdd N K (F.H₀ f 1) hh m' hm'
  refine ⟨g, F.H f g, hgGP, hgS,
    ⟨F.continuousOn_H f g hf.2.1 hgGP.2.1, fun p _ => F.H_zero f g p, fun p _ => F.H_one f g p⟩,
    fun τ hτ hdim horb => hG.homInterPts_eq_empty hμc hmarg hmarg'' hgclose hτ hdim horb,
    5 / 8, hG.homInterPts_eq_singleton hμc hlow hmarg hmarg'' hgclose,
    F.isTransverseCrossing f g hμ hdisj hρpos hρle.le hs₀ (by rw [hγv]; exact one_ne_zero)
      hcard, ?_⟩
  rw [F.crossSign_eq f g hμ hdisj hρpos hρle.le hs₀ hcard]
  exact hDs

/-- An `r`-tuple of pairwise disjoint facets of `L` is a cell for the dimension vector `ddH`. -/
theorem IsTuple.isCell_ddH (hr : 1 ≤ r) (hs : 1 ≤ s) (hrs : r * s = (r - 1) * (e + 1))
    {U : Fin r → Finset (Fin (N + 1))} (hU : IsTuple s U) :
    IsCell (skelCard N s) (ddH r s) ((r - 1) * e - 1) U := by
  refine ⟨⟨fun i => ⟨card_pos.1 (by rw [hU.1 i]; omega), (hU.1 i).le⟩, fun i j h => hU.2 h, 1,
    fun i => ?_⟩, ?_⟩
  · change #(U i) ≤ ddH r s i + 1
    rw [hU.1 i, ddH]
    split_ifs <;> omega
  · have h1 : prodDim U = r * (s - 1) := by simp [prodDim, dims, hU.1]
    obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by omega⟩
    obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
    rw [h1]
    simp only [Nat.add_sub_cancel] at hrs ⊢
    have : (q + 1) * t + 1 = q * e := by linarith
    omega

/-- One finger move in `H`: `FingerStmt` for `s + 1 ≤ e`. -/
theorem fingerStmt (hr : 2 ≤ r) (hs : 1 ≤ s) (hrs : r * s = (r - 1) * (e + 1)) (hse : s + 1 ≤ e) :
    FingerStmt r s e := by
  intro N f hf U hU σ hσ
  obtain ⟨g, G, hg, -, hG, h0, h1⟩ := exists_finger_bary hr (by omega)
    (fun i => by unfold ddH; split_ifs <;> omega)
    (fun τ hτ => (Nat.succ_le_succ (mem_faces_skelCard.1 hτ).2).trans hse) hf
    (hU.isCell_ddH (by omega) hs hrs) hσ
  refine ⟨g, G, hg, hG, fun U' hU' hne => ?_, h1⟩
  have hc := hU'.isCell_ddH (by omega : 1 ≤ r) hs hrs
  have : 0 < (r - 1) * e := Nat.mul_pos (by omega) (by omega)
  exact h0 U' hc.1 (by rw [hc.2]; omega) hne

/-- One finger move in `H` in dimension `d = r k = e + 1` with `s = (r - 1) k`, for `r ≥ 2` and
`k ≥ 2`. -/
theorem fingerStmt_of_le {k : ℕ} (hr : 2 ≤ r) (hk : 2 ≤ k) (he : r * k = e + 1) :
    FingerStmt r ((r - 1) * k) e := by
  obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  refine fingerStmt hr (Nat.mul_pos (by omega) (by omega)) ?_ (by linarith)
  rw [← he, Nat.add_sub_cancel]
  ring

end TopComb.TolerantTverberg.Dimension
