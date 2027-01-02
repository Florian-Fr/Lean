import SphericalRips.RipsSepBound
import Mathlib.Topology.Sequences

/-!
# Compactness of stressed configurations

Limits of stressed configurations are stressed. With the separation of Mémoli–Wang, Lemma 5.2
(module `RipsSepBound`) this replaces the finiteness theorem (MW3) in the isolation arguments of
the manuscript (the choice of `ε_n` right of `r*_n` in the proof of Theorem `thm:second`, and of
`η₉` right of `r₉`): the points of a stressed set stay uniformly separated, so their number is
bounded and distinct points stay distinct in the limit.

* `exists_stress_limit`: labelled configurations with a fixed number of labels, normalized
  stresses (total weight `1`) and convergent pair bounds have a subsequence converging to a
  configuration carrying a stress of total weight `1` (in particular nonzero) at the limit bound.
* `IsStressedSet.exists_labelled`: a positively stressed set, labelled without repetition,
  with a stress normalized to total weight `1`.
* `exists_stressedSet_limit`: a sequence of positively stressed sets of `S^m` with diameters
  `D_k ∈ (0, b]`, `b < ζ_{m-1}`, `D_k → t`, has a subsequence of constant cardinality `q`,
  labelled by `Fin q`, converging pointwise to `q` **distinct** points carrying a nonzero stress
  at diameter `t`; their stressed support is a positively stressed set at diameter `t`.
-/

noncomputable section

open Finset Real Filter Topology
open scoped RealInnerProductSpace

namespace SphericalRips

theorem eq_of_tendsto_const {X : Type*} [TopologicalSpace X] [T2Space X] {f : ℕ → X} {a b : X}
    (h : Tendsto f atTop (𝓝 a)) (hf : ∀ k, f k = b) : a = b :=
  tendsto_nhds_unique h (tendsto_const_nhds.congr fun k => (hf k).symm)

/-- A bounded sequence of naturals has a constant subsequence. -/
theorem exists_subseq_const {f : ℕ → ℕ} {N : ℕ} (hf : ∀ k, f k ≤ N) :
    ∃ q : ℕ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, f (φ k) = q := by
  have : ∃ q : Fin (N + 1), ∃ᶠ k in atTop, f k = q := by
    by_contra h
    push Not at h
    obtain ⟨k, hk⟩ := (Filter.eventually_all.mpr h).exists
    exact hk ⟨f k, by have := hf k; omega⟩ rfl
  obtain ⟨q, hq⟩ := this
  obtain ⟨φ, hφ, hφq⟩ := Filter.extraction_of_frequently_atTop hq
  exact ⟨q, φ, hφ, hφq⟩

section Labelled

variable {M : ℕ}

/-- **Compactness of normalized stressed configurations.** -/
theorem exists_stress_limit {q : ℕ} (x : ℕ → Fin q → Eu M) (w : ℕ → Fin q → Fin q → ℝ)
    (α : ℕ → ℝ) {α₀ : ℝ} (hα : Tendsto α atTop (𝓝 α₀)) (hx : ∀ k, IsUnit (x k))
    (hb : ∀ k, PairBound (x k) (α k)) (hw : ∀ k, IsStress (x k) (α k) (w k))
    (hw1 : ∀ k, ∑ i, ∑ j, w k i j = 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (x₀ : Fin q → Eu M) (w₀ : Fin q → Fin q → ℝ),
      (∀ i, Tendsto (fun k => x (φ k) i) atTop (𝓝 (x₀ i))) ∧
      (∀ i j, Tendsto (fun k => w (φ k) i j) atTop (𝓝 (w₀ i j))) ∧
      IsUnit x₀ ∧ PairBound x₀ α₀ ∧ IsStress x₀ α₀ w₀ ∧ ∑ i, ∑ j, w₀ i j = 1 := by
  set K : Set ((Fin q → Eu M) × (Fin q → Fin q → ℝ)) :=
    (Set.univ.pi fun _ => Metric.sphere (0 : Eu M) 1) ×ˢ
      (Set.univ.pi fun _ => Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1)
  have hK : IsCompact K := (isCompact_univ_pi fun _ => isCompact_sphere _ _).prod
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc)
  have hmem : ∀ k, (x k, w k) ∈ K := by
    intro k
    refine ⟨fun i _ => ?_, fun i _ j _ => ⟨(hw k).2.1 i j, ?_⟩⟩
    · rw [mem_sphere_zero_iff_norm]; exact hx k i
    · rw [← hw1 k]
      refine (single_le_sum (f := fun j => w k i j) (fun j _ => (hw k).2.1 i j)
        (mem_univ j)).trans ?_
      exact single_le_sum (f := fun i => ∑ j, w k i j)
        (fun i _ => sum_nonneg fun j _ => (hw k).2.1 i j) (mem_univ i)
  obtain ⟨⟨x₀, w₀⟩, -, φ, hφ, hlim⟩ := hK.tendsto_subseq hmem
  have hxl : ∀ i, Tendsto (fun k => x (φ k) i) atTop (𝓝 (x₀ i)) := fun i =>
    tendsto_pi_nhds.mp ((continuous_fst.tendsto _).comp hlim) i
  have hwl : ∀ i j, Tendsto (fun k => w (φ k) i j) atTop (𝓝 (w₀ i j)) := fun i j =>
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp ((continuous_snd.tendsto _).comp hlim) i) j
  have hαl : Tendsto (fun k => α (φ k)) atTop (𝓝 α₀) := hα.comp hφ.tendsto_atTop
  refine ⟨φ, hφ, x₀, w₀, hxl, hwl, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i
    exact eq_of_tendsto_const (hxl i).norm fun k => hx (φ k) i
  · intro i j hij
    have hT : Tendsto (fun k => ⟪x (φ k) i, x (φ k) j⟫ + α (φ k)) atTop
        (𝓝 (⟪x₀ i, x₀ j⟫ + α₀)) := ((hxl i).inner (hxl j)).add hαl
    have h0 : ∀ k, (0 : ℝ) ≤ ⟪x (φ k) i, x (φ k) j⟫ + α (φ k) := fun k => by
      have := hb (φ k) i j hij; linarith
    have := ge_of_tendsto' hT h0
    linarith
  · intro i j
    have := eq_of_tendsto_const ((hwl i j).sub (hwl j i)) fun k => by
      rw [(hw (φ k)).1 i j, sub_self]
    linarith
  · intro i j; exact ge_of_tendsto' (hwl i j) fun k => (hw (φ k)).2.1 i j
  · intro i j hne
    have hz : ∀ k, w (φ k) i j * (⟪x (φ k) i, x (φ k) j⟫ + α (φ k)) = 0 := by
      intro k
      by_cases h : w (φ k) i j = 0
      · rw [h, zero_mul]
      · rw [((hw (φ k)).2.2.1 i j h).2]; ring
    have h0 := eq_of_tendsto_const ((hwl i j).mul (((hxl i).inner (hxl j)).add hαl)) hz
    have hii : ∀ k, w (φ k) i i = 0 := fun k => by
      by_contra h; exact ((hw (φ k)).2.2.1 i i h).1 rfl
    have hii0 := eq_of_tendsto_const (hwl i i) hii
    refine ⟨fun e => ?_, ?_⟩
    · subst e; exact hne hii0
    · rcases mul_eq_zero.mp h0 with h | h
      · exact absurd h hne
      · linarith
  · intro i
    have hT : Tendsto (fun k => ∑ j, w (φ k) i j • x (φ k) j -
        (-α (φ k) * ∑ j, w (φ k) i j) • x (φ k) i) atTop
        (𝓝 (∑ j, w₀ i j • x₀ j - (-α₀ * ∑ j, w₀ i j) • x₀ i)) :=
      (tendsto_finsetSum _ fun j _ => (hwl i j).smul (hxl j)).sub
        ((hαl.neg.mul (tendsto_finsetSum _ fun j _ => hwl i j)).smul (hxl i))
    have := eq_of_tendsto_const hT fun k => by rw [(hw (φ k)).2.2.2 i, sub_self]
    exact sub_eq_zero.mp this
  · exact eq_of_tendsto_const
      (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => hwl i j)
      fun k => hw1 (φ k)

/-- A positively stressed set labelled by `Fin q` without repetition, with a stress of total
weight `1`. -/
theorem IsStressedSet.exists_labelled {q : ℕ} {S : Finset (Eu M)} {α : ℝ}
    (hS : IsStressedSet S α) (hq : S.card = q) :
    ∃ (e : Fin q ≃ S) (w : Fin q → Fin q → ℝ), IsUnit (fun i => (e i : Eu M)) ∧
      PairBound (fun i => (e i : Eu M)) α ∧ IsStress (fun i => (e i : Eu M)) α w ∧
      ∑ i, ∑ j, w i j = 1 := by
  obtain ⟨hne, hunit, hpair, W, hW0, hWt, hWeq, hWdeg, hWsym⟩ := hS
  let e : Fin q ≃ S := (finCongr hq.symm).trans S.equivFin.symm
  set X : Fin q → Eu M := fun i => (e i : Eu M)
  have hsumS : ∀ {E : Type} [AddCommMonoid E] (f : Eu M → E), ∑ j, f (X j) = ∑ u ∈ S, f u :=
    fun f => by
      rw [← sum_coe_sort S]
      exact Equiv.sum_comp e (fun s : S => f s)
  set T := ∑ i, ∑ j, W (X i) (X j)
  have hq0 : 0 < q := by rw [← hq]; exact hne.card_pos
  have hT : 0 < T := by
    refine sum_pos (fun i _ => ?_) (univ_nonempty_iff.mpr ⟨⟨0, hq0⟩⟩)
    rw [hsumS (fun u => W (X i) u)]
    exact hWdeg _ (e i).2
  refine ⟨e, fun i j => W (X i) (X j) / T, fun i => hunit _ (e i).2,
    fun i j hij => hpair _ (e i).2 _ (e j).2 fun h => hij (e.injective (Subtype.ext h)),
    ⟨fun i j => by dsimp only; rw [hWsym], fun i j => div_nonneg (hW0 _ _) hT.le,
    fun i j h => ?_, fun i => ?_⟩, ?_⟩
  · dsimp only at h ⊢
    have hW : W (X i) (X j) ≠ 0 := fun h0 => h (by rw [h0, zero_div])
    obtain ⟨-, hXij, hin⟩ := hWt _ _ hW
    exact ⟨fun hij => hXij (by rw [hij]), hin⟩
  · have h1 : ∑ j, (W (X i) (X j) / T) • X j = T⁻¹ • ∑ u ∈ S, W (X i) u • u := by
      rw [← hsumS (fun u => W (X i) u • u), smul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [smul_smul, div_eq_inv_mul]
    have h2 : ∑ j, W (X i) (X j) / T = T⁻¹ * ∑ u ∈ S, W (X i) u := by
      rw [← hsumS (fun u => W (X i) u), mul_sum]
      exact sum_congr rfl fun j _ => div_eq_inv_mul _ _
    rw [h1, h2, hWeq _ (e i).2, smul_smul]
    congr 1; ring
  · show ∑ i, ∑ j, W (X i) (X j) / T = 1
    rw [show ∑ i, ∑ j, W (X i) (X j) / T = ∑ i, (∑ j, W (X i) (X j)) / T from
      sum_congr rfl fun i _ => (sum_div _ _ _).symm, ← sum_div]
    exact div_self hT.ne'

end Labelled

/-- **Compactness of positively stressed sets below `ζ_{m-1}`.** Let `S_k` be positively stressed
sets of `S^m` (`m ≥ 1`) at diameters `D_k ∈ (0, b]`, `b < ζ_{m-1}`, with `D_k → t > 0`. Then a
subsequence has constant cardinality `q`, and there are labellings `e_k : Fin q ≃ S_{φ k}`
converging pointwise to `q` distinct unit vectors `x₀` with pair bound `-cos t`, carrying a
nonzero equilibrium stress `w₀` at `-cos t`; the stressed support of `(x₀, w₀)` is a positively
stressed set at diameter `t`. -/
theorem exists_stressedSet_limit {m : ℕ} (hm : 1 ≤ m) {b t : ℝ} (hbz : b < zeta (m - 1))
    (S : ℕ → Finset (Eu (m + 1))) (D : ℕ → ℝ) (hD : Tendsto D atTop (𝓝 t)) (ht : 0 < t)
    (hD0 : ∀ k, 0 < D k) (hDb : ∀ k, D k ≤ b) (hS : ∀ k, IsStressedSet (S k) (-cos (D k))) :
    ∃ (q : ℕ) (φ : ℕ → ℕ), StrictMono φ ∧ ∃ (e : ∀ k, Fin q ≃ S (φ k))
      (x₀ : Fin q → Eu (m + 1)) (w₀ : Fin q → Fin q → ℝ), Function.Injective x₀ ∧
      (∀ i, Tendsto (fun k => (e k i : Eu (m + 1))) atTop (𝓝 (x₀ i))) ∧ IsUnit x₀ ∧
      PairBound x₀ (-cos t) ∧ IsStress x₀ (-cos t) w₀ ∧ w₀ ≠ 0 ∧
      IsStressedSet (stressedSupport x₀ w₀) (-cos t) := by
  have hb0 : 0 ≤ b := (hD0 0).le.trans (hDb 0)
  have hbπ : b ≤ π := hbz.le.trans (arccos_le_pi _)
  have hβ := neg_cos_mul_lt_of_lt_zeta hm hb0 hbz
  have hαβ : ∀ k, -cos (D k) ≤ -cos b := fun k => neg_cos_le_neg_cos (hD0 k).le (hDb k) hbπ
  have hβ0 : 0 < -cos b := ((hS 0).alpha_pos).trans_le (hαβ 0)
  obtain ⟨N₀, hN₀⟩ := exists_card_le hm hβ
  obtain ⟨q, φ₁, hφ₁, hq⟩ := exists_subseq_const (f := fun k => (S k).card)
    (fun k => hN₀ _ _ (hαβ k) (hS k))
  have hlab := fun k => (hS (φ₁ k)).exists_labelled (hq k)
  choose e w hunit hpb hstr hw1 using hlab
  have htb : t ≤ b := le_of_tendsto' hD hDb
  have hαl : Tendsto (fun k => -cos (D (φ₁ k))) atTop (𝓝 (-cos t)) :=
    ((continuous_cos.tendsto t).comp (hD.comp hφ₁.tendsto_atTop)).neg
  obtain ⟨φ₂, hφ₂, x₀, w₀, hxl, -, hx₀, hpb₀, hw₀, hw₀1⟩ :=
    exists_stress_limit (fun k i => (e k i : Eu (m + 1))) w _ hαl hunit hpb hstr hw1
  have hw₀ne : w₀ ≠ 0 := by
    intro h; rw [h] at hw₀1; simp at hw₀1
  -- uniform separation gives distinct limits
  have hsep : ∀ k, ∀ i j, i ≠ j → ⟪(e k i : Eu (m + 1)), (e k j : Eu (m + 1))⟫ ≤
      2 * m * (-cos b) ^ 2 / (1 - ((m : ℝ) - 1) * -cos b) - 1 := fun k i j hij =>
    ((hS (φ₁ k)).separation hm (hαβ _) hβ).2 _ (e k i).2 _ (e k j).2
      fun h => hij ((e k).injective (Subtype.ext h))
  have hc1 := sepBound_lt_one hβ0 hβ
  have hinj : Function.Injective x₀ := by
    intro i j hij
    by_contra hne
    have hlim := le_of_tendsto' ((hxl i).inner (hxl j)) fun k => hsep (φ₂ k) i j hne
    rw [hij, real_inner_self_eq_norm_sq, hx₀ j, one_pow] at hlim
    linarith
  have hcos1 : cos t ≠ 1 := by
    intro h
    have := cos_lt_cos_of_nonneg_of_le_pi le_rfl (htb.trans hbπ) ht
    rw [cos_zero] at this; linarith
  refine ⟨q, fun k => φ₁ (φ₂ k), hφ₁.comp hφ₂, fun k => e (φ₂ k), x₀, w₀, hinj, hxl, hx₀,
    hpb₀, hw₀, hw₀ne, isStressedSet_stressedSupport x₀ hx₀ ?_ hpb₀ hw₀ hw₀ne⟩
  intro h; exact hcos1 (by linarith)

end SphericalRips
