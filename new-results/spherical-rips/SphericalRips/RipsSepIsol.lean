import SphericalRips.RipsSepLimit

/-!
# Isolation to the right of a rigid critical level

The manuscript uses the finiteness theorem (MW3) (Mémoli–Wang, Theorems 4.5 and 5.1) twice to
isolate a stationary diameter from the right: `ε_n` right of `r*_n` (proof of Theorem
`thm:second`) and `η₉` right of `r₉` (§`sec:s2`). This module replaces (MW3) there by an abstract
isolation lemma, proved from the separation of Mémoli–Wang, Lemma 5.2 (module `RipsSepBound`)
and compactness (module `RipsSepLimit`).

Let `t < b < ζ_{m-1}` and suppose the level `t` is **rigid**: every positively stressed set `S₀`
of `S^m` at diameter `t` is compatible-region rigid (a unit vector at inner product `≥ cos t` with
all of `S₀` is a point of `S₀`; Lemma `lem:rigid` for `X^*_d`).

* `isolation_right`: for every `η > 0` there is `ε > 0` with `t + ε < b` such that every
  positively stressed set at a diameter `D ∈ (t, t + ε)` is in bijection with a positively
  stressed set at diameter `t` by a map moving each point by less than `η`.
* `isolation_right_stationary`: the same for the stressed supports of stationary configurations.
* `no_stationary_right_of_rigid`: if moreover no positively stressed set at a diameter
  `D ∈ (t, b)` is `η`-close (in this bijective sense) to one at diameter `t`, then no diameter in
  `(t, t + ε)` is stationary.

In the limit argument the rigidity is what excludes points of zero limit stress: a limit of
stressed sets of `q` points consists of `q` distinct points (Lemma 5.2), its stressed part is a
stressed set `S₀` at level `t`, and every other limit point is compatible with `S₀`, hence lies in
`S₀`.
-/

noncomputable section

open Finset Real Filter Topology
open scoped RealInnerProductSpace

namespace SphericalRips

variable {m : ℕ}

/-- Compatible-region rigidity of the level `t`: every positively stressed set at diameter `t`
is rigid (manuscript, Lemma `lem:rigid`, in set form). -/
def RigidLevel (m : ℕ) (t : ℝ) : Prop :=
  ∀ S : Finset (Eu (m + 1)), IsStressedSet S (-cos t) →
    ∀ y : Eu (m + 1), ‖y‖ = 1 → (∀ s ∈ S, cos t ≤ ⟪y, s⟫) → y ∈ S

/-- `S` is carried onto `S₀` by a bijection moving every point by less than `η`. -/
def NearSet (S S₀ : Finset (Eu (m + 1))) (η : ℝ) : Prop :=
  ∃ e : S ≃ S₀, ∀ y, dist (e y : Eu (m + 1)) y < η

/-- **Isolation to the right of a rigid level.** Let `m ≥ 1`, `0 < t < b < ζ_{m-1}`, and let
every positively stressed set at diameter `t` be rigid. For every `η > 0` there is `ε > 0` with
`t + ε < b` such that every positively stressed set of `S^m` at a diameter `D ∈ (t, t + ε)` is
`η`-near (by a bijection) to a positively stressed set at diameter `t`. -/
theorem isolation_right (hm : 1 ≤ m) {t b : ℝ} (ht : 0 < t) (htb : t < b)
    (hbz : b < zeta (m - 1)) (hrig : RigidLevel m t) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, t + ε < b ∧ ∀ (S : Finset (Eu (m + 1))) (D : ℝ), t < D → D < t + ε →
      IsStressedSet S (-cos D) → ∃ S₀ : Finset (Eu (m + 1)), IsStressedSet S₀ (-cos t) ∧
        NearSet S S₀ η := by
  by_contra hcon
  have key : ∀ k : ℕ, ∃ (S : Finset (Eu (m + 1))) (D : ℝ), t < D ∧
      D < t + (b - t) / 2 * (1 / ((k : ℝ) + 1)) ∧ IsStressedSet S (-cos D) ∧
      ∀ S₀ : Finset (Eu (m + 1)), IsStressedSet S₀ (-cos t) → ¬ NearSet S S₀ η := by
    intro k
    have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have hk1 : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    by_contra hno
    push Not at hno
    apply hcon
    refine ⟨(b - t) / 2 * (1 / ((k : ℝ) + 1)), mul_pos (by linarith) hk, ?_,
      fun S D h1 h2 hS => ?_⟩
    · nlinarith
    · by_contra h
      push Not at h
      exact absurd (hno S D h1 h2 hS) (by push Not; exact fun S₀ hS₀ => h S₀ hS₀)
  choose S D hD1 hD2 hS hfar using key
  -- `D k → t`
  have hε : Tendsto (fun k : ℕ => (b - t) / 2 * (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ((b - t) / 2)
  have hDt : Tendsto D atTop (𝓝 t) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (tendsto_const_nhds (x := t)).add hε) (fun k => (hD1 k).le)
      (fun k => (hD2 k).le)
  have hDb : ∀ k, D k ≤ b := by
    intro k
    have : (b - t) / 2 * (1 / ((k : ℝ) + 1)) ≤ (b - t) / 2 := by
      have h1 : 1 / ((k : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      nlinarith
    linarith [hD2 k]
  obtain ⟨q, φ, -, e, x₀, w₀, hinj, hconv, hx₀, hpb₀, -, -, hS₀⟩ :=
    exists_stressedSet_limit hm hbz S D hDt ht (fun k => ht.trans (hD1 k)) hDb hS
  set S₀ := stressedSupport x₀ w₀
  -- every limit point lies in the stressed part, by rigidity
  have hmem : ∀ i, x₀ i ∈ S₀ := by
    intro i
    refine hrig S₀ hS₀ (x₀ i) (hx₀ i) fun s hs => ?_
    obtain ⟨j, -, rfl⟩ := mem_image.mp hs
    by_cases hij : i = j
    · rw [hij, real_inner_self_eq_norm_sq, hx₀ j, one_pow]; exact cos_le_one t
    · have := hpb₀ i j hij; linarith
  have hsurj : ∀ s ∈ S₀, ∃ i, x₀ i = s := by
    intro s hs
    obtain ⟨j, -, rfl⟩ := mem_image.mp hs
    exact ⟨j, rfl⟩
  let F : Fin q ≃ S₀ := Equiv.ofBijective (fun i => ⟨x₀ i, hmem i⟩)
    ⟨fun i j h => hinj (congrArg Subtype.val h), fun s => by
      obtain ⟨i, hi⟩ := hsurj s s.2
      exact ⟨i, Subtype.ext hi⟩⟩
  -- eventually every labelled point is `η`-close to its limit
  have hev : ∀ᶠ k in atTop, ∀ i, dist (e k i : Eu (m + 1)) (x₀ i) < η :=
    Filter.eventually_all.mpr fun i => (hconv i).eventually (Metric.ball_mem_nhds _ hη)
  obtain ⟨k, hk⟩ := hev.exists
  apply hfar (φ k) S₀ hS₀
  refine ⟨(e k).symm.trans F, fun y => ?_⟩
  have hy : y = e k ((e k).symm y) := ((e k).apply_symm_apply y).symm
  change dist (x₀ ((e k).symm y)) (y : Eu (m + 1)) < η
  conv_lhs => rw [hy]
  rw [Equiv.symm_apply_apply, dist_comm]
  exact hk _

/-- **Isolation to the right of a rigid level, for stationary configurations**: with `ε` as in
`isolation_right`, the stressed support of every stationary configuration of diameter
`D ∈ (t, t + ε)` is `η`-near to a positively stressed set at diameter `t`. -/
theorem isolation_right_stationary (hm : 1 ≤ m) {t b : ℝ} (ht : 0 < t) (htb : t < b)
    (hbz : b < zeta (m - 1)) (hrig : RigidLevel m t) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, t + ε < b ∧ ∀ {ι : Type*} [Fintype ι] (x : ι → Eu (m + 1)), IsUnit x →
      ∀ D, t < D → D < t + ε → PairBound x (-cos D) → ∀ w : ι → ι → ℝ,
        IsStress x (-cos D) w → w ≠ 0 → ∃ S₀ : Finset (Eu (m + 1)),
          IsStressedSet S₀ (-cos t) ∧ NearSet (stressedSupport x w) S₀ η := by
  obtain ⟨ε, hε, htε, hiso⟩ := isolation_right hm ht htb hbz hrig hη
  refine ⟨ε, hε, htε, fun x hx D hD1 hD2 hpb w hw hw0 => hiso _ D hD1 hD2 ?_⟩
  exact (stressedSupport_separation hm x hx (ht.trans hD1) (by linarith) hbz hpb hw hw0).2.1

/-- **No stationary diameter right of a rigid, locally isolated level.** Let `m ≥ 1`,
`0 < t < b < ζ_{m-1}`, let the level `t` be rigid, and suppose that for some `η > 0` no
positively stressed set at a diameter `D ∈ (t, b)` is `η`-near to a positively stressed set at
diameter `t`. Then there is `ε > 0` with `t + ε < b` such that no `D ∈ (t, t + ε)` is a
stationary diameter of `S^m`. (This replaces (MW3) in the choice of `ε_n` and `η₉`.) -/
theorem no_stationary_right_of_rigid (hm : 1 ≤ m) {t b : ℝ} (ht : 0 < t) (htb : t < b)
    (hbz : b < zeta (m - 1)) (hrig : RigidLevel m t)
    (hno : ∃ η > 0, ∀ (S₀ S : Finset (Eu (m + 1))) (D : ℝ), IsStressedSet S₀ (-cos t) →
      IsStressedSet S (-cos D) → t < D → D < b → ¬ NearSet S S₀ η) :
    ∃ ε > 0, t + ε < b ∧ ∀ D, t < D → D < t + ε → ¬ StationaryDiam m D := by
  obtain ⟨η, hη, hfar⟩ := hno
  obtain ⟨ε, hε, htε, hiso⟩ := isolation_right_stationary hm ht htb hbz hrig hη
  refine ⟨ε, hε, htε, fun D hD1 hD2 hst => ?_⟩
  obtain ⟨-, -, ι, _, x, hx, hpb, w, hw, hw0⟩ := hst
  obtain ⟨S₀, hS₀, hnear⟩ := hiso x hx D hD1 hD2 hpb w hw hw0
  have hS := (stressedSupport_separation hm x hx (ht.trans hD1) (by linarith) hbz hpb hw
    hw0).2.1
  exact hfar S₀ _ D hS₀ hS hD1 (by linarith) hnear

end SphericalRips
